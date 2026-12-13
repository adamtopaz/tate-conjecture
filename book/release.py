"""Prepare and validate the static manual in a new directory. Does not publish."""
import argparse
import json
from html.parser import HTMLParser
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from urllib.parse import unquote, urljoin, urlsplit

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PREFIX = "/tate-conjecture/"
ORIGIN = "https://manual.invalid"
# The Verso template includes a Markdown parser for hover documentation.
# There are no hover documents in this book, so it needs no remote scripts.
MARKED = ('<script src="https://cdn.jsdelivr.net/npm/marked@11.1.1/marked.min.js" '
          'integrity="sha384-zbcZAIxlvJtNE3Dp5nxLXdXtXyxwOdnILY1TDPVmKFhl4r4nSUG1r8bcFXGVa4Te" '
          'crossorigin="anonymous"></script>')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_quotes():
    """Check every Lean excerpt, including the end of its type."""
    guide = (HERE / "TateGuide.lean").read_text()
    quotes = re.findall(r"^```\n(.*?)\n```$", guide, flags=re.M | re.S)
    require(len(quotes) == 4, "Expected four declarations in the guide")
    sources = [(ROOT / "Tate" / name).read_text() for name in ("Divisors.lean", "Fixed.lean")]
    for quote in quotes:
        require(any("\n" + quote + " :=" in src for src in sources),
                f"Check the declaration beginning {quote.splitlines()[0]}")
    print(f"Checked {len(quotes)} excerpts against the Lean declarations")
    return quotes


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.base = ORIGIN + PREFIX + path.as_posix()
        self.refs = []
        self.ids = set()
        self.excerpts = []
        self.pre = None

    def handle_data(self, data):
        if self.pre is not None:
            self.pre.append(data)

    def handle_endtag(self, tag):
        if tag == "pre":
            self.excerpts.append("".join(self.pre).strip())
            self.pre = None

    def handle_starttag(self, tag, attrs):
        if tag == "pre":
            self.pre = []
        attr = dict(attrs)
        if "id" in attr:
            self.ids.add(attr["id"])
        if tag == "base":
            self.base = urljoin(self.base, attr["href"])
            require(self.base == ORIGIN + PREFIX, "Unexpected HTML base URL")
        for key in ("src", "href"):
            if tag != "base" and key in attr:
                self.refs.append((tag, attr[key]))


def validate(site, quotes):
    """Resolve local HTML references as a browser under a project subpath."""
    pages = {}
    for p in site.rglob("*.html"):
        rel = p.relative_to(site)
        pages[rel] = page = Page(rel)
        page.feed(p.read_text())
        page.close()
    require(len(pages) == 10, f"Expected ten pages, found {len(pages)}")
    excerpts = [q for page in pages.values() for q in page.excerpts
                if q.startswith(("public theorem ", "def "))]
    require(sorted(excerpts) == sorted(quotes), "Rendered declarations differ from the guide")
    links = 0
    for rel, page in pages.items():
        for tag, ref in page.refs:
            url = urlsplit(urljoin(page.base, ref))
            if url.netloc != "manual.invalid":
                require(tag == "a" and url.scheme in ("http", "https"),
                        f"Non-local asset in {rel}: {ref}")
                continue
            require(url.scheme == "https" and url.path.startswith(PREFIX),
                    f"Link escapes project in {rel}: {ref}")
            target = Path(unquote(url.path[len(PREFIX):]))
            require(not target.is_absolute() and ".." not in target.parts, f"Bad link {ref}")
            if (site / target).is_dir():
                target = target / "index.html"
            require((site / target).is_file(), f"Missing {target} in {rel}")
            if url.fragment and target in pages:
                require(unquote(url.fragment) in pages[target].ids,
                        f"Unknown fragment {ref} in {rel}")
            links += 1
    print(f"Verified {len(pages)} pages and {links} internal references")


def headings(rendered):
    """Find top-level section tags that Verso links to but omits from page headings."""
    data = json.loads((rendered / "xref.json").read_text())
    chapters = {}
    for records in data["Verso.Genre.Manual.section"]["contents"].values():
        for item in records:
            if len(item["data"]["context"]) <= 2:
                page = Path(item["address"].lstrip("/")) / "index.html"
                tag = item["id"]
                require(page not in chapters and re.fullmatch(r"[\w-]+", tag),
                        f"Unexpected section address {page}")
                chapters[page] = tag
    return chapters


def secure_lookup(text):
    """Treat names in lookup URLs as text and display only indexed domains."""
    title = "titleElem.innerHTML = "
    query = "let domains = params.getAll(\"domain\");"
    xref = "let xref = /** @type {{xref: XRef}} */ (/** @type {unknown} */ (window)).xref;"
    require(text.count(title) == 3 and text.count(query) == 1 and text.count(xref) == 1,
            "Review changed lookup template")
    # Preserve an explicit restriction to unknown domains in the search itself.
    # Before rendering a failed lookup, filter the keys against the static index.
    display = "if (domains.length < 1) {"
    require(text.count(display) == 1, "Review lookup domain display")
    text = text.replace(title, "titleElem.textContent = ")
    return text.replace(display, "domains = domains.filter(d => Object.hasOwn(xref, d));\n"
                        "            " + display)


def stage(rendered, dest, quotes):
    """Only copy Verso's HTML output, with relative paths and local assets."""
    require(rendered.is_dir(), f"No rendered site at {rendered}")
    require(not dest.exists(), f"Choose a new destination instead of {dest}")
    require(not dest.is_relative_to(rendered), "Keep the output outside the input tree")
    chapters = headings(rendered)
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as scratch:
        site = Path(scratch) / "site"
        site.mkdir()
        for src in rendered.rglob("*"):
            require(not src.is_symlink(), f"Unexpected symlink {src}")
            if src.is_dir():
                continue
            rel = src.relative_to(rendered)
            allowed = {".css", ".html", ".js", ".json", ".woff", ".woff2", ".ttf"}
            credits = Path("-verso-search/licenses.md")
            if rel in (Path("-verso-search/README.txt"), Path("-verso-search/jsconfig.json")):
                continue
            if rel.parent == Path("-verso-search") and src.name.endswith(".d.ts"):
                continue
            require(src.is_file() and (rel == credits or src.suffix in allowed)
                    and not any(p.startswith(".") for p in rel.parts), f"Unexpected file {rel}")
            dst = site / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            if src.suffix in (".ttf", ".woff", ".woff2"):
                shutil.copyfile(src, dst)
                continue
            text = src.read_text()
            if src.suffix == ".html":
                require(text.count(MARKED) == 1, "Review changed Verso template")
                text = text.replace(MARKED, "")
                if rel == Path("find/index.html"):
                    text = secure_lookup(text)
                if rel in chapters:
                    require(text.count("<main>") == 1, f"Check layout of {rel}")
                    text = text.replace("<main>", f'<main id="{chapters[rel]}">')
            if src.suffix in (".html", ".js"):
                require(not re.search(r"\bmarked\b", text), f"Review Markdown use in {rel}")
            require(not re.search(r"(?<![\w.])(?:[0-9]{1,3}\.){3}[0-9]{1,3}(?![\w.])", text),
                    f"Review numerical host address in {rel}")
            for s in ("/home/", "/var/tmp/", "/.lake/", "file://", "adamtopaz/global-tilting",
                      "github.com/adamtopaz/tate-conjecture", "BEGIN OPENSSH"):
                require(s not in text, f"Review unexpected internal reference in {rel}")
            dst.write_text(text)
        shutil.copyfile(HERE / ".lake/packages/verso/LICENSE", site / "Verso-LICENSE.txt")
        (site / ".nojekyll").touch()
        validate(site, quotes)
        site.rename(dest)
    print(f"Prepared {dest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    quotes = check_quotes()
    dest = args.destination.resolve()
    subprocess.run(["lake", "build", "+TateGuide:olean"], cwd=HERE, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(["lake", "env", "lean", "--run", "Main.lean", "--output", tmp],
                       cwd=HERE, check=True)
        stage(Path(tmp) / "html-multi", dest, quotes)


if __name__ == "__main__":
    main()
