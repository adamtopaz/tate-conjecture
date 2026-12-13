# Verso guide

[Read the published guide](https://adamtopaz.github.io/tate-conjecture/). The `gh-pages` branch serves a reviewed static build from its root. The sources are on `main`.

[TateGuide.lean](TateGuide.lean) contains the exposition. The chapters on statements and verification include four declaration signatures from [Divisors](../Tate/Divisors.lean) and [Fixed](../Tate/Fixed.lean). The verification chapter also links to the pinned public definitions. The [verification record](../docs/checks.md) documents the proof checks.

This is a separate Lake package with a pinned Verso dependency. It uses the parent Lean toolchain and does not depend on the proof build. From this directory, with Python 3.10+, Git, elan and a C toolchain available, run

```sh
LEAN_NUM_THREADS=4 python3 release.py _out/site
```

Use a fresh output path each time. The script checks the Lean excerpts against the declarations, renders into a temporary directory, and stages the HTML, fonts, CSS, JavaScript, search data and license notices. It removes an unused remote Markdown parser, renders lookup titles as plain text and limits displayed domains to the cross-reference index. It adds the chapter identifiers, then checks the rendered declarations, internal links and static asset paths.

To preview the prepared site under a project path, use the following from the package directory. The second command serves only the staged contents.

```sh
LEAN_NUM_THREADS=4 python3 release.py _out/preview/tate-conjecture
python3 -m http.server --bind localhost --directory _out/preview
```

Open [the local guide](http://localhost:8000/tate-conjecture/). Check the title and statements, search, permanent links, numerical audit record, software credits and narrow-screen layout. Check the rendered tree before a public release. Only the contents of the staged site are intended for the Pages branch. The generator has no deployment step.
