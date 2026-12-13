# Upstream proof patches

The source is [OpenAI/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence), distributed under [Apache 2.0](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/LICENSE). The changes below are local to the Tate project. They preserve the public statements and replace expensive conversions with explicit equalities. Each diff is named after the module it changes.

| Module and lemma | How the proof changes |
| --- | --- |
| [Geo.Deligne.AlgHodge](OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge.patch), `dRinc_unit` | Apply associativity of composition explicitly in the final rewrite. |
| [Deep.Artin.Cross](OAI.NumberTheory.Transcendence.Deep.Artin.Cross.patch), `BETIsoZ_δB` | Induct on scalar extension, use compatibility on the integral generators, then use additivity and linearity. |
| [Deep.Absolute.WeaveEt](OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveEt.patch), `pay_morph` | Transport the shift identity from linear to additive maps before specializing to the period modules. |

For each reachable module, `scripts/prepare.py` checks the original source against the pinned Git blob, applies the diff in a temporary directory if present, rejects changes to imports, and stages the result under `.deps/lean`. The build repeats these checks. A second run with `--pristine` stages the original proofs instead. Avoid editing the generated sources.

To check the three modified modules directly, use

```sh
python3 scripts/build.py --trim-setup \
  OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge \
  OAI.NumberTheory.Transcendence.Deep.Artin.Cross \
  OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveEt
LEAN_NUM_THREADS=1 lake env lean -j1 -M4096 scripts/AuditPatches.lean
```

The unmodified proofs exceeded our memory budgets during kernel checking. This is a resource observation. It establishes no error in the original proofs.
