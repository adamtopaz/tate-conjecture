# Upstream proof patches

The source is [OpenAI/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence), distributed under [Apache 2.0](OpenAI-LICENSE.txt). The changes below are local to the Tate project. They replace expensive conversions with explicit equalities. In `PPOmegaAction` two auxiliary statements spell out the same map using a transparent abbreviation. No comparison hypothesis is added. Each diff is named after the module it changes.

| Module and lemma | How the proof changes |
| --- | --- |
| [Geo.Deligne.AlgHodge](OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge.patch), `dRinc_unit` | Apply associativity of composition explicitly in the final rewrite. |
| [Deep.Artin.Cross](OAI.NumberTheory.Transcendence.Deep.Artin.Cross.patch), `BETIsoZ_δB` | Induct on scalar extension, use compatibility on the integral generators, then use additivity and linearity. |
| [Deep.Absolute.WeaveEt](OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveEt.patch), `pay_morph` | Transport the shift identity from linear to additive maps before specializing to the period modules. |
| [Deep.Absolute.PPModel](OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel.patch), `snView` | Factor the comparison through an arbitrary differential sheaf before specializing to logarithmic de Rham cohomology. |
| [Deep.Absolute.PPOmegaAction](OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmegaAction.patch), `trunc_preserves`, `snTruncate_zero` | Expose the domain identification in `snTruncateLog`, a transparent reindexing of `snTruncate`. Transport the two operations by equality on cochains. The two statements display the reindexed map. |
| [Deep.Absolute.PPBatch](OAI.NumberTheory.Transcendence.Deep.Absolute.PPBatch.patch), `batch_morph` | Compare the two presentations of the forgetful functor before applying the base-changed shift map. |
| [Deep.Absolute.ComparisonProof](OAI.NumberTheory.Transcendence.Deep.Absolute.ComparisonProof.patch), `witness_good` and its helpers | Reuse the two truncation lemmas and the generic view. The target comparison uses the original `logTruncate`. |
| [Deep.Absolute.PPProjective](OAI.NumberTheory.Transcendence.Deep.Absolute.PPProjective.patch), `openView`, `openView_snJ` | Use the generic view and transfer the pullback by a heterogeneous equality of applied maps. |
| [Deep.Frob.Op](OAI.NumberTheory.Transcendence.Deep.Frob.Op.patch), `LogFam.hunit`, `hcell_hunit` | Identify the cohomological unit in both presentations by reflexivity before applying naturality. |
| [Geo.Deligne.MixedLog](OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLog.patch), `Geo.MixedLog.outcome` | Transfer the filtration statement through equality of functors and componentwise equality of the comparison maps. |

The optional [lower-memory mode](low-memory/README.md) adds five changes. Both the ten patches used by the Python scripts and these extra changes are local modifications of the Apache-licensed source. Use `--pristine` on both preparation and build for a check with no changes.

For each reachable module, `scripts/prepare.py` checks the original source against the pinned Git blob, applies the diff in a temporary directory if present, rejects changes to imports, and stages the result under `.deps/lean`. The build repeats these checks. A second run with `--pristine` stages the original proofs instead. Avoid editing the generated sources.

To check the modified modules directly, use

```sh
python3 scripts/build.py --trim-setup \
  OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge \
  OAI.NumberTheory.Transcendence.Deep.Artin.Cross \
  OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveEt \
  OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel \
  OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmegaAction \
  OAI.NumberTheory.Transcendence.Deep.Absolute.PPBatch \
  OAI.NumberTheory.Transcendence.Deep.Absolute.ComparisonProof \
  OAI.NumberTheory.Transcendence.Deep.Absolute.PPProjective \
  OAI.NumberTheory.Transcendence.Deep.Frob.Op \
  OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLog
LEAN_NUM_THREADS=1 lake -f lakefile.staged.lean env lean -j1 -M4096 scripts/AuditPatches.lean
```

Several unmodified proofs exceeded our initial local memory budgets during kernel checking. This is a resource observation. It establishes no error in the original proofs.
