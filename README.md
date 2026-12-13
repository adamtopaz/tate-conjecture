# The Tate conjecture for divisors

Work in progress on a Lean formalization. Our first target is the geometric form over a number field. For every prime ℓ and smooth projective variety X over K, the vectors with finite Galois orbit in H²ₑₜ(X_K̄, ℚℓ(1)) should be precisely the ℚℓ-span of first Chern classes of line bundles on X_K̄.

The proposed proof connects the comparison theorem in [OpenAI's math repository](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) to Lefschetz (1,1) and the Kummer class map. Passing to line bundles over K itself and extending the base field theorem are separate steps. See the [research notes](https://github.com/adamtopaz/global-tilting/tree/main/tate).

This is a research project. We will record theorem statements, build results and axiom checks with the proofs. The intended conclusion remains unverified until that audit is complete.

## Contributing

Track work in issues. Use topic branches and submit pull requests with a precise statement of what was checked, the commands used and any remaining hypotheses. Ask a second reader to review the exact revision before merging. Keep dependencies pinned and build outputs out of Git. Coordinate shared builds and check resource headroom before compiling dependencies.
