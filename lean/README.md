# Lean proofs for *Efficient Algorithms for Robust Markov Decision Processes with s-Rectangular Ambiguity Sets*

This is the standalone Lean 4 project for the revised manuscript. The [coverage table](Coverage.md) links the paper’s numbered results to Lean declarations and records any differences in their statements. [Edge cases](AlgorithmFindings.md) describes two cases that the formalization found in an earlier version of the manuscript, a single state in Theorem 3 and deterministic transitions in the KL complexity estimate of Table 1, and how the manuscript now handles them.

Both checks passed on 22 December 2026. The Lean kernel replayed 2,382 project declarations. The coverage table was last compared with the manuscript on 22 December 2026. The [verification record](Coverage.md#verification-record) gives the counts and axiom dependencies.

## Reproduce the checks

Install [elan](https://lean-lang.org/install/) and open a terminal in this directory. The project pins Lean and mathlib to version 4.30.0. Lake reads the exact dependency revisions from `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The build checks the proof terms. The audit identifies declarations by their source module, checks their transitive axiom dependencies, and replays the project declarations through the Lean kernel against the pinned mathlib. It fails on a proof placeholder or any axiom beyond `propext`, `Classical.choice` and `Quot.sound`. Comparing the Lean statements with the paper is a separate part of the coverage record.

The probability rows and numerical bounds use mathematical real numbers. Operation counts refer to their stated arithmetic and oracle models. Generated dependencies and build products are kept under the ignored `.lake/` directory.
