# Benchmark Instances

This folder contains one subfolder per benchmark. Each subfolder includes:

- `generate.py`: instance-specific generator (imports `benchmark_generation.py`).
- `description.md`: source and construction of the instance.
- `nominal.mdp`: nominal MDP definition.
- `mild.amb`, `moderate.amb`, `severe.amb`: ambiguity files.

The instance files (`*.mdp`, `*.amb`) are not tracked in git. The generators
write them, and the archive `instances-2026-12-02.zip` of the GitHub release
`revision-1` contains the files that the experiments use, which are `nominal.mdp`
and `moderate.amb` for every instance.

The files hold the original data. The experiment driver of the revised
manuscript (`revision/rerun/cpp/rerun.cpp`) changes these data in two ways, for
all methods alike, as Section 6 of the manuscript describes: it subtracts the
smallest reward from all rewards of the instances with negative rewards, and for
the KL divergence and the Burg entropy it mixes every nominal transition row with
the uniform distribution.

Nominal MDP format:

```
nStates nActions discount
INITIAL
... S entries ...
REWARDS
... S*A lines of length S ...
TRANSITIONS
... S*A lines of length S ...
```

## Sources

The generators pull from the following upstream sources:

- Gymnasium (toy_text): `Blackjack-v1`, `CliffWalking-v1`, `FrozenLake-v1`, `Taxi-v3`.
- pymdptoolbox: `forest` benchmark (Puterman-style forest management).
- OpenSpiel source (reference): `pathfinding` rules used for `openspiel_grid16` with a 4x4 grid.

Other synthetic instances are implemented using standard formulations from robust MDP / DP literature:

- chain10, riverswim6/20, gridworld25, capacity50, inventory50, perishable50, machine20.

## Regeneration

From the repo root, in a Python environment with `numpy`, `gymnasium` and
`pymdptoolbox` (which needs `scipy`):

```bash
bash instances/benchmarks/generate_all.sh
```

The generators request the Gymnasium environments `CliffWalking-v1` and
`Taxi-v3`, which Gymnasium offers together in its versions 1.2: earlier versions
lack `CliffWalking-v1`, and versions from 1.3.0 on have replaced `Taxi-v3`. With
Gymnasium 1.2.0 or 1.2.3 and pymdptoolbox 4.0b3, the generators reproduce the
`nominal.mdp` and `moderate.amb` files of the release archive byte for byte.
