# Synthetic instances

This folder contains the synthetic MDP instances of the numerical experiments.

Structure:
- Instances are grouped by generator family; the experiments use `baseline`.
- Each instance has its own folder `baseline/S=<S>/A=<A>/rep=<k>`, named by the
  numbers of states and actions and the replicate index k = 1, ..., 10. There
  are instances for S = 10, 20, ..., 100 and A in {10, S}, which makes 190
  instances.
- Each folder holds `nominal.mdp` and the ambiguity file `moderate.amb`, in the
  formats that `instances/benchmarks/BENCHMARKS.md` describes.

The instance files are not tracked in git. They are part of the archive
`instances-2026-12-02.zip` of the GitHub release `revision-1`. The script that
generated them is not part of this repository; the released files are the ones
that all experiments use.

Construction (Section 6 of the manuscript):
- For every state-action pair, the support of the nominal transition row has
  k = max(2, ceil(0.3 S)) next states, drawn uniformly without replacement; the
  probabilities on the support are drawn from a symmetric Dirichlet distribution
  with all parameters equal to 1.
- The rewards r(s, a, s') are drawn independently and uniformly from [0, 1].
- The initial distribution is uniform, and the discount factor is 0.99.
- `moderate.amb` holds unit weights and the budgets 0.1 (1-norm), 0.01 (2-norm)
  and 0.005 (KL divergence and Burg entropy).

For the KL divergence and the Burg entropy, the experiment driver mixes every
nominal transition row with the uniform distribution (see
`instances/benchmarks/README.md`).
