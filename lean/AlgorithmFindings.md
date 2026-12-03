# Manuscript findings

## Theorem 3 at one state

The model allows a finite state space with $S=1$. Theorem 3 (`thm:1norm`) bounds the number of affine pieces in the weighted one-norm projection profile by $2S-2$. Its proof invokes Observation 1, whose hypothesis is $S\ge 2$.

Take payoff $b=0$, weight $\sigma=1$ and nominal probability $\bar p=1$. The simplex contains only $p=1$. At every cap $\beta\ge 0$, this row is feasible and its deviation is zero. Thus the profile has one constant piece on the nonempty interval $[0,\infty)$. The printed bound gives zero pieces. This contradicts the piece-count clause. The one-state projection itself has the immediate solution $p=1$.

[AlgorithmChecks.lean](RobustMDP/AlgorithmChecks.lean) expresses the projection over the reals and derives a zero optimum at every nonnegative cap. Its empty-cover argument applies to any cap type. In particular, a cover of the real profile has to cover the point $\beta=0$.

[The computed piece table](RobustMDP/L1Kinks.lean) satisfies the corrected bound for all nonempty finite state spaces. The bound $\max\{1,2S-2\}$ includes the singleton case and agrees with the manuscript formula for $S\ge 2$. Another option is to state the piece-count clause for $S\ge 2$ and give the singleton case separately.

## KL work when transitions are deterministic

If every nominal row is deterministic, then the smallest positive transition probability is one. The literal KL work estimate in Table 1 takes an outer logarithm of a quantity proportional to $\log(1)=0$. In this case the KL profile on its finite domain is zero. The strict assumptions of Theorem 6 exclude the case. For the table, a bound using one plus a nonnegative number of halvings covers it and also accounts for the final evaluation at coarse tolerances. The declarations [deterministic_kl_profile and deterministic_kl_steps](RobustMDP/DivergenceUpdate.lean) verify the profile and the iteration count.
