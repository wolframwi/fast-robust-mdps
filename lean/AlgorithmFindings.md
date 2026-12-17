# Edge cases

The formalization found two edge cases that an earlier version of the manuscript did not treat explicitly. The manuscript of 17 December 2026 handles both.

## Theorem 3 at one state

Section 3 of the manuscript assumes $S\ge 2$. Theorem 3 (`thm:1norm`) bounds the number of affine pieces in the weighted one-norm projection profile by $2S-2$, and its proof invokes Observation 1, whose hypothesis is $S\ge 2$. Without this assumption, the bound would fail for $S=1$.

Take payoff $b=0$, weight $\sigma=1$ and nominal probability $\bar p=1$. The simplex contains only $p=1$. At every cap $\beta\ge 0$, this row is feasible and its deviation is zero. Thus the profile has one constant piece on the nonempty interval $[0,\infty)$, whereas $2S-2=0$. The one-state projection itself has the immediate solution $p=1$.

[AlgorithmChecks.lean](RobustMDP/AlgorithmChecks.lean) expresses the projection over the reals and derives a zero optimum at every nonnegative cap. Its empty-cover argument applies to any cap type. In particular, a cover of the real profile has to cover the point $\beta=0$.

[The computed piece table](RobustMDP/L1Kinks.lean) satisfies the bound $\max\{1,2S-2\}$ for all nonempty finite state spaces. This bound includes the singleton case and agrees with the manuscript's bound for $S\ge 2$.

## KL work when transitions are deterministic

The manuscript reads $\log x$ as $\log(2+x)$ in complexity bounds. Without this convention, the KL estimate in Table 1 would take an outer logarithm of a quantity proportional to $\log(1)=0$ when every nominal row is deterministic, since the smallest positive transition probability is then one. In this case the KL profile on its finite domain is zero, and the strict assumptions of Theorem 6 exclude the case. A bound using one plus a nonnegative number of halvings covers it and also accounts for the final evaluation at coarse tolerances. The declarations [deterministic_kl_profile and deterministic_kl_steps](RobustMDP/DivergenceUpdate.lean) verify the profile and the iteration count.
