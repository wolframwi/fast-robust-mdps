# frozenlake4x4

Source: Gymnasium `FrozenLake-v1` (toy_text), 4x4 map.

Imported directly from Gymnasium by reading `env.unwrapped.P` with
`is_slippery=True`. Rewards are 1 on goal, 0 otherwise. Actions are the four
cardinal moves. The holes and the goal are absorbing in the table.

Initial distribution: Gymnasium `env.unwrapped.isd` or
`env.unwrapped.initial_state_distrib` (deterministic start state).
