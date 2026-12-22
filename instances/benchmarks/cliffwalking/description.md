# cliffwalking

Source: Gymnasium `CliffWalking-v1` (toy_text).

Imported directly from Gymnasium by reading `env.unwrapped.P`. Standard 4x12
cliffwalking grid with step reward -1 and cliff penalty -100. Actions are the
four cardinal moves. The termination flags of the table are ignored, and the
goal state is not absorbing: the process continues from it as the table
specifies.

Initial distribution: Gymnasium `env.unwrapped.isd` or
`env.unwrapped.initial_state_distrib` (deterministic start state).
