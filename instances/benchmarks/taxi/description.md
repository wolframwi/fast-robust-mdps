# taxi

Source: Gymnasium `Taxi-v3` (toy_text).

Imported directly from Gymnasium by reading `env.unwrapped.P`. Standard Taxi
domain with 500 states, 6 actions, and Gymnasium rewards (step -1, illegal
pickup/dropoff -10, successful dropoff +20). The termination flags of the table
are ignored: the process continues after a successful dropoff as the table
specifies.

Initial distribution: Gymnasium `env.unwrapped.isd` or
`env.unwrapped.initial_state_distrib` (standard Taxi start state distribution).
