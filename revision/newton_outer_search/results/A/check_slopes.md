# Slope and consistency checks (max over rows, payoff models and S)

| divergence | rows | q = (theta-bmin)/(mean-bmin) | max rel. err. FD vs -eta (oracle) | max primal residual | max rel. err. FD vs -eta (repo port) | max rel. diff. eta (oracle vs repo port) | max rel. err. FD vs -alpha_raw (repo port) |
|---|---|---|---|---|---|---|---|
| kl | dirichlet | 1e-06 | 4.5e-08 | 9.8e-13 | n/a | n/a | n/a |
| kl | dirichlet | 0.001 | 5.5e-08 | 3.3e-14 | 1.3e-04 | 2.4e-07 | 1.3e-04 |
| kl | dirichlet | 0.01 | 3.6e-09 | 1.2e-14 | 1.3e-05 | 1.6e-08 | 1.3e-05 |
| kl | dirichlet | 0.1 | 3.5e-08 | 3.2e-15 | 4.8e-06 | 1.7e-09 | 4.8e-06 |
| kl | dirichlet | 0.5 | 3.9e-09 | 3.3e-16 | 5.9e-07 | 5.3e-10 | 5.9e-07 |
| kl | dirichlet | 0.9 | 1.9e-10 | 4.0e-16 | 1.9e-06 | 2.1e-09 | 1.9e-06 |
| kl | dirichlet | 0.999 | 1.7e-06 | 8.9e-16 | 1.5e-04 | 2.1e-07 | 1.5e-04 |
| kl | smoothed | 1e-06 | 6.8e-08 | 2.3e-13 | n/a | n/a | n/a |
| kl | smoothed | 0.001 | 3.7e-09 | 1.3e-13 | 2.1e-04 | 1.5e-07 | 2.1e-04 |
| kl | smoothed | 0.01 | 1.2e-07 | 6.6e-15 | 2.1e-05 | 2.5e-08 | 2.0e-05 |
| kl | smoothed | 0.1 | 4.1e-08 | 4.5e-15 | 5.2e-06 | 1.8e-09 | 5.2e-06 |
| kl | smoothed | 0.5 | 1.2e-08 | 4.4e-16 | 9.5e-07 | 6.7e-10 | 9.5e-07 |
| kl | smoothed | 0.9 | 2.9e-10 | 7.2e-16 | 1.6e-06 | 1.9e-09 | 1.6e-06 |
| kl | smoothed | 0.999 | 1.1e-06 | 8.9e-16 | 1.6e-04 | 1.8e-07 | 1.6e-04 |
| kl | sparse | 1e-06 | 3.7e-07 | 4.3e-14 | n/a | n/a | n/a |
| kl | sparse | 0.001 | 1.8e-09 | 5.9e-14 | n/a | n/a | n/a |
| kl | sparse | 0.01 | 7.8e-09 | 1.8e-15 | n/a | n/a | n/a |
| kl | sparse | 0.1 | 5.7e-09 | 3.6e-15 | n/a | n/a | n/a |
| kl | sparse | 0.5 | 1.6e-08 | 7.2e-16 | n/a | n/a | n/a |
| kl | sparse | 0.9 | 1.9e-10 | 6.7e-16 | n/a | n/a | n/a |
| kl | sparse | 0.999 | 1.1e-06 | 5.6e-16 | n/a | n/a | n/a |
| burg | dirichlet | 1e-06 | 5.5e-08 | 1.5e-13 | n/a | n/a | n/a |
| burg | dirichlet | 0.001 | 3.4e-09 | 3.8e-13 | 4.5e-05 | 5.7e-11 | 1.0e+00 |
| burg | dirichlet | 0.01 | 3.3e-09 | 5.2e-14 | 2.8e-05 | 4.7e-11 | 1.0e+00 |
| burg | dirichlet | 0.1 | 3.4e-09 | 5.9e-12 | 1.7e-03 | 5.8e-11 | 9.6e-01 |
| burg | dirichlet | 0.5 | 4.0e-09 | 1.8e-15 | 3.8e-07 | 6.1e-11 | 7.9e-01 |
| burg | dirichlet | 0.9 | 1.7e-10 | 8.9e-16 | 7.8e-08 | 1.7e-10 | 6.2e-01 |
| burg | dirichlet | 0.999 | 1.2e-07 | 1.3e-15 | 2.6e-08 | 2.0e-08 | 5.9e-01 |
| burg | smoothed | 1e-06 | 8.2e-08 | 2.7e-13 | n/a | n/a | n/a |
| burg | smoothed | 0.001 | 3.3e-09 | 9.0e-13 | 8.3e-05 | 5.7e-11 | 1.0e+00 |
| burg | smoothed | 0.01 | 3.3e-09 | 5.2e-13 | 4.3e-05 | 5.7e-11 | 1.0e+00 |
| burg | smoothed | 0.1 | 3.5e-09 | 9.8e-14 | 2.1e-05 | 5.9e-11 | 9.7e-01 |
| burg | smoothed | 0.5 | 5.0e-09 | 8.4e-15 | 1.0e-06 | 7.0e-11 | 8.0e-01 |
| burg | smoothed | 0.9 | 9.5e-10 | 2.3e-16 | 1.0e-07 | 3.1e-10 | 6.1e-01 |
| burg | smoothed | 0.999 | 1.0e-07 | 4.2e-16 | 2.2e-08 | 2.0e-08 | 5.6e-01 |

Worst FD error of the oracle slope per setting: {'kl/dirichlet': '1.7e-06', 'kl/smoothed': '1.1e-06', 'kl/sparse': '1.1e-06', 'burg/dirichlet': '1.2e-07', 'burg/smoothed': '1.0e-07'}
