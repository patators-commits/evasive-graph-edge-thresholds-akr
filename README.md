# Decision-Tree Polynomial Divisibility and Universal Evasiveness of Edge-Count Threshold Graph Properties

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25664146.svg)](https://doi.org/10.5281/zenodo.25664146)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional Lean 4.37.1 + Mathlib v4.37.1 formalization (zero sorry, zero native_decide) proving that any adaptive edge-query decision tree of depth d computing a graph property P on n vertices forces (1 + z)^(C(n, 2) - d) to divide the edge-enumerator polynomial of P in Z[z], establishing full C(n, 2) evasiveness whenever the alternating Euler characteristic sum is nonzero and for every nontrivial edge-threshold property k < |E(G)|.

## Verified Theorems (`Lean 4.37.1`, `0 sorry`, `0 native_decide`)

- `AanderaaKarpRosenbergConjecture.edge_profile_dvd`
- `AanderaaKarpRosenbergConjecture.isEvasive_of_signed_sum`
- `AanderaaKarpRosenbergConjecture.edge_threshold_isEvasive`
