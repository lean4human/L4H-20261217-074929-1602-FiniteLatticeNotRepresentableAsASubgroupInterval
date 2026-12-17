# A finite lattice with no representation as a subgroup interval

## Original statement

There exists a nonempty finite lattice $L$ such that no interval $[H,K]$ in the subgroup lattice of any finite group is order-isomorphic to $L$.

## Source or original work

The Open Problem Garden entry posted by williamdemeo has a blank author field. It conjectures a negative answer to the universal question recorded under P. P. Pálfy in the Kourovka Notebook, Problem 15.73. Taking the upper endpoint as the ambient group gives the upper-interval formulation there. OpenAI’s September 2026 manuscript claims this exact result in Theorem 1.2. Its linked Lean formalization verifies the companion colored-graph characterization. Independent discussion identifies chain rigidity as an unverified dependency of the subgroup-interval proof.

## Definitions and assumptions

For a finite group $G$ and subgroups $H\le K\le G$, the interval $[H,K]$ consists of all subgroups $J$ satisfying $H\le J\le K$, ordered by inclusion. The endpoints may coincide.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Which lattices occur as intervals in subgroup lattices of finite groups?

https://web.archive.org/web/20260615024128id_/https://openproblemgarden.org/op/which_lattices_occur_as_intervals_in_finite_groups

File SHA-256: ce5f10e95d8e7483890a6a8010cb90077cd00f167de286c3349b789f84a9139d

Open Problem Garden, node 37302, Conjecture

There exists a finite lattice that is not an interval in the subgroup lattice of a finite group.
