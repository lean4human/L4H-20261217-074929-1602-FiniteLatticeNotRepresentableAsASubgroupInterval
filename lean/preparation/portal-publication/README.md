# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A finite lattice with no representation as a subgroup interval

## Original statement

    There exists a nonempty finite lattice $L$ such that no interval $[H,K]$ in the subgroup lattice of any finite group is order-isomorphic to $L$.

## Source or original work

    The Open Problem Garden entry posted by williamdemeo has a blank author field. It conjectures a negative answer to the universal question recorded under P. P. Pálfy in the Kourovka Notebook, Problem 15.73. Taking the upper endpoint as the ambient group gives the upper-interval formulation there. OpenAI’s September 2026 manuscript claims this exact result in Theorem 1.2. Its linked Lean formalization verifies the companion colored-graph characterization. Independent discussion identifies chain rigidity as an unverified dependency of the subgroup-interval proof.

## Definitions and assumptions

    For a finite group $G$ and subgroups $H\le K\le G$, the interval $[H,K]$ consists of all subgroups $J$ satisfying $H\le J\le K$, ordered by inclusion. The endpoints may coincide.
