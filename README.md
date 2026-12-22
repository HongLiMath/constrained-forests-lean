# Constrained forests in Lean 4

This repository formalizes the main results of Hong Li's [*Breaking the 2-Approximation Barrier for Constrained Forest Problems*](https://hexagonmath.org/2612.05357v1) (Hexagon, version 1).

## Verification scope

**The proofs take external lemmas and theorems as explicit assumptions.** These include the correctness and polynomial running time of [seven standard algorithms](ExternalLibrary.lean#L18-L46) and [results on near-minimum cuts, planar graphs, and geometric coloring](ApproximationTheorem.lean#L36-L41).

Under these assumptions, Lean verifies the following results.

- [Theorem 1](ApproximationTheorem.lean#L45) establishes a polynomial-time $(2-2^{-10^{39}})$-approximation for constrained forests given a value oracle for a proper requirement function.
- [Proposition 7](RoundingAssertion.lean#L22) gives a polynomial-time procedure that returns either a forest meeting the stated cost bound or a violated inequality from (2)–(4).
- [Corollary 8](ApproximationTheorem.lean#L58) gives the same approximation guarantee relative to any feasible rational point of the strengthened relaxation.

Some intermediate lemmas are proved only for the cases needed by these results.
