# Steklov spectra on exterior free-boundary minimal surfaces — Lean formalization

Lean 4 (v4.35.0) / Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`)
formalization of the main spectral results of

> Igor Kozyrev, *Steklov Spectra on Non-Compact Exterior Free-Boundary
> Minimal Surfaces*, arXiv:2609.29318.

Author and maintainer: Igor Kozyrev (ORCID 0009-0001-9099-7320).
Licence: Apache-2.0 (see `LICENSE`).

## What is proved

The statement file is `SteklovLean/Palomar/Paper1/ChallengeV2.lean`; it
imports only Mathlib. The proofs are in `SolutionV2.lean` and the library
`SteklovLean`. `comparator.json` lists three theorems.

* **`Palomar.Paper1.main_body`.** A free-boundary minimal surface in ℝ³
  outside the unit ball with one regular (graphical) end. Every Lagrangian
  normalization of the asymptotic data gives a self-adjoint realization of
  the Dirichlet-to-Neumann operator with compact resolvent. If the surface is
  not planar, exactly one normalization is compatible with the coordinate
  functions, and its negative spectrum is {−1} with multiplicity 3.

* **`Palomar.Paper1.codimension`.** An intrinsic surface with boundary and
  L ≥ 1 regular ends, with truncation orders N_l ≥ 1 and
  N = Σ (2N_l + 1). Every Lagrangian complement W of the trace space q(K)
  gives a self-adjoint realization on L²(∂M, ds) with compact resolvent and
  form domain H¹. For a proper minimal immersion into ℝⁿ outside the ball,
  let X be the admissible coordinate directions and k = dim X − dim X₀. Then:
  the complements containing V = q(X) form a nonempty affine family of
  dimension (N−k)(N−k+1)/2; every admissible coordinate boundary function is
  a (−1)-eigenfunction of every such realization; and if k = N the
  normalization is unique and its negative spectrum is {−1} with
  multiplicity N.

* **`Palomar.Paper1.fraser_sargent`.** The hypotheses are not vacuous: the
  literal subset EFS₂,₁ ⊂ ℝ⁴, an exterior Fraser–Sargent surface in the
  sense of Medvedev–Morozov (Math. Nachr. 298 (2025)) (the image of
  F(t,θ) = s(2 sinh t cos θ, 2 sinh t sin θ, cosh 2t cos 2θ, cosh 2t sin 2θ),
  t ≥ T, with 2 tanh T tanh 2T = 1), with its inclusion map, is such a
  surface: one end of multiplicity 2, N = 3, X = span{e₁, e₂}, k = 2.

## Limitations

* Not formalized from the paper's thm:codim_discrete: the description of the
  operator as a classical pseudodifferential operator of order 1 with symbol
  |ξ|, and the comparison of counting functions with a compactified operator.
* The compact case L = 0 and N_l = 0 are excluded.
* For k < N no uniqueness and no description of the negative spectrum is
  claimed.
* Regular ends are hypotheses. The passage from finite total curvature to
  regular ends (Huber, Osserman, Schoen) is not part of this entry.
* `main_body` (graphical end in ℝ³) and `codimension` (intrinsic ends) are
  stated separately; the identification of the two end packages is not
  claimed.
* Axioms: only `propext`, `Classical.choice`, `Quot.sound`.

## How it was produced

The mathematics and the paper are by the author. The Lean code was written
by an AI coding agent (OpenAI Codex) from goal documents. A second agent
(Anthropic Claude) coordinated the work and re-ran the checks independently.
The author read and approved every statement in the Challenge file and one
semantic correction of a definition. Details are in `formalization.yaml`.

This repository is a self-contained slice of a larger private development;
`SLICE_PROVENANCE.json` records the source commit and hashes.

## Checking

```
lake exe cache get
lake build
```

The Comparator configuration is `comparator.json` (challenge module
`SteklovLean.Palomar.Paper1.ChallengeV2`, solution module
`SteklovLean.Palomar.Paper1.SolutionV2`).

A clean build took about 1 h 50 min on a 12-core server.
