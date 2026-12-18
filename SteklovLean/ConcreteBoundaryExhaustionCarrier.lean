module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.GreenExhaustion
public import SteklovLean.ActualBoundarySobolevScale

@[expose] public section

/-!
# Wiring the concrete boundary geometry into `ExhaustionSetup`

## Scope, stated before the results

`SteklovLean.GreenExhaustion.ExhaustionSetup` is a bundle of **23 hypotheses** on abstract
function spaces `W2, W0, B32, B12, Adata` and abstract maps `lap, tr, cn, j32, q, om, bdry, xco`
(see that file's header).  The only term of that type in the tree used to be `trivialExhaustion`,
a **degenerate** `PUnit` witness on which every conclusion is `0 = 0`; and the promotion audit
`docs/agent-reports/promotion-audit-c.md` recorded that *no concrete `ExhaustionSetup` field had
ever been wired to the concrete catenoid/boundary geometry*.

This file makes the first concrete wiring.  It does **not** inhabit the full `ExhaustionSetup`:
the interior fields (Green's two identities `green_first`/`green_second`, the symplectic-limit
existence `om_def`, and the end decay `decay`, together with the free-boundary sign `fb`) require a
Laplace–Beltrami operator, a divergence theorem on a Riemannian surface with boundary, and an
asymptotic expansion — none of which is in Mathlib.  What it *does* do:

* **Fields 22 and 23 are proved, not assumed, on the genuine boundary geometry.**  The paper's
  `L²(∂Σ)` norm-square on `H^{3/2}(∂Σ)` is realized by the actual real Fourier boundary scale of
  `SteklovLean.BoundaryCircle.ActualBoundarySobolevScale` (`bdry f g = ⟪i₁₂(j₃₂ f), i₁₂ g⟫` on the
  genuine, infinite-dimensional real `L²` of the boundary circles).  `bdryNormSq bdry j32 f`
  therefore equals `‖i₁₂(j₃₂ f)‖²`, whence:
  - `paper1BoundaryPairingField_sq_nonneg` (field 22 `bdry_sq_nonneg`), and
  - `paper1BoundaryPairingField_sq_eq_zero` (field 23 `bdry_sq_eq_zero`, the definiteness of the
    boundary `L²` norm), from injectivity of the coefficient-preserving inclusion `i₁₂ ∘ j₃₂`.

  Both hold for the concrete scale as `concrete_bdry_sq_nonneg` / `concrete_bdry_sq_eq_zero`.  This
  is exactly the residual the audit assigned to fields 22–23 ("`L²(∂Σ)` definiteness"), discharged.

* **The residual is named precisely.**  `ConcreteBoundaryInteriorResidual` is a structure carrying
  exactly the *remaining* 21 fields of `ExhaustionSetup` over the concrete boundary spaces and maps
  (interior spaces and interior maps still abstract), and
  `ConcreteBoundaryInteriorResidual.toExhaustionSetup` assembles a full `ExhaustionSetup` from it,
  supplying fields 22 and 23 from the two theorems above.  So a later wave that inhabits this
  residual gets `ExhaustionSetup` immediately, with the boundary `L²` definiteness already done.

## Honesty note — what is *not* done here

`ConcreteBoundaryInteriorResidual` is **not inhabited** in this file.  Doing so is the interior
Green analysis and is the genuine remaining wall.  No degenerate/vacuous witness of it is built:
that would repeat the mistake of `trivialExhaustion`.  Of its 21 fields the five
`green_first`, `green_second`, `om_def`, `decay`, `fb` are the ones needing Mathlib-absent manifold
analysis; the other sixteen (the energy/flux/length functionals and their `≥ 0`, monotonicity, and
crude-estimate properties) are elementary *once those functionals are actual integrals*, which is
why they are still carried rather than proved (fixing them concretely without the divergence
theorem would risk an unsatisfiable `green_first`).
-/

open Filter Topology
open LinearMap (BilinForm)

noncomputable section

namespace SteklovLean.ConcreteBoundaryExhaustion

open SteklovLean.GreenExhaustion
open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

/-! ## 1. Boundary `L²` definiteness from an inner-product-shaped pairing

These two lemmas hold for *any* Fourier boundary Sobolev package `h`; they say the transported
boundary pairing `paper1BoundaryPairingField h` supplies fields 22 and 23 of `ExhaustionSetup`.
The concrete real scale is one such `h`. -/

section General

variable {B32 B12 V H κ : Type*}
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Finite κ] [DecidableEq κ] [Nonempty κ]

/-- The transported `H^{3/2} → H^{1/2}` inclusion is injective: it is a composition of two Fourier
coordinate equivalences and the injective coefficient-preserving inclusion. -/
theorem paper1J32Field_injective (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    Function.Injective (paper1J32Field h) := by
  intro f g hfg
  change h.b12.symm
      (conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (1 / 2 : ℝ))
        (t := (3 / 2 : ℝ)) (by norm_num) (h.b32 f)) =
    h.b12.symm
      (conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (1 / 2 : ℝ))
        (t := (3 / 2 : ℝ)) (by norm_num) (h.b32 g)) at hfg
  exact h.b32.injective
    (conjugateSymmetricFiniteHsInclusion_injective (κ := κ) (s := (1 / 2 : ℝ))
      (t := (3 / 2 : ℝ)) (by norm_num) (h.b12.symm.injective hfg))

/-- The transported `H^{1/2} → L²` inclusion (coefficient inclusion followed by real Fourier
synthesis) is injective. -/
theorem paper1I12Field_injective (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) :
    Function.Injective (paper1I12Field h) := by
  intro f g hfg
  rw [paper1I12Field_apply, paper1I12Field_apply] at hfg
  exact h.b12.injective
    (conjugateSymmetricFiniteHsInclusion_injective (κ := κ) (s := (0 : ℝ))
      (t := (1 / 2 : ℝ)) (by norm_num) (h.h0.symm.injective hfg))

/-- **Field 22 (`bdry_sq_nonneg`) for the transported boundary pairing.**  The boundary norm-square
is the real inner product of the `L²` inclusion with itself, hence `≥ 0`. -/
theorem paper1BoundaryPairingField_sq_nonneg
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) (f : B32) :
    0 ≤ bdryNormSq (paper1BoundaryPairingField h) (paper1J32Field h) f := by
  simp only [bdryNormSq, paper1BoundaryPairingField_apply]
  exact real_inner_self_nonneg

/-- **Field 23 (`bdry_sq_eq_zero`) for the transported boundary pairing.**  Definiteness of the
boundary `L²` norm on `H^{3/2}`: the norm-square vanishes only at `0`, because it is
`‖i₁₂(j₃₂ f)‖²` and `i₁₂ ∘ j₃₂` is injective. -/
theorem paper1BoundaryPairingField_sq_eq_zero
    (h : FourierBoundarySobolevEquivalences B32 B12 V H κ) (f : B32)
    (hf : bdryNormSq (paper1BoundaryPairingField h) (paper1J32Field h) f = 0) : f = 0 := by
  simp only [bdryNormSq, paper1BoundaryPairingField_apply] at hf
  have hz : paper1I12Field h (paper1J32Field h f) = 0 := inner_self_eq_zero.mp hf
  have hinj : Function.Injective (fun x => paper1I12Field h (paper1J32Field h x)) :=
    (paper1I12Field_injective h).comp (paper1J32Field_injective h)
  refine hinj ?_
  simp only [hz, map_zero]

end General

/-! ## 2. The concrete real boundary scale

Specializing the general lemmas at `fourierEquivalences κ`, whose `h0` is the *actual* real Fourier
transform of `BoundaryRealL2.BoundaryL2 κ` (a genuine infinite-dimensional real `L²`, cf.
`ActualBoundarySobolevScale.H_infinite`).  So the two boundary-definiteness fields of
`ExhaustionSetup` are honest theorems on the concrete geometry, not hypotheses. -/

section Concrete

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-- **Field 22 on the concrete boundary scale.** -/
theorem concrete_bdry_sq_nonneg (f : B32 κ) :
    0 ≤ bdryNormSq (ActualBoundarySobolevScale.bdry (κ := κ))
      (ActualBoundarySobolevScale.j32 (κ := κ)) f :=
  paper1BoundaryPairingField_sq_nonneg (fourierEquivalences κ) f

/-- **Field 23 on the concrete boundary scale**: definiteness of the genuine boundary `L²` norm on
`H^{3/2}` of the boundary circles. -/
theorem concrete_bdry_sq_eq_zero (f : B32 κ)
    (hf : bdryNormSq (ActualBoundarySobolevScale.bdry (κ := κ))
      (ActualBoundarySobolevScale.j32 (κ := κ)) f = 0) : f = 0 :=
  paper1BoundaryPairingField_sq_eq_zero (fourierEquivalences κ) f hf

end Concrete

/-! ## 3. The residual carrier and the assembly to `ExhaustionSetup`

`ConcreteBoundaryInteriorResidual` holds exactly the 21 `ExhaustionSetup` fields *other than* the
two boundary-definiteness fields, over the concrete boundary spaces `B32 κ`, `B12 κ` and the
concrete maps `ActualBoundarySobolevScale.j32`, `ActualBoundarySobolevScale.bdry`, but with the
interior spaces `W2, W0, Adata` and interior maps `lap, tr, cn, q, om, xco` still abstract.  This is
the honest residual: inhabiting it is the interior Green analysis.  **It is deliberately not
inhabited here.** -/

section Residual

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]
variable {W2 W0 Adata : Type*}
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [AddCommGroup Adata] [Module ℝ Adata]

/-- The 21 residual fields of `ExhaustionSetup` over the concrete boundary spaces/maps.  Field
numbers match `SteklovLean.GreenExhaustion.ExhaustionSetup`; fields 22–23 are absent because they
are theorems here (`concrete_bdry_sq_nonneg`, `concrete_bdry_sq_eq_zero`).

The five fields `green_first`, `green_second`, `om_def`, `decay`, `fb` are the genuinely
Mathlib-absent analytic content (Green's identities, symplectic-limit existence, end decay, the
free-boundary sign); the remaining sixteen are the exhaustion functionals and their elementary
positivity/monotonicity/estimate properties. -/
structure ConcreteBoundaryInteriorResidual
    (lap : W2 →L[ℝ] W0) (tr : W2 →L[ℝ] B32 κ) (cn : W2 →L[ℝ] B12 κ)
    (q : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata)
    (om : BilinForm ℝ Adata)
    (xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))) where
  /-- (1) truncated Dirichlet energy `∫_{Σ_R}|∇w|²`. -/
  gradSq : W2 → ℝ → ℝ
  /-- (2). -/
  gradSq_nonneg : ∀ w R, 0 ≤ gradSq w R
  /-- (3). -/
  gradSq_mono : ∀ w, Monotone (gradSq w)
  /-- (4) interior term `∫_{Σ_R} w Δw`. -/
  lapPair : W2 → ℝ → ℝ
  /-- (5). -/
  lapPair_harmonic : ∀ w : W2, lap w = 0 → ∀ R, lapPair w R = 0
  /-- (6) cut term `∫_{r=R} w ∂_ν̂ w`. -/
  cutFlux : W2 → ℝ → ℝ
  /-- (7) **Green's first identity on `Σ_R`** — absent from Mathlib (divergence theorem). -/
  green_first : ∀ (w : W2) (R : ℝ),
    gradSq w R + lapPair w R =
      ActualBoundarySobolevScale.bdry (tr w) (cn w) + cutFlux w R
  /-- (8) cut term of Green's second identity. -/
  cutPair : W2 → W2 → ℝ → ℝ
  /-- (9) **Green's second identity on `Σ_R`** — absent from Mathlib. -/
  green_second : ∀ (u v : W2), lap u = 0 → lap v = 0 → ∀ R : ℝ,
    (ActualBoundarySobolevScale.bdry (tr v) (cn u) -
        ActualBoundarySobolevScale.bdry (tr u) (cn v)) + cutPair u v R = 0
  /-- (10) **existence of the symplectic limit** — absent from Mathlib (asymptotic analysis). -/
  om_def : ∀ u v : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)),
    Tendsto (fun R ↦ cutPair (u : W2) (v : W2) R) atTop (𝓝 (om (q u) (q v)))
  /-- (11) `sup_{r=R}|w|`. -/
  supAbs : W2 → ℝ → ℝ
  /-- (12). -/
  supAbs_nonneg : ∀ w R, 0 ≤ supAbs w R
  /-- (13) `sup_{r=R}|∇w|_g`. -/
  supGrad : W2 → ℝ → ℝ
  /-- (14). -/
  supGrad_nonneg : ∀ w R, 0 ≤ supGrad w R
  /-- (15) `length({r=R})`. -/
  cutLen : ℝ → ℝ
  /-- (16). -/
  cutLen_nonneg : ∀ R, 0 ≤ cutLen R
  /-- (17) crude bound on the cut term. -/
  cutFlux_le : ∀ (w : W2) (R : ℝ), |cutFlux w R| ≤ supAbs w R * supGrad w R * cutLen R
  /-- (18) length constant. -/
  lenC : ℝ
  /-- (19) `length({r=R}) = O(R)`. -/
  cutLen_le : ∀ R : ℝ, 1 ≤ R → cutLen R ≤ lenC * R
  /-- (20) **end decay `q(h)=0 ⇒ h=O(r⁻²)`** — absent from Mathlib (asymptotic expansion). -/
  decay : ∀ w : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)), q w = 0 →
    ∃ C R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      supAbs (w : W2) R ≤ C / R ^ 2 ∧ supGrad (w : W2) R ≤ C / R ^ 3
  /-- (21) **free-boundary condition `∂_ν x_i = -x_i`** — needs the concrete conormal map, still
  unbuilt on this carrier. -/
  fb : ∀ i, cn ((xco i : W2)) =
    -(ActualBoundarySobolevScale.j32 (tr ((xco i : W2))))

/-- **Assembly.**  From the residual carrier, build a full `ExhaustionSetup` over the concrete
boundary spaces and maps, supplying fields 22 and 23 from the boundary-`L²` definiteness theorems.
This is a genuine `ExhaustionSetup` (all 23 fields), conditional on the interior residual. -/
def ConcreteBoundaryInteriorResidual.toExhaustionSetup
    {lap : W2 →L[ℝ] W0} {tr : W2 →L[ℝ] B32 κ} {cn : W2 →L[ℝ] B12 κ}
    {q : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata}
    {om : BilinForm ℝ Adata}
    {xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))}
    (D : ConcreteBoundaryInteriorResidual lap tr cn q om xco) :
    ExhaustionSetup lap tr cn (ActualBoundarySobolevScale.j32 (κ := κ)) q om
      (ActualBoundarySobolevScale.bdry (κ := κ)) xco where
  gradSq := D.gradSq
  gradSq_nonneg := D.gradSq_nonneg
  gradSq_mono := D.gradSq_mono
  lapPair := D.lapPair
  lapPair_harmonic := D.lapPair_harmonic
  cutFlux := D.cutFlux
  green_first := D.green_first
  cutPair := D.cutPair
  green_second := D.green_second
  om_def := D.om_def
  supAbs := D.supAbs
  supAbs_nonneg := D.supAbs_nonneg
  supGrad := D.supGrad
  supGrad_nonneg := D.supGrad_nonneg
  cutLen := D.cutLen
  cutLen_nonneg := D.cutLen_nonneg
  cutFlux_le := D.cutFlux_le
  lenC := D.lenC
  cutLen_le := D.cutLen_le
  decay := D.decay
  fb := D.fb
  bdry_sq_nonneg := fun f => concrete_bdry_sq_nonneg f
  bdry_sq_eq_zero := fun f hf => concrete_bdry_sq_eq_zero f hf

/-- **Conditional inhabitation.**  Given the interior residual over the concrete boundary geometry,
`ExhaustionSetup` is inhabited.  The two boundary-definiteness fields are already discharged inside
`toExhaustionSetup`; only the interior residual remains to be supplied by a future wave. -/
theorem nonempty_exhaustionSetup_of_residual
    {lap : W2 →L[ℝ] W0} {tr : W2 →L[ℝ] B32 κ} {cn : W2 →L[ℝ] B12 κ}
    {q : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata}
    {om : BilinForm ℝ Adata}
    {xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))}
    (D : ConcreteBoundaryInteriorResidual lap tr cn q om xco) :
    Nonempty (ExhaustionSetup lap tr cn (ActualBoundarySobolevScale.j32 (κ := κ)) q om
      (ActualBoundarySobolevScale.bdry (κ := κ)) xco) :=
  ⟨D.toExhaustionSetup⟩

end Residual

end SteklovLean.ConcreteBoundaryExhaustion

section AxiomCheck
open SteklovLean.ConcreteBoundaryExhaustion

/-- info: 'SteklovLean.ConcreteBoundaryExhaustion.paper1J32Field_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paper1J32Field_injective
/-- info: 'SteklovLean.ConcreteBoundaryExhaustion.paper1I12Field_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paper1I12Field_injective
/-- info: 'SteklovLean.ConcreteBoundaryExhaustion.paper1BoundaryPairingField_sq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paper1BoundaryPairingField_sq_nonneg
/-- info: 'SteklovLean.ConcreteBoundaryExhaustion.paper1BoundaryPairingField_sq_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paper1BoundaryPairingField_sq_eq_zero
/-- info: 'SteklovLean.ConcreteBoundaryExhaustion.concrete_bdry_sq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concrete_bdry_sq_nonneg
/-- info: 'SteklovLean.ConcreteBoundaryExhaustion.concrete_bdry_sq_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concrete_bdry_sq_eq_zero
/-- info: 'SteklovLean.ConcreteBoundaryExhaustion.ConcreteBoundaryInteriorResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConcreteBoundaryInteriorResidual
/-- info: 'SteklovLean.ConcreteBoundaryExhaustion.ConcreteBoundaryInteriorResidual.toExhaustionSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConcreteBoundaryInteriorResidual.toExhaustionSetup
/-- info: 'SteklovLean.ConcreteBoundaryExhaustion.nonempty_exhaustionSetup_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_exhaustionSetup_of_residual
end AxiomCheck
