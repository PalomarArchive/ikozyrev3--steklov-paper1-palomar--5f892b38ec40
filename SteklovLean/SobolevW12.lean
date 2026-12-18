module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.WeightedL2
public import SteklovLean.SobolevObstruction
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# `W^{1,2}_delta` as a Meyers-Serrin completion

The pointwise definition of the weighted Sobolev space -- `f` is in the space iff
`INT |f|^2 rho^(2d) dV < inf` and `INT |df|_g^2 rho^(2d+2) dV < inf`, with `|df|_g` read as the
fibre norm of `mfderiv` -- was REFUTED in `SteklovLean.SobolevObstruction`: `mfderiv` is defined
to be zero wherever the function fails to be differentiable, so the gradient term imposes nothing,
the Heaviside step belongs to the set for every `delta`, the set is not invariant under
modification on a null set, and it is not even a linear subspace.

This file carries out the repair: the Meyers-Serrin "H" definition.  One restricts to functions
whose differential is meaningful and COMPLETES.  No weak derivative is needed -- Mathlib has none
on a manifold.

## What is proved

1. **The carrier.**  `HasContGrad I f` says `f` is `MDifferentiable` AND its differential is
   represented, metrically, by a CONTINUOUS section `X` of the tangent bundle
   (`mvfderiv I f x w = <X x, w>`).  `C1d I mu b rho delta` is the set of such `f` with finite
   `W^{1,2}_delta` norm, and it is a genuine `Submodule R (M -> R)`
   (`HasContGrad.add`, `HasContGrad.const_smul`, `HasContGrad.zero`).

   Why the *continuous section*, and not just `C^1`?  The pointwise triangle inequality
   `dfNorm_add_le` was never the obstacle -- it is already in the package.  The obstacle is
   MEASURABILITY: `MemLp` bundles `AEStronglyMeasurable`, and `AEStronglyMeasurable (dfNorm I (f+g))`
   does NOT follow from the same for `f` and `g`, because `dfNorm` is not additive.  Mathlib has no
   lemma giving continuity of `x |-> ||mvfderiv I f x||` from `C^1`-ness alone (no continuity of
   `mvfderiv` as a bundle section, no norm-continuity for sections of a Riemannian bundle), which
   is exactly why the package's `MemW12Pointwise.add` has to CARRY the measurability as a
   hypothesis.  Carrying a continuous representing vector field discharges it
   (`HasContGrad.measurable_dfNorm`), and the class of such fields is closed under `+` and `smul`
   via `ContMDiff.add_section` / `ContMDiff.const_smul_section` at order `0`.

2. **The seminorm.**  `N(f) = sqrt(||f||^2_{L^2_delta} + || |df|_g ||^2_{L^2_{delta+1}})` is an
   `AddGroupSeminorm` on the carrier (`w12Seminorm`), absolutely homogeneous
   (`w12Seminorm_smul`).  Note the shift: the `j=1` term carries the exponent `2delta + 2`, i.e.
   one derivative COSTS exactly one power of `rho`, the exponent RISING so that both terms
   impose the same admissibility threshold.

3. **The space.**  `W12 = UniformSpace.Completion (C1dT ...)`.  It is a Banach space for free
   (`w12NormedAddCommGroup`, `w12NormedSpace`, `w12_completeSpace`) and in fact a HILBERT space
   (`instInnerProductSpaceW12`): the parallelogram law is proved on the carrier
   (`w12_parallelogram`) by integrating the POINTWISE parallelogram law for `|df|_g`
   (`dfNorm_parallelogram`, obtained by transporting `parallelogram_law_with_norm_mul` through
   `InnerProductSpace.toDual` in the fibre dual), and then lifted to the completion by density.

4. **The inclusion.**  `inclusionW12 : W12 ->L L^2_delta` is the continuous extension of `f |-> f`;
   `inclusionW12_coe` says it really is `f |-> f` on the dense part, `inclusionW12_unique` that it
   is the only continuous extension, `norm_inclusionW12_le` that it is a contraction.

5. **Non-vacuity, on the two-chart manifold with boundary `Set.Icc (0:R) 1`.**
   * `Icc.w12_ne_zero`: the space is not the zero space.
   * `Icc.delta_matters_C1d`: with the weight `rhoPos`, which VANISHES at the left endpoint (so `rho^(2 delta)`
     blows up for `delta < 0` and `INT rho^{-2} dV = inf`; `rhoPos` itself is bounded by 1)
     the same function is in the carrier at `delta = 0` and out of it at `delta = -1`, so `delta`
     is not inert.
   * `Icc.step_not_mem_C1d`, `Icc.gBlow_not_mem_C1d`: the Heaviside step -- WRONGLY admitted by the
     refuted pointwise definition -- is excluded, and the carrier is a proper subset.
   * `Icc.gradient_slot_nondegenerate`: **the gradient slot is not degenerate.**  The coordinate
     function `p |-> p` lies in the carrier and has `|df|_g = 1` at EVERY point, so the `2delta+2`
     slot of the norm is strictly positive and the construction is not formally
     indistinguishable from `W^{0,2}_delta`.  The differential is computed BY HAND through
     `writtenInExtChartAt` in both charts, at every point including the two boundary points; the
     right chart REVERSES ORIENTATION, so the gradient field is `+e_0` in the left chart and
     `-e_0` at the top endpoint, and its continuity as a section of the tangent bundle is proved
     through the package's chart frames and `Trivialization.continuousAt_symm_prodMk_left`.

## Two traps recorded

* **`Pi.uniformSpace`.**  `M -> R` is a Pi type and carries the uniformity of uniform convergence,
  so the SUBTYPE `↥(C1d ...)` inherits a `UniformSpace` instance that has nothing to do with the
  `W^{1,2}_delta` seminorm, and instance search silently prefers it -- completing the bare subtype
  completes it for the WRONG uniformity.  `C1dT` is a `def` wrapper precisely to block that
  instance.  (Symptom, if one forgets: `IsUniformAddGroup ↥(C1d ...)` fails to synthesize.)
* **`NormSMulClass R (TangentSpace I x ->L[R] R)` does not synthesize**, so `norm_smul` is
  unavailable on the differential; absolute homogeneity and the parallelogram law in the fibre
  dual must be routed through `InnerProductSpace.toDual`, which needs
  `CompleteSpace (TangentSpace I x)` -- here obtained from `[FiniteDimensional R E]`.  Dropping
  that instance downstream silently collapses the Hilbert route to Banach.

## What is ASSUMED

`[FiniteDimensional R E]` (for the fibre dual), `[IsContinuousRiemannianBundle E (TangentSpace I)]`
and `[IsManifold I 1 M]` (for the continuity of `|df|_g` and for the section calculus),
`[SecondCountableTopology M]`, `[BorelSpace M]`, and a Haar measure `mu` with a basis `b` on `E`
to name the Riemannian measure.  `rho` is an arbitrary real function; positivity of `rho` is used
only where stated.

## What is NOT proved (and is the honest frontier)

* **Density** — the ONLY point of this construction still open: that the carrier is dense in the
  "true" `W^{1,2}_delta`, i.e. the Meyers-Serrin theorem `H = W`.  This file DEFINES the space to be the completion; identifying it with a space
  of functions-with-weak-derivatives is impossible in Mathlib today (no weak derivative on a
  manifold, no cotangent bundle, no Bochner `L^p` of bundle sections).  On the witness the
  identification is nevertheless available, by a route that needs no weak derivative:
  `SteklovLean.W12Injective`'s `Icc.mem_range_incl_iff` shows the image of the completion in
  `L^2_delta` is exactly the primitives of `L^2` densities, i.e. `H^1([0,1])`.
* **Injectivity of `inclusionW12` is no longer open.**  It is EQUIVALENT to closability of the
  gradient (`SteklovLean.W12Injective.injective_inclusionW12_iff_gradClosable`), it is proved on
  the witness `Icc 0 1` for every `delta` (`Icc.injective_inclusionW12_witness`), and it is now
  proved on ANY Riemannian manifold with a continuous strictly positive weight, in
  `SteklovLean.ClosableManifold.injective_inclusionW12`.  So the elements of the completion ARE
  honest classes of functions.
* **`ContMDiff I 𝓘(ℝ,ℝ) 1 f → HasContGrad I f` is not proved HERE**, but it is no longer open:
  `SteklovLean.ContGrad.hasContGrad_of_contMDiff` proves it on ANY Riemannian manifold, so the
  carrier `C1d` IS the intended `C^1 ∩ W^{1,2}_delta` and the completion is the closure of the
  intended class.  The ingredient Mathlib was missing is that raising an index preserves
  continuity -- the fibrewise Riesz isomorphism of a Riemannian bundle varying continuously with
  the base point -- supplied by `SteklovLean.RiemannianGradient`.  `HasContGrad` still carries the
  representing vector field as an existential, because that is what discharges the MEASURABILITY
  of `|df|_g` in `HasContGrad.add`; the point is that the clause now costs nothing.  On the
  witness the same statement was already available by hand
  (`SteklovLean.W12Injective.Icc.hasContGrad_iff_contMDiff`).
* **Junk-value hazard, latent.**  `aTerm`, `bTerm` and `w12Norm` are total on `M → ℝ` and defined
  as `(eLpNorm ...).toReal`, so a function of INFINITE weighted norm silently gets `0`.  This is
  the same shape of trap that killed the pointwise definition.  It is harmless here only because
  membership of `C1d` forces `MemLp`; any future lemma about `aTerm`/`bTerm` for an ARBITRARY `f`
  must be checked against it.
* The **closure-inside-a-product** framing (`W^{1,2}` as the closure of the graph
  `f |-> (f, df)` inside `L^2_delta (+) L^2_{delta+1}`) is NOT used, and cannot be: the honest
  second component needs an `L^2` space of sections of the COTANGENT bundle, which Mathlib cannot
  express, and the substitute `f |-> |df|_g` is not linear, so neither
  `SeminormedAddCommGroup.induced` nor `InnerProductSpace.induced` applies.  See the report.
-/


open MeasureTheory SteklovLean.Pointwise Bundle
open scoped ENNReal Manifold RealInnerProductSpace ContDiff


noncomputable section

namespace SteklovLean.MS

/-! ## 1. Fibre-dual facts -/

section Fibre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

theorem dual_parallelogram (x : M) (φ ψ : TangentSpace I x →L[ℝ] ℝ) :
    ‖φ + ψ‖ * ‖φ + ψ‖ + ‖φ - ψ‖ * ‖φ - ψ‖ = 2 * (‖φ‖ * ‖φ‖ + ‖ψ‖ * ‖ψ‖) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
  set L := InnerProductSpace.toDual ℝ (TangentSpace I x)
  have h1 : ∀ χ : TangentSpace I x →L[ℝ] ℝ, ‖L.symm χ‖ = ‖χ‖ := fun χ ↦ L.symm.norm_map χ
  have hadd : L.symm (φ + ψ) = L.symm φ + L.symm ψ := by simp
  have hsub : L.symm (φ - ψ) = L.symm φ - L.symm ψ := by simp
  have := parallelogram_law_with_norm_mul ℝ (L.symm φ) (L.symm ψ)
  rw [← hadd, ← hsub, h1, h1, h1, h1] at this
  exact this

theorem dual_norm_smul (x : M) (c : ℝ) (φ : TangentSpace I x →L[ℝ] ℝ) :
    ‖c • φ‖ = |c| * ‖φ‖ := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
  set L := InnerProductSpace.toDual ℝ (TangentSpace I x)
  have h1 : ∀ χ : TangentSpace I x →L[ℝ] ℝ, ‖L.symm χ‖ = ‖χ‖ := fun χ ↦ L.symm.norm_map χ
  have hs : L.symm (c • φ) = c • L.symm φ := by simp
  rw [← h1 (c • φ), hs, norm_smul, Real.norm_eq_abs, h1]

/-- **Parallelogram law for `|df|_g`.** -/
theorem dfNorm_parallelogram {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) :
    dfNorm I (f + g) x * dfNorm I (f + g) x + dfNorm I (f - g) x * dfNorm I (f - g) x
      = 2 * (dfNorm I f x * dfNorm I f x + dfNorm I g x * dfNorm I g x) := by
  unfold dfNorm
  rw [mvfderiv_add hf hg, mvfderiv_sub hf hg]
  exact dual_parallelogram I x (mvfderiv I f x) (mvfderiv I g x)

/-- absolute homogeneity of `|df|_g` -/
theorem dfNorm_smul {f : M → ℝ} (c : ℝ) {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    dfNorm I (fun y ↦ c * f y) x = |c| * dfNorm I f x := by
  unfold dfNorm
  have : (fun y ↦ c * f y) = (fun _ : M ↦ c) • f := by funext y; simp [Pi.smul_apply']
  rw [this, mvfderiv_smul (mdifferentiableAt_const) hf, mvfderiv_const]
  simp only [ContinuousLinearMap.zero_smulRight, add_zero]
  exact dual_norm_smul I x c (mvfderiv I f x)

end Fibre

/-! ## 2. The carrier: `C¹` with a continuous gradient field -/

section Carrier

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

/-- `f` is `C¹` with a *continuous gradient field*: it is `MDifferentiable`, and its differential
is represented, metrically, by a continuous section `X` of the tangent bundle. -/
def HasContGrad (f : M → ℝ) : Prop :=
  MDifferentiable I 𝓘(ℝ, ℝ) f ∧
    ∃ X : ∀ x : M, TangentSpace I x,
      Continuous (fun x : M ↦
        (TotalSpace.mk' E x (X x) : TotalSpace E (fun x : M ↦ TangentSpace I x))) ∧
      ∀ (x : M) (w : TangentSpace I x), mvfderiv I f x w = ⟪X x, w⟫

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.mdifferentiable {f : M → ℝ} (hf : HasContGrad I f) :
    MDifferentiable I 𝓘(ℝ, ℝ) f := hf.1

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.const (c : ℝ) : HasContGrad I (fun _ : M ↦ c) := by
  refine ⟨fun x ↦ mdifferentiableAt_const, fun x ↦ (0 : TangentSpace I x), ?_, ?_⟩
  · exact Trivialization.continuous_zeroSection ℝ (F := E) (E := fun x : M ↦ TangentSpace I x)
  · intro x w
    rw [mvfderiv_const]
    simp

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.zero : HasContGrad I (0 : M → ℝ) := HasContGrad.const I 0

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.add {f g : M → ℝ} (hf : HasContGrad I f) (hg : HasContGrad I g) :
    HasContGrad I (f + g) := by
  obtain ⟨hfd, X, hXc, hXr⟩ := hf
  obtain ⟨hgd, Y, hYc, hYr⟩ := hg
  refine ⟨fun x ↦ (hfd x).add (hgd x), X + Y, ?_, ?_⟩
  · rw [← contMDiff_zero_iff (I := I) (I' := I.prod 𝓘(ℝ, E))] at hXc hYc ⊢
    exact hXc.add_section hYc
  · intro x w
    rw [mvfderiv_add (hfd x) (hgd x)]
    simp only [add_apply, hXr x w, hYr x w, Pi.add_apply]
    rw [inner_add_left]

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.const_smul {f : M → ℝ} (c : ℝ) (hf : HasContGrad I f) :
    HasContGrad I (c • f) := by
  obtain ⟨hfd, X, hXc, hXr⟩ := hf
  refine ⟨fun x ↦ (hfd x).const_smul c, c • X, ?_, ?_⟩
  · rw [← contMDiff_zero_iff (I := I) (I' := I.prod 𝓘(ℝ, E))] at hXc ⊢
    exact hXc.const_smul_section
  · intro x w
    have hcf : (c • f) = (fun _ : M ↦ c) • f := rfl
    rw [hcf, mvfderiv_smul mdifferentiableAt_const (hfd x), mvfderiv_const]
    simp only [ContinuousLinearMap.zero_smulRight, add_zero,
      FunLike.coe_smul, Pi.smul_apply, hXr x w, smul_eq_mul, real_inner_smul_left]

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem HasContGrad.neg {f : M → ℝ} (hf : HasContGrad I f) : HasContGrad I (-f) := by
  have := hf.const_smul I (-1)
  simpa using this

omit [FiniteDimensional ℝ E] in
theorem HasContGrad.continuous_dfNorm {f : M → ℝ} (hf : HasContGrad I f) :
    Continuous (dfNorm I f) := by
  obtain ⟨-, X, hXc, hXr⟩ := hf
  exact continuous_dfNorm_of_representative I hXc hXr

omit [FiniteDimensional ℝ E] in
theorem HasContGrad.measurable_dfNorm [MeasurableSpace M] [BorelSpace M] {f : M → ℝ}
    (hf : HasContGrad I f) : Measurable (dfNorm I f) :=
  (hf.continuous_dfNorm I).measurable

end Carrier

/-! ## 3. `ℓ²`-combination of two nonnegative quantities -/

theorem l2pair_mono {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ a') (hb' : b ≤ b') :
    Real.sqrt (a * a + b * b) ≤ Real.sqrt (a' * a' + b' * b') :=
  Real.sqrt_le_sqrt (add_le_add (mul_self_le_mul_self ha ha') (mul_self_le_mul_self hb hb'))

theorem l2pair_triangle (a b a' b' : ℝ) :
    Real.sqrt ((a + a') * (a + a') + (b + b') * (b + b'))
      ≤ Real.sqrt (a * a + b * b) + Real.sqrt (a' * a' + b' * b') := by
  have key : ∀ u v : ℝ, ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖
      = Real.sqrt (u * u + v * v) := by
    intro u v
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, sq]
  have h := norm_add_le (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 ![a', b'] : EuclideanSpace ℝ (Fin 2))
  rw [key a b, key a' b'] at h
  refine le_trans (le_of_eq ?_) h
  rw [← key (a + a') (b + b')]
  congr 1
  ext i
  fin_cases i <;> simp

theorem l2pair_smul (c a b : ℝ) :
    Real.sqrt ((|c| * a) * (|c| * a) + (|c| * b) * (|c| * b))
      = |c| * Real.sqrt (a * a + b * b) := by
  have : (|c| * a) * (|c| * a) + (|c| * b) * (|c| * b) = (|c| * |c|) * (a * a + b * b) := by ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (abs_nonneg c)]

theorem l2pair_le_left {a b : ℝ} (ha : 0 ≤ a) : a ≤ Real.sqrt (a * a + b * b) := by
  have h : Real.sqrt (a * a) ≤ Real.sqrt (a * a + b * b) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg b])
  rwa [Real.sqrt_mul_self ha] at h

/-! ## 4. `L²`-squared norms as integrals; the parallelogram trick -/

theorem eLpNorm_toReal_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ}
    (h : MemLp g 2 ν) : (eLpNorm g 2 ν).toReal ^ 2 = ∫ x, g x ^ 2 ∂ν := by
  have hG : ‖h.toLp g‖ = (eLpNorm g 2 ν).toReal := Lp.norm_toLp g h
  have h1 : ⟪h.toLp g, h.toLp g⟫ = ‖h.toLp g‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [← hG, ← h1, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp h] with x hx
  simp [hx, sq]

/-- If four `L²` functions satisfy the parallelogram identity POINTWISE, their `L²` norms satisfy
it.  Used twice: for the `j = 0` slot (where it is the trivial real identity) and for the
`j = 1` slot (where it is `dfNorm_parallelogram`). -/
theorem parallelogram_of_pointwise {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p q r s : α → ℝ} (hp : MemLp p 2 ν) (hq : MemLp q 2 ν) (hr : MemLp r 2 ν) (hs : MemLp s 2 ν)
    (hpt : ∀ x, p x ^ 2 + q x ^ 2 = 2 * (r x ^ 2 + s x ^ 2)) :
    (eLpNorm p 2 ν).toReal ^ 2 + (eLpNorm q 2 ν).toReal ^ 2
      = 2 * ((eLpNorm r 2 ν).toReal ^ 2 + (eLpNorm s 2 ν).toReal ^ 2) := by
  rw [eLpNorm_toReal_sq hp, eLpNorm_toReal_sq hq, eLpNorm_toReal_sq hr, eLpNorm_toReal_sq hs,
    ← integral_add hp.integrable_sq hq.integrable_sq,
    ← integral_add hr.integrable_sq hs.integrable_sq, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hpt)

/-! ## 5. The pre-Hilbert carrier `C¹_δ` -/

section Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

/-- the weighted measure of the `j = 0` term -/
abbrev mu0 : Measure M := (riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ))

/-- the weighted measure of the `j = 1` term (exponent `2δ + 2`: the weight RISES with each
derivative — the dissertation's convention `∑_j ∫ |∇^j f|² ρ^{2δ+2j}`).

The sign of the shift is `+`, not `-`, precisely so that both terms of the norm impose the SAME
admissibility threshold on a mode `r^α`, namely `α < -δ-1`: differentiating a mode lowers its
growth rate by one, and the RISING weight exactly pays that back, so no term of the norm is
strictly weaker or stronger than another.  (A `-` here would make the two terms disagree; that
sign error lived in this package for months.) -/
abbrev mu1 : Measure M := (riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 2))

/-- The weighted measure of the j = 2 slot. Its exponent is 2delta + 4, exactly the L2 weight at delta + 2 required for the Laplacian target in Paper 1. -/
abbrev mu2 : Measure M := (riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 4))

/-- The Hessian slot has precisely the target weight of W02 at shifted parameter delta + 2. -/
theorem mu2_eq_mu0_shift_two :
    mu2 I μ b rho δ = mu0 I μ b rho (δ + 2) := by
  change (riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 4)) =
    (riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * (δ + 2)))
  have hshift : (2 * δ + 4 : ℝ) = 2 * (δ + 2) := by ring
  rw [hshift]

/-- `‖f‖_{L²_δ}` -/
def aTerm (f : M → ℝ) : ℝ := (eLpNorm f 2 (mu0 I μ b rho δ)).toReal

/-- `‖ |df|_g ‖_{L²_{δ+1}}` -/
def bTerm (f : M → ℝ) : ℝ := (eLpNorm (dfNorm I f) 2 (mu1 I μ b rho δ)).toReal

/-- `N(f) = sqrt( ‖f‖²_{L²_δ} + ‖|df|_g‖²_{L²_{δ+1}} )` -/
def w12Norm (f : M → ℝ) : ℝ :=
  Real.sqrt (aTerm I μ b rho δ f * aTerm I μ b rho δ f
    + bTerm I μ b rho δ f * bTerm I μ b rho δ f)

theorem aTerm_nonneg (f : M → ℝ) : 0 ≤ aTerm I μ b rho δ f := ENNReal.toReal_nonneg
theorem bTerm_nonneg (f : M → ℝ) : 0 ≤ bTerm I μ b rho δ f := ENNReal.toReal_nonneg
theorem w12Norm_nonneg (f : M → ℝ) : 0 ≤ w12Norm I μ b rho δ f := Real.sqrt_nonneg _

/-- **The carrier**: `C¹` functions with continuous gradient and finite `W^{1,2}_δ` norm.
This IS a linear subspace: the previous, pointwise, definition was not. -/
def C1d : Submodule ℝ (M → ℝ) where
  carrier := {f | HasContGrad I f ∧ MemW12Pointwise I μ b rho δ f}
  zero_mem' := ⟨HasContGrad.zero I, MemW12Pointwise.zero I μ b δ⟩
  add_mem' := by
    rintro f g ⟨hfc, hfm⟩ ⟨hgc, hgm⟩
    refine ⟨hfc.add I hgc, ?_⟩
    exact MemW12Pointwise.add I μ b hfm hgm (fun x ↦ hfc.1 x) (fun x ↦ hgc.1 x)
      (((hfc.add I hgc).measurable_dfNorm I).aestronglyMeasurable)
  smul_mem' := by
    rintro c f ⟨hfc, hfm⟩
    refine ⟨hfc.const_smul I c, hfm.1.const_smul c, ?_⟩
    have hpt : dfNorm I (c • f) = |c| • dfNorm I f := by
      funext x
      have : (c • f) = fun y ↦ c * f y := rfl
      rw [this, dfNorm_smul I c (hfc.1 x)]
      rfl
    rw [hpt]
    exact hfm.2.const_smul _

@[simp] theorem mem_C1d {f : M → ℝ} :
    f ∈ C1d I μ b rho δ ↔ HasContGrad I f ∧ MemW12Pointwise I μ b rho δ f := Iff.rfl

/-- **The carrier, as a type of its own.**  Deliberately a `def`, not an abbreviation: `M → ℝ` is
a Pi type and so carries `Pi.uniformSpace`, whence the subtype `↥(C1d …)` inherits a uniform
structure (uniform convergence) that has nothing to do with the `W^{1,2}_δ` seminorm.  Completing
the bare subtype would complete it for the WRONG uniformity — the instance is found, and silently.
The wrapper blocks it, so that the seminorm's own uniformity is the only one available. -/
def C1dT : Type _ := ↥(C1d I μ b rho δ)

namespace C1dT

instance instAddCommGroup : AddCommGroup (C1dT I μ b rho δ) :=
  inferInstanceAs (AddCommGroup ↥(C1d I μ b rho δ))

instance instModule : Module ℝ (C1dT I μ b rho δ) :=
  inferInstanceAs (Module ℝ ↥(C1d I μ b rho δ))

/-- the underlying honest function of an element of the carrier -/
def fn (v : C1dT I μ b rho δ) : M → ℝ := ((show ↥(C1d I μ b rho δ) from v) : M → ℝ)

theorem hasContGrad (v : C1dT I μ b rho δ) : HasContGrad I (fn I μ b rho δ v) :=
  (show ↥(C1d I μ b rho δ) from v).2.1

theorem memW12 (v : C1dT I μ b rho δ) : MemW12Pointwise I μ b rho δ (fn I μ b rho δ v) :=
  (show ↥(C1d I μ b rho δ) from v).2.2

theorem mdiff (v : C1dT I μ b rho δ) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fn I μ b rho δ v) x := (hasContGrad I μ b rho δ v).1 x

@[simp] theorem fn_zero : fn I μ b rho δ 0 = 0 := rfl

@[simp] theorem fn_add (u v : C1dT I μ b rho δ) :
    fn I μ b rho δ (u + v) = fn I μ b rho δ u + fn I μ b rho δ v := rfl

@[simp] theorem fn_neg (v : C1dT I μ b rho δ) :
    fn I μ b rho δ (-v) = -fn I μ b rho δ v := rfl

@[simp] theorem fn_sub (u v : C1dT I μ b rho δ) :
    fn I μ b rho δ (u - v) = fn I μ b rho δ u - fn I μ b rho δ v := rfl

@[simp] theorem fn_smul (c : ℝ) (v : C1dT I μ b rho δ) :
    fn I μ b rho δ (c • v) = c • fn I μ b rho δ v := rfl

end C1dT

/-! ### The seminorm -/

theorem aTerm_add_le {f g : M → ℝ} (hf : MemW12Pointwise I μ b rho δ f)
    (hg : MemW12Pointwise I μ b rho δ g) :
    aTerm I μ b rho δ (f + g) ≤ aTerm I μ b rho δ f + aTerm I μ b rho δ g := by
  have h1 : eLpNorm (f + g) 2 (mu0 I μ b rho δ)
      ≤ eLpNorm f 2 (mu0 I μ b rho δ) + eLpNorm g 2 (mu0 I μ b rho δ) :=
    eLpNorm_add_le (by norm_num)
  have hne : eLpNorm f 2 (mu0 I μ b rho δ) + eLpNorm g 2 (mu0 I μ b rho δ) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hf.1.eLpNorm_ne_top, hg.1.eLpNorm_ne_top⟩
  calc aTerm I μ b rho δ (f + g) ≤ _ := ENNReal.toReal_mono hne h1
    _ = aTerm I μ b rho δ f + aTerm I μ b rho δ g := ENNReal.toReal_add hf.1.eLpNorm_ne_top hg.1.eLpNorm_ne_top

theorem bTerm_add_le {f g : M → ℝ} (hf : MemW12Pointwise I μ b rho δ f)
    (hg : MemW12Pointwise I μ b rho δ g)
    (hfd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hgd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hsm : AEStronglyMeasurable (dfNorm I (f + g)) (mu1 I μ b rho δ)) :
    bTerm I μ b rho δ (f + g) ≤ bTerm I μ b rho δ f + bTerm I μ b rho δ g := by
  have h0 : eLpNorm (dfNorm I (f + g)) 2 (mu1 I μ b rho δ)
      ≤ eLpNorm (dfNorm I f + dfNorm I g) 2 (mu1 I μ b rho δ) := by
    refine eLpNorm_mono_real hsm (fun x ↦ ?_)
    rw [Real.norm_of_nonneg (dfNorm_nonneg I _ x)]
    exact dfNorm_add_le I (hfd x) (hgd x)
  have h1 : eLpNorm (dfNorm I f + dfNorm I g) 2 (mu1 I μ b rho δ)
      ≤ eLpNorm (dfNorm I f) 2 (mu1 I μ b rho δ) + eLpNorm (dfNorm I g) 2 (mu1 I μ b rho δ) :=
    eLpNorm_add_le (by norm_num)
  have hne : eLpNorm (dfNorm I f) 2 (mu1 I μ b rho δ)
      + eLpNorm (dfNorm I g) 2 (mu1 I μ b rho δ) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hf.2.eLpNorm_ne_top, hg.2.eLpNorm_ne_top⟩
  calc bTerm I μ b rho δ (f + g) ≤ _ := ENNReal.toReal_mono hne (h0.trans h1)
    _ = bTerm I μ b rho δ f + bTerm I μ b rho δ g := ENNReal.toReal_add hf.2.eLpNorm_ne_top hg.2.eLpNorm_ne_top

theorem aTerm_neg (f : M → ℝ) : aTerm I μ b rho δ (-f) = aTerm I μ b rho δ f := by
  unfold aTerm; rw [eLpNorm_neg]

theorem bTerm_neg (f : M → ℝ) : bTerm I μ b rho δ (-f) = bTerm I μ b rho δ f := by
  unfold bTerm; rw [dfNorm_neg]

theorem aTerm_smul (c : ℝ) (f : M → ℝ) :
    aTerm I μ b rho δ (c • f) = |c| * aTerm I μ b rho δ f := by
  unfold aTerm
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [SecondCountableTopology M]
  [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
theorem dfNorm_const_smul {f : M → ℝ} (c : ℝ) (hfd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    dfNorm I (c • f) = |c| • dfNorm I f := by
  funext x
  have hcf : (c • f) = fun y ↦ c * f y := rfl
  rw [hcf, dfNorm_smul I c (hfd x)]
  rfl

theorem bTerm_smul {f : M → ℝ} (c : ℝ) (hfd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    bTerm I μ b rho δ (c • f) = |c| * bTerm I μ b rho δ f := by
  unfold bTerm
  rw [dfNorm_const_smul I c hfd, eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), abs_abs]

/-- **`N` is a seminorm on the carrier.**  This is the step at which the previous, pointwise,
definition died: there the carrier was not even closed under addition. -/
def w12Seminorm : AddGroupSeminorm (C1dT I μ b rho δ) where
  toFun v := w12Norm I μ b rho δ (C1dT.fn I μ b rho δ v)
  map_zero' := by
    show w12Norm I μ b rho δ (C1dT.fn I μ b rho δ 0) = 0
    rw [C1dT.fn_zero]
    unfold w12Norm aTerm bTerm
    rw [show (0 : M → ℝ) = fun _ : M ↦ (0:ℝ) from rfl, dfNorm_const]
    simp
  add_le' := by
    intro u v
    show w12Norm I μ b rho δ (C1dT.fn I μ b rho δ (u + v)) ≤ _
    rw [C1dT.fn_add]
    unfold w12Norm
    refine le_trans (l2pair_mono (aTerm_nonneg I μ b rho δ _) (bTerm_nonneg I μ b rho δ _)
      (aTerm_add_le I μ b rho δ (C1dT.memW12 I μ b rho δ u) (C1dT.memW12 I μ b rho δ v))
      (bTerm_add_le I μ b rho δ (C1dT.memW12 I μ b rho δ u) (C1dT.memW12 I μ b rho δ v)
        (C1dT.mdiff I μ b rho δ u) (C1dT.mdiff I μ b rho δ v)
        (((C1dT.hasContGrad I μ b rho δ u).add I (C1dT.hasContGrad I μ b rho δ v)).measurable_dfNorm I).aestronglyMeasurable)) ?_
    exact l2pair_triangle _ _ _ _
  neg' := by
    intro v
    show w12Norm I μ b rho δ (C1dT.fn I μ b rho δ (-v)) = _
    rw [C1dT.fn_neg]
    unfold w12Norm
    rw [aTerm_neg, bTerm_neg]

/-- **absolute homogeneity** of `N`. -/
theorem w12Seminorm_smul (c : ℝ) (v : C1dT I μ b rho δ) :
    w12Seminorm I μ b rho δ (c • v) = |c| * w12Seminorm I μ b rho δ v := by
  show w12Norm I μ b rho δ (C1dT.fn I μ b rho δ (c • v)) = _
  rw [C1dT.fn_smul]
  unfold w12Norm
  rw [aTerm_smul, bTerm_smul I μ b rho δ c (C1dT.mdiff I μ b rho δ v)]
  exact l2pair_smul _ _ _

/-! ### The normed structure on the carrier -/

instance instSeminormedC1dT : SeminormedAddCommGroup (C1dT I μ b rho δ) :=
  (w12Seminorm I μ b rho δ).toSeminormedAddCommGroup

theorem norm_C1dT (v : C1dT I μ b rho δ) :
    ‖v‖ = w12Norm I μ b rho δ (C1dT.fn I μ b rho δ v) := rfl

instance instNormedSpaceC1dT : NormedSpace ℝ (C1dT I μ b rho δ) where
  norm_smul_le c v := le_of_eq (w12Seminorm_smul I μ b rho δ c v)

/-! ### The parallelogram law on the carrier -/

theorem norm_C1dT_sq (v : C1dT I μ b rho δ) :
    ‖v‖ * ‖v‖ = aTerm I μ b rho δ (C1dT.fn I μ b rho δ v) ^ 2
      + bTerm I μ b rho δ (C1dT.fn I μ b rho δ v) ^ 2 := by
  rw [norm_C1dT]
  unfold w12Norm
  rw [← sq, Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  ring

theorem aTerm_parallelogram (u v : C1dT I μ b rho δ) :
    aTerm I μ b rho δ (C1dT.fn I μ b rho δ (u + v)) ^ 2
        + aTerm I μ b rho δ (C1dT.fn I μ b rho δ (u - v)) ^ 2
      = 2 * (aTerm I μ b rho δ (C1dT.fn I μ b rho δ u) ^ 2
        + aTerm I μ b rho δ (C1dT.fn I μ b rho δ v) ^ 2) :=
  parallelogram_of_pointwise
    (C1dT.memW12 I μ b rho δ (u + v)).1 (C1dT.memW12 I μ b rho δ (u - v)).1
    (C1dT.memW12 I μ b rho δ u).1 (C1dT.memW12 I μ b rho δ v).1
    (fun x ↦ by
      show (C1dT.fn I μ b rho δ u x + C1dT.fn I μ b rho δ v x) ^ 2
        + (C1dT.fn I μ b rho δ u x - C1dT.fn I μ b rho δ v x) ^ 2 = _
      ring)

theorem bTerm_parallelogram (u v : C1dT I μ b rho δ) :
    bTerm I μ b rho δ (C1dT.fn I μ b rho δ (u + v)) ^ 2
        + bTerm I μ b rho δ (C1dT.fn I μ b rho δ (u - v)) ^ 2
      = 2 * (bTerm I μ b rho δ (C1dT.fn I μ b rho δ u) ^ 2
        + bTerm I μ b rho δ (C1dT.fn I μ b rho δ v) ^ 2) := by
  refine parallelogram_of_pointwise
    (C1dT.memW12 I μ b rho δ (u + v)).2 (C1dT.memW12 I μ b rho δ (u - v)).2
    (C1dT.memW12 I μ b rho δ u).2 (C1dT.memW12 I μ b rho δ v).2 (fun x ↦ ?_)
  have h := dfNorm_parallelogram I (C1dT.mdiff I μ b rho δ u x) (C1dT.mdiff I μ b rho δ v x)
  simp only [sq]
  exact h

/-- **The parallelogram law for `N`** — the fact that makes the completion a Hilbert space. -/
theorem w12_parallelogram (u v : C1dT I μ b rho δ) :
    ‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ = 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖) := by
  rw [norm_C1dT_sq, norm_C1dT_sq, norm_C1dT_sq, norm_C1dT_sq]
  have hA := aTerm_parallelogram I μ b rho δ u v
  have hB := bTerm_parallelogram I μ b rho δ u v
  linarith

/-! ## 6. The completion: a Hilbert space -/

/-- **`W^{1,2}_δ`**, defined à la Meyers–Serrin as the completion of the `C¹` functions of finite
norm. -/
abbrev W12 : Type _ := UniformSpace.Completion (C1dT I μ b rho δ)

theorem completion_parallelogram (x y : W12 I μ b rho δ) :
    ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a c =>
      rw [← UniformSpace.Completion.coe_add, ← UniformSpace.Completion.coe_sub,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact w12_parallelogram I μ b rho δ a c

/-- **`W^{1,2}_δ` is a Hilbert space.** -/
instance instInnerProductSpaceW12 : InnerProductSpace ℝ (W12 I μ b rho δ) :=
  InnerProductSpace.ofNorm ℝ (completion_parallelogram I μ b rho δ)

/-- `W^{1,2}_δ` is a normed group ... -/
@[instance_reducible] def w12NormedAddCommGroup : NormedAddCommGroup (W12 I μ b rho δ) := inferInstance
/-- ... a normed `ℝ`-vector space ... -/
@[instance_reducible] def w12NormedSpace : NormedSpace ℝ (W12 I μ b rho δ) := inferInstance
/-- ... and complete: a Banach space, and by `instInnerProductSpaceW12` a Hilbert space. -/
theorem w12_completeSpace : CompleteSpace (W12 I μ b rho δ) := inferInstance

theorem w12_norm_coe (v : C1dT I μ b rho δ) :
    ‖(v : W12 I μ b rho δ)‖ = w12Norm I μ b rho δ (C1dT.fn I μ b rho δ v) :=
  UniformSpace.Completion.norm_coe v

/-! ## 7. The continuous inclusion `W^{1,2}_δ → L²_δ` -/

theorem memLp_mu0 (v : C1dT I μ b rho δ) :
    MemLp (C1dT.fn I μ b rho δ v) 2 (mu0 I μ b rho δ) := (C1dT.memW12 I μ b rho δ v).1

/-- `f ↦ f`, as a linear map into `L²_δ`. -/
def inclusionLin : C1dT I μ b rho δ →ₗ[ℝ] Lp ℝ 2 (mu0 I μ b rho δ) where
  toFun v := MemLp.toLp (C1dT.fn I μ b rho δ v) (memLp_mu0 I μ b rho δ v)
  map_add' u v := MemLp.toLp_add (memLp_mu0 I μ b rho δ u) (memLp_mu0 I μ b rho δ v)
  map_smul' c v := MemLp.toLp_const_smul c (memLp_mu0 I μ b rho δ v)

/-- **`N(f) ≥ ‖f‖_{L²_δ}`** — the inclusion is a contraction. -/
theorem norm_inclusionLin_le (v : C1dT I μ b rho δ) :
    ‖inclusionLin I μ b rho δ v‖ ≤ ‖v‖ := by
  show ‖MemLp.toLp (C1dT.fn I μ b rho δ v) (memLp_mu0 I μ b rho δ v)‖ ≤ _
  rw [Lp.norm_toLp, norm_C1dT]
  exact l2pair_le_left (aTerm_nonneg I μ b rho δ _)

/-- the inclusion of the carrier, as a bounded operator of norm `≤ 1` -/
def inclusionCLM : C1dT I μ b rho δ →L[ℝ] Lp ℝ 2 (mu0 I μ b rho δ) :=
  (inclusionLin I μ b rho δ).mkContinuous 1
    (fun v ↦ by rw [one_mul]; exact norm_inclusionLin_le I μ b rho δ v)

/-- **The continuous inclusion `W^{1,2}_δ ↪ L²_δ`**, obtained by extending the inclusion of the
dense carrier to the completion.  This is what ties the abstract completion back to an honest
function space. -/
def inclusionW12 : W12 I μ b rho δ →L[ℝ] Lp ℝ 2 (mu0 I μ b rho δ) :=
  (inclusionCLM I μ b rho δ).fromCompletion

/-- On the dense part it really is `f ↦ f`. -/
theorem inclusionW12_coe (v : C1dT I μ b rho δ) :
    inclusionW12 I μ b rho δ (v : W12 I μ b rho δ)
      = MemLp.toLp (C1dT.fn I μ b rho δ v) (memLp_mu0 I μ b rho δ v) :=
  ContinuousLinearMap.fromCompletion_apply_coe (inclusionCLM I μ b rho δ) v

/-- and it is the ONLY continuous extension. -/
theorem inclusionW12_unique (g : W12 I μ b rho δ →L[ℝ] Lp ℝ 2 (mu0 I μ b rho δ))
    (hg : ∀ v : C1dT I μ b rho δ, inclusionCLM I μ b rho δ v = g (v : W12 I μ b rho δ)) :
    inclusionW12 I μ b rho δ = g :=
  ContinuousLinearMap.fromCompletion_unique (inclusionCLM I μ b rho δ) g hg

theorem norm_inclusionW12_le (x : W12 I μ b rho δ) :
    ‖inclusionW12 I μ b rho δ x‖ ≤ ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a =>
      rw [inclusionW12_coe, UniformSpace.Completion.norm_coe]
      exact norm_inclusionLin_le I μ b rho δ a

end Space

/-! ## 8. Non-vacuity on the two-chart witness `Set.Icc (0:ℝ) 1`

The manifold has two provably distinct charts (`SteklovLean.charts_ne`), so this is not the
"charted on itself" degenerate witness.  Section 8.2 uses the weight `rhoPos`, which is bounded by `1` but VANISHES at the left
endpoint, so `ρ^{2δ}` is unbounded for `δ < 0`;
(`lintegral_rhoPos_neg_two : ∫ ρ^{-2} = ⊤`), so `δ` is not inert either.

Section 8.4 exhibits an element whose GRADIENT TERM is nonzero, so the `2δ+2` slot is not
decoration; `RefuterCheck.incl_strict_lt` turns that into a strict inequality of norms. -/

namespace Icc

open REF SteklovLean.Pointwise.Icc

attribute [local instance] REF.RBstd

/-! ### 8.1 The space is instantiated and is not the zero space (`ρ ≡ 1`) -/

/-- constants are `C¹` with continuous (namely zero) gradient field -/
theorem hasContGrad_const (c : ℝ) : HasContGrad (𝓡∂ 1) (fun _ : MI ↦ c) :=
  HasContGrad.const (𝓡∂ 1) c

theorem one_mem_C1d (δ : ℝ) :
    (fun _ : MI ↦ (1:ℝ)) ∈ C1d (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ ↦ (1:ℝ)) δ :=
  ⟨hasContGrad_const 1, memW12Pointwise_one δ⟩

/-- the constant function `1`, as an element of the carrier -/
def oneC1dT (δ : ℝ) : C1dT (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ : MI ↦ (1:ℝ)) δ :=
  show C1dT (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ : MI ↦ (1:ℝ)) δ from
    (⟨fun _ : MI ↦ (1:ℝ), one_mem_C1d δ⟩ :
      ↥(C1d (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ : MI ↦ (1:ℝ)) δ))

theorem fn_oneC1dT (δ : ℝ) :
    C1dT.fn (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ : MI ↦ (1:ℝ)) δ (oneC1dT δ)
      = fun _ : MI ↦ (1:ℝ) := rfl

theorem aTerm_one_pos (δ : ℝ) :
    0 < aTerm (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ : MI ↦ (1:ℝ)) δ
      (fun _ : MI ↦ (1:ℝ)) := by
  have hmu : mu0 (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ : MI ↦ (1:ℝ)) δ = νIcc :=
    withDensity_wt_one _
  unfold aTerm
  rw [hmu]
  refine ENNReal.toReal_pos ?_ ((memLp_const (μ := νIcc) (p := 2) (1:ℝ)).eLpNorm_ne_top)
  intro h
  rw [eLpNorm_eq_zero_iff (by norm_num)] at h
  exact one_not_aeEq_zero h

/-- **The carrier is not the zero space**: the constant `1` has strictly positive `N`-norm. -/
theorem norm_oneC1dT_pos (δ : ℝ) : 0 < ‖oneC1dT δ‖ := by
  rw [norm_C1dT, fn_oneC1dT]
  unfold w12Norm
  exact lt_of_lt_of_le (aTerm_one_pos δ)
    (l2pair_le_left (aTerm_nonneg (M := MI) (𝓡∂ 1) (volume : Measure E1) b1
      (fun _ : MI ↦ (1:ℝ)) δ _))

/-- **`W^{1,2}_δ` is not the zero space.** -/
theorem w12_ne_zero (δ : ℝ) :
    ((oneC1dT δ : W12 (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ : MI ↦ (1:ℝ)) δ)) ≠ 0 := by
  intro h
  have hn : ‖(oneC1dT δ : W12 (M := MI) (𝓡∂ 1) (volume : Measure E1) b1
      (fun _ : MI ↦ (1:ℝ)) δ)‖ = ‖oneC1dT δ‖ := UniformSpace.Completion.norm_coe _
  rw [h, norm_zero] at hn
  exact absurd hn.symm (ne_of_gt (norm_oneC1dT_pos δ))

/-! ### 8.2 `δ` is not inert: a weight vanishing at an endpoint moves the carrier -/

theorem one_mem_C1d_rhoPos_zero :
    (fun _ : MI ↦ (1:ℝ)) ∈ C1d (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rhoPos 0 :=
  ⟨hasContGrad_const 1, memW12Pointwise_rhoPos_zero⟩

theorem one_not_mem_C1d_rhoPos_neg_one :
    (fun _ : MI ↦ (1:ℝ)) ∉ C1d (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rhoPos (-1) :=
  fun h ↦ not_memW12Pointwise_rhoPos_neg_one h.2

/-- **`δ` genuinely moves the space.**  Same two-chart manifold, same strictly positive but
weight `ρ = rhoPos`, bounded by `1` but vanishing at the left endpoint so that
`∫ ρ^{-2} dV = ⊤`; same function: in the carrier at
`δ = 0`, out of it at `δ = -1`. -/
theorem delta_matters_C1d :
    (fun _ : MI ↦ (1:ℝ)) ∈ C1d (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rhoPos 0 ∧
      (fun _ : MI ↦ (1:ℝ)) ∉ C1d (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 rhoPos (-1) :=
  ⟨one_mem_C1d_rhoPos_zero, one_not_mem_C1d_rhoPos_neg_one⟩

/-! ### 8.3 The carrier is a PROPER subset: an explicit function outside it -/

/-- `1/ρ`, i.e. `1/x` near the left endpoint, is in no `C¹_δ` with `ρ ≡ 1`. -/
theorem gBlow_not_mem_C1d (δ : ℝ) :
    gBlow ∉ C1d (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ ↦ (1:ℝ)) δ :=
  fun h ↦ not_memW12Pointwise_gBlow δ h.2

/-- and the Heaviside step, which the previous (pointwise) definition WRONGLY admitted, is now
excluded -- it is not even continuous, hence not `MDifferentiable`. -/
theorem step_not_mem_C1d (δ : ℝ) :
    step ∉ C1d (M := MI) (𝓡∂ 1) (volume : Measure E1) b1 (fun _ ↦ (1:ℝ)) δ := by
  rintro ⟨⟨hd, -⟩, -⟩
  exact not_continuousAt_step (p := ⟨1/2, by constructor <;> norm_num⟩) rfl
    (hd ⟨1/2, by constructor <;> norm_num⟩).continuousAt

/-! ### 8.4 The GRADIENT SLOT is not degenerate

Everything above would be formally indistinguishable from `W^{0,2}_δ` if every named inhabitant
had `|df|_g ≡ 0`.  It is not: the coordinate function `p ↦ p` on `Icc 0 1` lies in the carrier
and has `|df|_g ≡ 1`.  The differential is computed BY HAND in both charts, through
`writtenInExtChartAt`, at every point INCLUDING the two boundary points; the right chart reverses
orientation, so the gradient field is `+e₀` in the left chart and `-e₀` at `⊤`, and its continuity
as a section of the tangent bundle is proved through the chart frames. -/

set_option backward.isDefEq.respectTransparency false

/-- the coordinate function on `Icc 0 1` -/
def coord : REF.MI → ℝ := fun p ↦ (p : ℝ)

/-- the first coordinate functional on the model space -/
def P0 : REF.E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

theorem P0_apply (v : REF.E1) : P0 v = v 0 := rfl

theorem coord_symm_left {x : REF.MI} (hx : (x:ℝ) < 1) {v : REF.E1}
    (hv : v ∈ (extChartAt (𝓡∂ 1) x).target) :
    coord ((extChartAt (𝓡∂ 1) x).symm v) = v 0 := by
  have h := (extChartAt (𝓡∂ 1) x).right_inv hv
  rw [RefIcc.extL x hx] at h
  have h0 := congrArg (fun w : REF.E1 ↦ w 0) h
  simpa [coord] using h0

theorem coord_symm_right {x : REF.MI} (hx : (1:ℝ) ≤ (x:ℝ)) {v : REF.E1}
    (hv : v ∈ (extChartAt (𝓡∂ 1) x).target) :
    coord ((extChartAt (𝓡∂ 1) x).symm v) = 1 - v 0 := by
  have h := (extChartAt (𝓡∂ 1) x).right_inv hv
  rw [RefIcc.extR x hx] at h
  have h0 : (1:ℝ) - coord ((extChartAt (𝓡∂ 1) x).symm v) = v 0 := by
    have hh := congrArg (fun w : REF.E1 ↦ w 0) h
    simpa [coord] using hh
  linarith

theorem written_left {x : REF.MI} (hx : (x:ℝ) < 1) {v : REF.E1}
    (hv : v ∈ (extChartAt (𝓡∂ 1) x).target) :
    writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) x coord v = P0 v := by
  show (extChartAt 𝓘(ℝ,ℝ) (coord x)) (coord ((extChartAt (𝓡∂ 1) x).symm v)) = v 0
  rw [coord_symm_left hx hv]
  simp

theorem written_right {x : REF.MI} (hx : (1:ℝ) ≤ (x:ℝ)) {v : REF.E1}
    (hv : v ∈ (extChartAt (𝓡∂ 1) x).target) :
    writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) x coord v = 1 - P0 v := by
  show (extChartAt 𝓘(ℝ,ℝ) (coord x)) (coord ((extChartAt (𝓡∂ 1) x).symm v)) = 1 - v 0
  rw [coord_symm_right hx hv]
  simp

/-- **the differential in the LEFT chart** -/
theorem hasMFDerivAt_coord_left {x : REF.MI} (hx : (x:ℝ) < 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) coord x P0 := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hbase : HasFDerivWithinAt (fun v : REF.E1 ↦ P0 v) P0 (Set.range (𝓡∂ 1))
      ((extChartAt (𝓡∂ 1) x) x) := P0.hasFDerivWithinAt
  refine HasFDerivWithinAt.congr_of_eventuallyEq hbase ?_
    (written_left hx (mem_extChartAt_target x))
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with v hv using written_left hx hv

/-- **the differential in the RIGHT chart** -- note the SIGN: that chart reverses orientation. -/
theorem hasMFDerivAt_coord_right {x : REF.MI} (hx : (1:ℝ) ≤ (x:ℝ)) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) coord x (-P0) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hbase : HasFDerivWithinAt (fun v : REF.E1 ↦ 1 - P0 v) (-P0) (Set.range (𝓡∂ 1))
      ((extChartAt (𝓡∂ 1) x) x) := by
    simpa using (P0.hasFDerivWithinAt (s := Set.range (𝓡∂ 1))
      (x := (extChartAt (𝓡∂ 1) x) x)).const_sub (1:ℝ)
  refine HasFDerivWithinAt.congr_of_eventuallyEq hbase ?_
    (written_right hx (mem_extChartAt_target x))
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with v hv using written_right hx hv

theorem mdifferentiable_coord : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ) coord := by
  intro x
  rcases lt_or_ge ((x : ℝ)) 1 with h | h
  · exact (hasMFDerivAt_coord_left h).mdifferentiableAt
  · exact (hasMFDerivAt_coord_right h).mdifferentiableAt

theorem mvfderiv_eq_mfderiv (p : REF.MI) (w : TangentSpace (𝓡∂ 1) p) :
    mvfderiv (𝓡∂ 1) coord p w = (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) coord p) w := rfl

/-- the constant unit vector of the model space -/
def e0 : REF.E1 := EuclideanSpace.single (0 : Fin 1) (1:ℝ)

theorem inner_e0 (w : REF.E1) : (inner ℝ e0 w : ℝ) = w 0 := by
  rw [e0, EuclideanSpace.inner_single_left]
  simp

/-- the fibre inner product of `gStd` IS the model inner product -/
theorem inner_fibre {p : REF.MI} (v w : TangentSpace (𝓡∂ 1) p) :
    (⟪v, w⟫ : ℝ) = (inner ℝ (v : REF.E1) (w : REF.E1) : ℝ) := rfl

/-- **the gradient field of the coordinate function**: `+e₀` in the left chart, `-e₀` at `⊤`. -/
def Xc : ∀ p : REF.MI, TangentSpace (𝓡∂ 1) p :=
  fun p ↦ (if (p : ℝ) < 1 then e0 else -e0 : REF.E1)

theorem mvfderiv_coord (p : REF.MI) (w : TangentSpace (𝓡∂ 1) p) :
    mvfderiv (𝓡∂ 1) coord p w = ⟪Xc p, w⟫ := by
  rw [mvfderiv_eq_mfderiv, inner_fibre]
  by_cases h : (p : ℝ) < 1
  · rw [(hasMFDerivAt_coord_left h).mfderiv]
    unfold Xc
    rw [ite_eq_left h]
    show P0 w = (inner ℝ e0 (w : REF.E1) : ℝ)
    rw [inner_e0]
    exact P0_apply w
  · rw [(hasMFDerivAt_coord_right (not_lt.mp h)).mfderiv]
    unfold Xc
    rw [ite_eq_right h]
    show (-P0) w = (inner ℝ (-e0 : REF.E1) (w : REF.E1) : ℝ)
    rw [inner_neg_left, inner_e0]
    rfl

/-- **`|d coord|_g = 1` everywhere** -- the gradient term is provably NONZERO. -/
theorem dfNorm_coord (p : REF.MI) : dfNorm (𝓡∂ 1) coord p = 1 := by
  rw [dfNorm_eq_of_representative (𝓡∂ 1) (X := Xc) (mvfderiv_coord p)]
  rw [norm_eq_sqrt_real_inner, inner_fibre]
  unfold Xc
  split
  · rw [inner_e0]; simp [e0]
  · rw [inner_neg_left, inner_neg_right, inner_e0]; simp [e0]

/-! #### the gradient field is a continuous section -/

theorem chartFrame_bot {q : REF.MI} (hq : (q:ℝ) < 1) :
    SteklovLean.chartFrame (𝓡∂ 1) (⊥ : REF.MI) q = ContinuousLinearMap.id ℝ REF.E1 := by
  have hb : q ∈ (chartAt (EuclideanHalfSpace 1) (⊥ : REF.MI)).source := by
    rw [SteklovLean.chart_bot]; exact hq
  have hy : extChartAt (𝓡∂ 1) (⊥ : REF.MI) q
      ∈ ((extChartAt (𝓡∂ 1) (⊥ : REF.MI)).symm.trans (extChartAt (𝓡∂ 1) q)).source :=
    SteklovLean.mem_ext_coord_change_source (I := 𝓡∂ 1) (x := q) (x' := (⊥ : REF.MI)) q hb
      (mem_chart_source _ q)
  have hbsrc : q ∈ (extChartAt (𝓡∂ 1) (⊥ : REF.MI)).source := by rwa [extChartAt_source]
  have hbridge := SteklovLean.fderivWithin_ext_coord_change_eq_tangentCoordChange
    (I := 𝓡∂ 1) q (⊥ : REF.MI) hy
  rw [(extChartAt (𝓡∂ 1) (⊥ : REF.MI)).left_inv hbsrc] at hbridge
  have hcf : SteklovLean.chartFrame (𝓡∂ 1) (⊥ : REF.MI) q
      = tangentCoordChange (𝓡∂ 1) (⊥ : REF.MI) q q := rfl
  rw [hcf, ← hbridge]
  exact RefIcc.fderiv_id_case q (⊥ : REF.MI) (by
    rw [Icc_chartedSpaceChartAt_of_le_top hq,
      Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : REF.MI):ℝ) < 1 by norm_num)]) hy

theorem chartFrame_top_of_lt {q : REF.MI} (hq0 : 0 < (q:ℝ)) (hq1 : (q:ℝ) < 1) :
    SteklovLean.chartFrame (𝓡∂ 1) (⊤ : REF.MI) q = -ContinuousLinearMap.id ℝ REF.E1 := by
  have hb : q ∈ (chartAt (EuclideanHalfSpace 1) (⊤ : REF.MI)).source := by
    rw [SteklovLean.chart_top]; exact hq0
  have hy : extChartAt (𝓡∂ 1) (⊤ : REF.MI) q
      ∈ ((extChartAt (𝓡∂ 1) (⊤ : REF.MI)).symm.trans (extChartAt (𝓡∂ 1) q)).source :=
    SteklovLean.mem_ext_coord_change_source (I := 𝓡∂ 1) (x := q) (x' := (⊤ : REF.MI)) q hb
      (mem_chart_source _ q)
  have hbsrc : q ∈ (extChartAt (𝓡∂ 1) (⊤ : REF.MI)).source := by rwa [extChartAt_source]
  have hbridge := SteklovLean.fderivWithin_ext_coord_change_eq_tangentCoordChange
    (I := 𝓡∂ 1) q (⊤ : REF.MI) hy
  rw [(extChartAt (𝓡∂ 1) (⊤ : REF.MI)).left_inv hbsrc] at hbridge
  have hcf : SteklovLean.chartFrame (𝓡∂ 1) (⊤ : REF.MI) q
      = tangentCoordChange (𝓡∂ 1) (⊤ : REF.MI) q q := rfl
  rw [hcf, ← hbridge]
  exact RefIcc.fderiv_refl_case q (⊤ : REF.MI)
    (RefIcc.ext_reflect' q (⊤ : REF.MI) hq1 (show (1:ℝ) ≤ ((⊤ : REF.MI):ℝ) by norm_num)) hy

theorem eq_top_of_one_le {q : REF.MI} (h : (1:ℝ) ≤ (q:ℝ)) : q = (⊤ : REF.MI) :=
  Subtype.ext (by rw [le_antisymm q.2.2 h]; rfl)

theorem Xc_eq_bot {q : REF.MI} (hq : (q:ℝ) < 1) :
    Xc q = SteklovLean.chartFrameFib (𝓡∂ 1) (⊥ : REF.MI) q e0 := by
  show Xc q = SteklovLean.chartFrame (𝓡∂ 1) (⊥ : REF.MI) q e0
  rw [chartFrame_bot hq]
  show _ = e0
  unfold Xc
  rw [ite_eq_left hq]

theorem Xc_eq_top {q : REF.MI} (hq : 0 < (q:ℝ)) :
    Xc q = SteklovLean.chartFrameFib (𝓡∂ 1) (⊤ : REF.MI) q (-e0) := by
  show Xc q = SteklovLean.chartFrame (𝓡∂ 1) (⊤ : REF.MI) q (-e0)
  by_cases h : (q:ℝ) < 1
  · rw [chartFrame_top_of_lt hq h]
    unfold Xc
    rw [ite_eq_left h]
    show e0 = -(-e0)
    rw [neg_neg]
  · have hqt : q = (⊤ : REF.MI) := eq_top_of_one_le (not_lt.mp h)
    subst hqt
    rw [SteklovLean.chartFrame_center]
    unfold Xc
    rw [ite_eq_right h]
    rfl

theorem continuousAt_chartFrame_section {x p : REF.MI}
    (hp : p ∈ (chartAt (EuclideanHalfSpace 1) x).source) (v : REF.E1) :
    ContinuousAt (fun q : REF.MI ↦
      (TotalSpace.mk' REF.E1 q (SteklovLean.chartFrameFib (𝓡∂ 1) x q v) :
        TotalSpace REF.E1 (fun q : REF.MI ↦ TangentSpace (𝓡∂ 1) q))) p := by
  have hbase : (trivializationAt REF.E1 (TangentSpace (𝓡∂ 1)) x).baseSet
      = (chartAt (EuclideanHalfSpace 1) x).source := TangentBundle.trivializationAt_baseSet x
  have hpb : p ∈ (trivializationAt REF.E1 (TangentSpace (𝓡∂ 1)) x).baseSet := by
    rw [hbase]; exact hp
  have hcont := Trivialization.continuousAt_symm_prodMk_left
    (e := trivializationAt REF.E1 (TangentSpace (𝓡∂ 1)) x) (v := v) hpb
  refine hcont.congr ?_
  filter_upwards [(trivializationAt REF.E1 (TangentSpace (𝓡∂ 1)) x).open_baseSet.mem_nhds hpb]
    with q hq
  have h1 := SteklovLean.mk_chartFrame_eq_symm (I := 𝓡∂ 1) (x := x) (p := q)
    (show q ∈ (chartAt (EuclideanHalfSpace 1) x).source by rw [← hbase]; exact hq) v
  have h2 := Trivialization.mk_symm (trivializationAt REF.E1 (TangentSpace (𝓡∂ 1)) x) hq v
  exact (h1.trans h2).symm

/-- **the gradient field is continuous** -- the sign flip at `⊤` is exactly what makes it so. -/
theorem continuous_Xc : Continuous (fun p : REF.MI ↦
    (TotalSpace.mk' REF.E1 p (Xc p) :
      TotalSpace REF.E1 (fun q : REF.MI ↦ TangentSpace (𝓡∂ 1) q))) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : (p:ℝ) < 1
  · have hp : p ∈ (chartAt (EuclideanHalfSpace 1) (⊥ : REF.MI)).source := by
      rw [SteklovLean.chart_bot]; exact h
    refine ContinuousAt.congr (continuousAt_chartFrame_section hp e0) ?_
    filter_upwards [((chartAt (EuclideanHalfSpace 1) (⊥ : REF.MI)).open_source).mem_nhds hp]
      with q hq
    have hq1 : (q:ℝ) < 1 := by rw [SteklovLean.chart_bot] at hq; exact hq
    rw [Xc_eq_bot hq1]
  · have hpt : p = (⊤ : REF.MI) := eq_top_of_one_le (not_lt.mp h)
    have hp : p ∈ (chartAt (EuclideanHalfSpace 1) (⊤ : REF.MI)).source := by
      rw [SteklovLean.chart_top, hpt]
      show (0:ℝ) < ((⊤ : REF.MI) : ℝ)
      norm_num
    refine ContinuousAt.congr (continuousAt_chartFrame_section hp (-e0)) ?_
    filter_upwards [((chartAt (EuclideanHalfSpace 1) (⊤ : REF.MI)).open_source).mem_nhds hp]
      with q hq
    have hq0 : 0 < (q:ℝ) := by rw [SteklovLean.chart_top] at hq; exact hq
    rw [Xc_eq_top hq0]

/-! #### the coordinate function is in the carrier, with nonzero gradient term -/

theorem hasContGrad_coord : HasContGrad (𝓡∂ 1) coord :=
  ⟨mdifferentiable_coord, Xc, continuous_Xc, mvfderiv_coord⟩

theorem memW12_coord (δ : ℝ) :
    MemW12Pointwise (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ ↦ (1:ℝ)) δ coord := by
  constructor
  · show MemLp coord 2 (νIcc.withDensity (wt (fun _ : REF.MI ↦ (1:ℝ)) (2 * δ)))
    rw [withDensity_wt_one]
    refine MemLp.of_bound continuous_subtype_val.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    show ‖(x : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg x.2.1]
    exact x.2.2
  · rw [show dfNorm (𝓡∂ 1) coord = fun _ ↦ (1:ℝ) from funext dfNorm_coord]
    show MemLp (fun _ : REF.MI ↦ (1:ℝ)) 2
      (νIcc.withDensity (wt (fun _ : REF.MI ↦ (1:ℝ)) (2 * δ + 2)))
    rw [withDensity_wt_one]
    exact memLp_const _

theorem coord_mem_C1d (δ : ℝ) :
    coord ∈ C1d (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ ↦ (1:ℝ)) δ :=
  ⟨hasContGrad_coord, memW12_coord δ⟩

/-- **The gradient term of this element is strictly positive.** -/
theorem bTerm_coord_pos (δ : ℝ) :
    0 < bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
      coord := by
  have hmu : mu1 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ = νIcc := withDensity_wt_one _
  unfold bTerm
  rw [hmu, show dfNorm (𝓡∂ 1) coord = fun _ ↦ (1:ℝ) from funext dfNorm_coord]
  refine ENNReal.toReal_pos ?_ ((memLp_const (μ := νIcc) (p := 2) (1:ℝ)).eLpNorm_ne_top)
  intro h
  rw [eLpNorm_eq_zero_iff (by norm_num)] at h
  exact one_not_aeEq_zero h

/-- **THE NON-DEGENERACY STATEMENT.**  On the two-chart manifold `Icc 0 1`, the coordinate
function belongs to the carrier of `W^{1,2}_δ`, its pointwise gradient norm is identically `1`
(computed by hand in BOTH charts, boundary points included), and hence the `j = 1` slot of the
norm -- the one carrying the exponent `2δ + 2` -- is strictly positive.  The construction is
therefore NOT formally indistinguishable from `W^{0,2}_δ`. -/
theorem gradient_slot_nondegenerate (δ : ℝ) :
    coord ∈ C1d (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ ↦ (1:ℝ)) δ ∧
      (∀ p : REF.MI, dfNorm (𝓡∂ 1) coord p = 1) ∧
      0 < bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
        (fun _ : REF.MI ↦ (1:ℝ)) δ coord :=
  ⟨coord_mem_C1d δ, dfNorm_coord, bTerm_coord_pos δ⟩

end Icc

end SteklovLean.MS

end


/-! ###################  REFUTER PROBES  ################### -/

namespace RefuterCheck

open SteklovLean.MS SteklovLean.Pointwise REF SteklovLean.Pointwise.Icc
open SteklovLean.MS.Icc

noncomputable section

section Std
attribute [local instance] REF.RBstd

abbrev CT (δ : ℝ) := C1dT (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
  (fun _ : REF.MI ↦ (1:ℝ)) δ
abbrev WT (δ : ℝ) := W12 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
  (fun _ : REF.MI ↦ (1:ℝ)) δ

#synth UniformSpace (CT 0)
#synth CompleteSpace (WT 0)

-- (B) the carrier is dense in the completion
example : DenseRange ((↑) : CT 0 → WT 0) := UniformSpace.Completion.denseRange_coe

-- (C) a nonzero element with a nonzero gradient slot
def coordElt (δ : ℝ) : CT δ :=
  show CT δ from (⟨coord, SteklovLean.MS.Icc.coord_mem_C1d δ⟩ :
    ↥(C1d (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ))

theorem l2pair_lt_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a < Real.sqrt (a * a + b * b) := by
  have h : a * a < a * a + b * b := by nlinarith
  calc a = Real.sqrt (a * a) := (Real.sqrt_mul_self ha).symm
    _ < Real.sqrt (a * a + b * b) := Real.sqrt_lt_sqrt (mul_self_nonneg a) h

theorem norm_coordElt_pos (δ : ℝ) : 0 < ‖coordElt δ‖ := by
  rw [norm_C1dT]
  unfold w12Norm
  exact lt_of_le_of_lt (aTerm_nonneg (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ coord)
    (l2pair_lt_left (aTerm_nonneg _ _ _ _ _ _) (bTerm_coord_pos δ))

theorem coordElt_ne_zero (δ : ℝ) : ((coordElt δ : WT δ)) ≠ 0 := by
  intro h
  have hn : ‖(coordElt δ : WT δ)‖ = ‖coordElt δ‖ := UniformSpace.Completion.norm_coe _
  rw [h, norm_zero] at hn
  exact absurd hn.symm (ne_of_gt (norm_coordElt_pos δ))

/-- the `W^{1,2}` norm STRICTLY exceeds the `L²_δ` norm of the image -/
theorem incl_strict_lt (δ : ℝ) :
    ‖inclusionW12 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
        (fun _ : REF.MI ↦ (1:ℝ)) δ ((coordElt δ : WT δ))‖
      < ‖(coordElt δ : WT δ)‖ := by
  rw [inclusionW12_coe, UniformSpace.Completion.norm_coe, Lp.norm_toLp, norm_C1dT]
  exact l2pair_lt_left (aTerm_nonneg _ _ _ _ _ _) (bTerm_coord_pos δ)

-- (D) the OLD (refuted) set is strictly bigger
theorem step_in_old_not_in_new (δ : ℝ) :
    MemW12Pointwise (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ ↦ (1:ℝ)) δ step ∧
    step ∉ C1d (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ ↦ (1:ℝ)) δ :=
  ⟨memW12Pointwise_step δ, SteklovLean.MS.Icc.step_not_mem_C1d δ⟩

-- (E) `rhoPos` is BOUNDED: the δ-sensitivity comes from it vanishing at an endpoint,
-- not from the weight being large.
theorem rhoPos_le_one (p : REF.MI) : rhoPos p ≤ 1 := by
  unfold rhoPos
  split
  · norm_num
  · exact p.2.2

end Std

end

end RefuterCheck

section ProbeAxioms
/-- info: 'RefuterCheck.incl_strict_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefuterCheck.incl_strict_lt
/-- info: 'RefuterCheck.coordElt_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefuterCheck.coordElt_ne_zero
/-- info: 'RefuterCheck.step_in_old_not_in_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefuterCheck.step_in_old_not_in_new
/-- info: 'RefuterCheck.rhoPos_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefuterCheck.rhoPos_le_one
end ProbeAxioms

/-- info: 'RefuterCheck.norm_coordElt_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefuterCheck.norm_coordElt_pos

/-- info: 'SteklovLean.MS.mu2_eq_mu0_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.mu2_eq_mu0_shift_two
