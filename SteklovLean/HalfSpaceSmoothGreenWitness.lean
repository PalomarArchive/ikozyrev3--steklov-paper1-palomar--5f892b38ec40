module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.HalfSpaceW22SeamClosure

@[expose] public section

/-!
# A genuinely non-degenerate `UpperGreenW22Data`: the half-space Gauss–Green theorem

**What this does and does NOT do, stated first.**  This module does **not** promote ledger rows 2
(`tr`) or 3 (`conormal`), does **not** construct any object on the abstract invariant weak carrier
`InvariantCompactCollarT`, and does **not** build an inhabitant of
`InvariantCollarGreenPullbackReduction.InvariantCollarGreenPullback` (that still requires the missing
concrete instantiation of the abstract carrier on a `ChartedSpace`/`IsManifold`, verified absent).
Both rows stay `reduction`.

What it **does** do is remove the degeneracy from the Green premise of `UpperGreenW22Data`.  The only
inhabitant of that premise in the tree so far was the trivial zero datum
`InvariantCollarGreenPullbackReduction.upperGreenW22Data_zero`, whose one-sided integration-by-parts
identities `firstGreen`/`secondGreen` hold vacuously as `0 = 0`.  Here we prove the **actual**
half-space Gauss–Green theorem for a genuine smooth compactly-supported field on the upper half plane
(`integral_upperHalfPlane_fderiv_axis`), and use it to build

* `smoothUpperGreenW22Data f hf hfc : UpperGreenW22Data f (fun i ↦ ∂ᵢf) (fun i j ↦ ∂ⱼ∂ᵢf)`

for **every** `ContDiff ℝ ∞` compactly-supported `f`, whose `firstGreen`/`secondGreen` are the true
integration-by-parts identities with the honest one-dimensional boundary traces `t ↦ f (0, t)` and
`t ↦ ∂ᵢf (0, t)` — not `0 = 0`.  The boundary trace is genuinely nonzero for a suitable `f`
(`bumpField_boundaryTrace_ne_zero`, using a product of one-dimensional bump functions), so this
is the honest non-degenerate companion to `upperGreenW22Data_zero`.

The theorem is proved elementarily: Fubini across the flat seam via the measure-preserving coordinate
equivalence `Fin 2 → ℝ ≃ ℝ × ℝ`, followed by the one-dimensional fundamental theorem of calculus on
the half-line (`HasCompactSupport.integral_Ioi_deriv_eq`, giving the boundary term in the normal
direction) and on the whole line (`integral_eq_zero_of_hasDerivAt_of_integrable`, giving no boundary
term in the tangential direction).
-/

open MeasureTheory Set Function
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceSmoothGreenWitness

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure

/-- The coordinate equivalence `Fin 2 → ℝ ≃L[ℝ] ℝ × ℝ`, `x ↦ (x 0, x 1)`. -/
def cle : CoordinatePlane ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ

@[simp] theorem cle_apply (x : CoordinatePlane) : cle x = (x 0, x 1) := rfl

@[simp] theorem cle_symm_apply_zero (p : ℝ × ℝ) : (cle.symm p) 0 = p.1 := by
  have : cle (cle.symm p) = (( cle.symm p) 0, (cle.symm p) 1) := cle_apply _
  rw [cle.apply_symm_apply] at this
  exact (congrArg Prod.fst this).symm

@[simp] theorem cle_symm_apply_one (p : ℝ × ℝ) : (cle.symm p) 1 = p.2 := by
  have : cle (cle.symm p) = ((cle.symm p) 0, (cle.symm p) 1) := cle_apply _
  rw [cle.apply_symm_apply] at this
  exact (congrArg Prod.snd this).symm

theorem cle_symm_zero_snd (t : ℝ) : cle.symm (0, t) = boundaryPoint t := by
  funext i
  fin_cases i
  · simp [boundaryPoint]
  · simp [boundaryPoint]

theorem cle_symm_one_zero : cle.symm ((1 : ℝ), (0 : ℝ)) = coordinateAxis 0 := by
  funext i; fin_cases i <;> simp [coordinateAxis]

theorem cle_symm_zero_one : cle.symm ((0 : ℝ), (1 : ℝ)) = coordinateAxis 1 := by
  funext i; fin_cases i <;> simp [coordinateAxis]

/-- `cle` is measure preserving for `volume`, since as a function it is the measurable equivalence
`MeasurableEquiv.finTwoArrow`. -/
theorem measurePreserving_cle :
    MeasurePreserving cle (volume : Measure CoordinatePlane) (volume : Measure (ℝ × ℝ)) := by
  have hfun : (cle : CoordinatePlane → ℝ × ℝ) = (MeasurableEquiv.finTwoArrow : CoordinatePlane → ℝ × ℝ) := rfl
  have := volume_preserving_finTwoArrow (α := ℝ)
  rwa [← hfun] at this

theorem measurableEmbedding_cle :
    MeasurableEmbedding (cle : CoordinatePlane → ℝ × ℝ) :=
  cle.toHomeomorph.measurableEmbedding

/-- The upper half plane pulls back, under `cle`, to `[0, ∞) ×ˢ univ`. -/
theorem image_upperHalfPlane : cle '' upperHalfPlane = Ici 0 ×ˢ (univ : Set ℝ) := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, trivial⟩
  · intro hp
    refine ⟨cle.symm p, ?_, cle.apply_symm_apply p⟩
    change 0 ≤ (cle.symm p) 0
    rw [cle_symm_apply_zero]
    exact hp.1

/-! ### Compact support of coordinate slices -/

/-- The `x₁`-slice `s ↦ ψ (cle.symm (s, c))` of a compactly-supported field has compact support. -/
theorem hasCompactSupport_slice_fst {ψ : CoordinatePlane → ℝ} (hψc : HasCompactSupport ψ) (c : ℝ) :
    HasCompactSupport (fun s : ℝ => ψ (cle.symm (s, c))) := by
  have hcpt : IsCompact (tsupport ψ) := hψc
  refine HasCompactSupport.intro (K := (fun z : CoordinatePlane => z 0) '' tsupport ψ)
    (hcpt.image (continuous_apply 0)) ?_
  intro s hs
  by_contra hne
  exact hs ⟨cle.symm (s, c), subset_tsupport _ (Function.mem_support.mpr hne), by simp⟩

/-- The `x₀`-slice `s ↦ ψ (cle.symm (c, s))` of a compactly-supported field has compact support. -/
theorem hasCompactSupport_slice_snd {ψ : CoordinatePlane → ℝ} (hψc : HasCompactSupport ψ) (c : ℝ) :
    HasCompactSupport (fun s : ℝ => ψ (cle.symm (c, s))) := by
  have hcpt : IsCompact (tsupport ψ) := hψc
  refine HasCompactSupport.intro (K := (fun z : CoordinatePlane => z 1) '' tsupport ψ)
    (hcpt.image (continuous_apply 1)) ?_
  intro s hs
  by_contra hne
  exact hs ⟨cle.symm (c, s), subset_tsupport _ (Function.mem_support.mpr hne), by simp⟩

/-! ### Slice derivatives -/

/-- The normal slice `s ↦ cle.symm (s, x1)` is the affine line `s ↦ s • e₀ + (0, x1)`. -/
theorem hasDerivAt_lineSlice_fst (x0 x1 : ℝ) :
    HasDerivAt (fun s : ℝ => cle.symm (s, x1)) (coordinateAxis 0) x0 := by
  have hrw : (fun s : ℝ => cle.symm (s, x1))
      = fun s : ℝ => s • coordinateAxis 0 + boundaryPoint x1 := by
    funext s
    have hsplit : ((s, x1) : ℝ × ℝ) = s • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), x1) := by
      simp
    rw [hsplit, map_add, map_smul, cle_symm_one_zero, cle_symm_zero_snd]
  rw [hrw]
  simpa using ((hasDerivAt_id x0).smul_const (coordinateAxis 0)).add_const (boundaryPoint x1)

/-- The tangential slice `s ↦ cle.symm (x0, s)` is the affine line `s ↦ s • e₁ + (x0, 0)`. -/
theorem hasDerivAt_lineSlice_snd (x0 x1 : ℝ) :
    HasDerivAt (fun s : ℝ => cle.symm (x0, s)) (coordinateAxis 1) x1 := by
  have hrw : (fun s : ℝ => cle.symm (x0, s))
      = fun s : ℝ => s • coordinateAxis 1 + cle.symm (x0, 0) := by
    funext s
    have hsplit : ((x0, s) : ℝ × ℝ) = s • ((0 : ℝ), (1 : ℝ)) + ((x0 : ℝ), 0) := by
      simp
    rw [hsplit, map_add, map_smul, cle_symm_zero_one]
  rw [hrw]
  simpa using ((hasDerivAt_id x1).smul_const (coordinateAxis 1)).add_const (cle.symm (x0, 0))

theorem hasDerivAt_slice_fst {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x0 x1 : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (cle.symm (s, x1)))
      (fderiv ℝ ψ (cle.symm (x0, x1)) (coordinateAxis 0)) x0 := by
  have hψf : HasFDerivAt ψ (fderiv ℝ ψ (cle.symm (x0, x1))) (cle.symm (x0, x1)) :=
    (hψ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hψf.comp x0 (hasDerivAt_lineSlice_fst x0 x1).hasFDerivAt
  have hd := hcomp.hasDerivAt
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
  exact hd

/-- The `x₁`-directional derivative of `ψ` at `cle.symm (x0, x1)` is the ordinary derivative of the
tangential slice `s ↦ ψ (cle.symm (x0, s))`. -/
theorem hasDerivAt_slice_snd {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x0 x1 : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (cle.symm (x0, s)))
      (fderiv ℝ ψ (cle.symm (x0, x1)) (coordinateAxis 1)) x1 := by
  have hψf : HasFDerivAt ψ (fderiv ℝ ψ (cle.symm (x0, x1))) (cle.symm (x0, x1)) :=
    (hψ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hψf.comp x1 (hasDerivAt_lineSlice_snd x0 x1).hasFDerivAt
  have hd := hcomp.hasDerivAt
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
  exact hd

/-! ### Integrability of the pushed-forward densities and slices -/

theorem continuous_fderivComp {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 2) :
    Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ (cle.symm p) (coordinateAxis i)) :=
  (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis i)).continuous.comp
    cle.symm.continuous

theorem hasCompactSupport_fderivComp {ψ : CoordinatePlane → ℝ} (hψc : HasCompactSupport ψ)
    (i : Fin 2) :
    HasCompactSupport (fun p : ℝ × ℝ => fderiv ℝ ψ (cle.symm p) (coordinateAxis i)) :=
  (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i)).comp_isClosedEmbedding
    cle.symm.toHomeomorph.isClosedEmbedding

theorem integrable_fderivComp {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (i : Fin 2) :
    Integrable (fun p : ℝ × ℝ => fderiv ℝ ψ (cle.symm p) (coordinateAxis i))
      (volume : Measure (ℝ × ℝ)) :=
  (continuous_fderivComp hψ i).integrable_of_hasCompactSupport (hasCompactSupport_fderivComp hψc i)

/-- The tangential slice of a continuous compactly-supported field is integrable. -/
theorem integrable_slice_snd {φ : CoordinatePlane → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (x0 : ℝ) :
    Integrable (fun s : ℝ => φ (cle.symm (x0, s))) :=
  (hφ.comp (cle.symm.continuous.comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    (hasCompactSupport_slice_snd hφc x0)

/-! ### The transfer to a product integral -/

theorem integral_upperHalfPlane_eq_prod {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (i : Fin 2) :
    ∫ x, fderiv ℝ ψ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane) =
      ∫ y in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
        fderiv ℝ ψ (cle.symm y) (coordinateAxis i) ∂(volume.prod volume) := by
  have h := measurePreserving_cle.setIntegral_image_emb measurableEmbedding_cle
    (fun p => fderiv ℝ ψ (cle.symm p) (coordinateAxis i)) upperHalfPlane
  rw [image_upperHalfPlane] at h
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← h, Measure.volume_eq_prod]

/-! ### The half-space Gauss–Green theorem -/

/-- The one-dimensional normal integral: on the half-line the flux of the normal derivative equals
the boundary trace, with a sign.  This is the fundamental theorem of calculus for the compactly
supported normal slice. -/
theorem inner_normal {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (x1 : ℝ) :
    ∫ x0 in Ici (0 : ℝ), fderiv ℝ ψ (cle.symm (x0, x1)) (coordinateAxis 0) ∂volume
      = - ψ (boundaryPoint x1) := by
  have hcd : ContDiff ℝ ∞ (fun s : ℝ => ψ (cle.symm (s, x1))) :=
    hψ.comp (cle.symm.contDiff.comp (contDiff_id.prodMk contDiff_const))
  have hcs : HasCompactSupport (fun s : ℝ => ψ (cle.symm (s, x1))) :=
    hasCompactSupport_slice_fst hψc x1
  have hcongr : ∀ x0 : ℝ, fderiv ℝ ψ (cle.symm (x0, x1)) (coordinateAxis 0)
      = deriv (fun s : ℝ => ψ (cle.symm (s, x1))) x0 :=
    fun x0 => ((hasDerivAt_slice_fst hψ x0 x1).deriv).symm
  simp only [hcongr]
  rw [integral_Ici_eq_integral_Ioi,
    HasCompactSupport.integral_Ioi_deriv_eq (hcd.of_le (by norm_num)) hcs 0]
  simp only [cle_symm_zero_snd]

/-- **The half-space Gauss–Green theorem, normal direction.**  For a smooth compactly-supported
field, the integral over the upper half plane of the normal partial derivative equals minus the
integral of the boundary trace.  This is the genuine boundary term (no reflection, no assumption). -/
theorem integral_upperHalfPlane_fderiv_normal {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, fderiv ℝ ψ x (coordinateAxis 0) ∂(volume.restrict upperHalfPlane) =
      -∫ t, ψ (boundaryPoint t) := by
  have hint : Integrable (fun p : ℝ × ℝ => fderiv ℝ ψ (cle.symm p) (coordinateAxis 0))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_fderivComp hψ hψc 0
  have hF : Integrable
      (uncurry (fun x0 x1 : ℝ => fderiv ℝ ψ (cle.symm (x0, x1)) (coordinateAxis 0)))
      ((volume.restrict (Ici 0)).prod (volume.restrict univ)) := by
    rw [Measure.prod_restrict]
    exact hint.integrableOn
  rw [integral_upperHalfPlane_eq_prod hψ hψc 0, setIntegral_prod _ hint.integrableOn,
    integral_integral_swap hF]
  simp only [setIntegral_univ, inner_normal hψ hψc, integral_neg]

/-- **The half-space Gauss–Green theorem, tangential direction.**  For a smooth compactly-supported
field, the integral over the upper half plane of a tangential partial derivative vanishes: the
tangential slices are whole-line derivatives of compactly-supported functions. -/
theorem integral_upperHalfPlane_fderiv_tangential {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, fderiv ℝ ψ x (coordinateAxis 1) ∂(volume.restrict upperHalfPlane) = 0 := by
  have hint : Integrable (fun p : ℝ × ℝ => fderiv ℝ ψ (cle.symm p) (coordinateAxis 1))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_fderivComp hψ hψc 1
  rw [integral_upperHalfPlane_eq_prod hψ hψc 1, setIntegral_prod _ hint.integrableOn]
  have hzero : ∀ x0 : ℝ,
      ∫ x1 in (univ : Set ℝ), fderiv ℝ ψ (cle.symm (x0, x1)) (coordinateAxis 1) ∂volume = 0 := by
    intro x0
    rw [setIntegral_univ]
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun x1 => hasDerivAt_slice_snd hψ x0 x1)
      (integrable_slice_snd (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis 1)).continuous
        (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis 1)) x0)
      (integrable_slice_snd hψ.continuous hψc x0)
  simp only [hzero, integral_zero]

/-- **The half-space Gauss–Green theorem.**  Combines the normal and tangential directions. -/
theorem integral_upperHalfPlane_fderiv_axis {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (i : Fin 2) :
    ∫ x, fderiv ℝ ψ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane) =
      -(if i = 0 then ∫ t, ψ (boundaryPoint t) else 0) := by
  fin_cases i
  · simpa using integral_upperHalfPlane_fderiv_normal hψ hψc
  · simpa using integral_upperHalfPlane_fderiv_tangential hψ hψc

/-! ### The general one-sided Green identity for smooth compactly-supported data -/

/-- **The one-sided integration-by-parts (Green) identity.**  For smooth compactly-supported `f` and
test function `φ`, the pairing of `f` against the `i`-directional derivative of `φ` over the upper
half plane equals the interior pairing against `-∂ᵢf` plus, in the normal direction only, the
boundary trace term.  Proved from the Gauss–Green theorem applied to the product `f · φ` together
with the Leibniz rule.  This is precisely the shape of `UpperGreenW22Data.firstGreen`/`secondGreen`,
now with a genuine (non-vacuous) right-hand side. -/
theorem green_of_smooth {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (i : Fin 2) {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, f x * fderiv ℝ φ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane) =
      -(if i = 0 then ∫ t, f (boundaryPoint t) * φ (boundaryPoint t) else 0)
        - ∫ x, fderiv ℝ f x (coordinateAxis i) * φ x ∂(volume.restrict upperHalfPlane) := by
  have hΨ : ContDiff ℝ ∞ (fun x => f x * φ x) := hf.mul hφ
  have hΨc : HasCompactSupport (fun x => f x * φ x) := hfc.mul_right
  have hcore := integral_upperHalfPlane_fderiv_axis hΨ hΨc i
  have hprod : ∀ x : CoordinatePlane, fderiv ℝ (fun y => f y * φ y) x (coordinateAxis i)
      = f x * fderiv ℝ φ x (coordinateAxis i) + fderiv ℝ f x (coordinateAxis i) * φ x := by
    intro x
    rw [fderiv_fun_mul (hf.differentiable (by simp)).differentiableAt
      (hφ.differentiable (by simp)).differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      smul_eq_mul]
    ring
  have hint1 : Integrable (fun x => f x * fderiv ℝ φ x (coordinateAxis i))
      (volume.restrict upperHalfPlane) :=
    ((hf.continuous.mul (EuclideanClosable.contDiff_fderiv_apply hφ
      (coordinateAxis i)).continuous).integrable_of_hasCompactSupport
        hfc.mul_right).mono_measure Measure.restrict_le_self
  have hint2 : Integrable (fun x => fderiv ℝ f x (coordinateAxis i) * φ x)
      (volume.restrict upperHalfPlane) :=
    (((EuclideanClosable.contDiff_fderiv_apply hf (coordinateAxis i)).continuous.mul
      hφ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_right
          (EuclideanClosable.hasCompactSupport_fderiv_apply hfc
            (coordinateAxis i)))).mono_measure Measure.restrict_le_self
  have hsplit : ∫ x, fderiv ℝ (fun y => f y * φ y) x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane)
      = (∫ x, f x * fderiv ℝ φ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane))
        + ∫ x, fderiv ℝ f x (coordinateAxis i) * φ x ∂(volume.restrict upperHalfPlane) := by
    rw [← integral_add hint1 hint2]
    exact integral_congr_ae (.of_forall hprod)
  rw [hsplit] at hcore
  linarith [hcore]

/-! ### The non-degenerate Green carrier of a smooth compactly-supported field -/

/-- `L²` membership of a boundary restriction of a continuous compactly-supported field. -/
theorem memLp_boundaryComp {φ : CoordinatePlane → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    MemLp (fun t => φ (boundaryPoint t)) 2 (volume : Measure ℝ) := by
  have hbp_eq : (fun t : ℝ => φ (boundaryPoint t)) = fun t => φ (cle.symm (0, t)) := by
    funext t; rw [cle_symm_zero_snd]
  rw [hbp_eq]
  exact (hφ.comp (cle.symm.continuous.comp
    (continuous_const.prodMk continuous_id))).memLp_of_hasCompactSupport
      (hasCompactSupport_slice_snd hφc 0)

/-- **The genuinely non-degenerate `UpperGreenW22Data` of a smooth compactly-supported field.**  Its
value/first/second jets are the honest partial-derivative jets of `ψ`, its one-dimensional boundary
traces are the boundary restrictions `t ↦ ψ (0, t)` and `t ↦ ∂ᵢψ (0, t)`, and its Green premises
`firstGreen`/`secondGreen` are the true half-space integration-by-parts identities proved above — not
the vacuous `0 = 0` of `upperGreenW22Data_zero`.  This is a genuine inhabitant of the Green premise
for every smooth compactly-supported field. -/
def smoothUpperGreenW22Data {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    UpperGreenW22Data ψ (fun i x => fderiv ℝ ψ x (coordinateAxis i))
      (fun i j x => fderiv ℝ (fun y => fderiv ℝ ψ y (coordinateAxis i)) x (coordinateAxis j)) where
  valueTrace := fun t => ψ (boundaryPoint t)
  firstTrace := fun i t => fderiv ℝ ψ (boundaryPoint t) (coordinateAxis i)
  value_memLp := (hψ.continuous.memLp_of_hasCompactSupport hψc).restrict _
  first_memLp := fun i =>
    ((EuclideanClosable.contDiff_fderiv_apply hψ
        (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i))).restrict _
  second_memLp := fun i j =>
    ((EuclideanClosable.contDiff_fderiv_apply
        (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis i))
        (coordinateAxis j)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply
        (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i))
        (coordinateAxis j))).restrict _
  valueTrace_memLp := memLp_boundaryComp hψ.continuous hψc
  firstTrace_memLp := fun i => memLp_boundaryComp
    (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis i)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i))
  firstGreen := fun i φ hφ hφc => by
    simpa only [boundaryPairing] using green_of_smooth hψ hψc i hφ hφc
  secondGreen := fun i j φ hφ hφc => by
    simpa only [boundaryPairing] using green_of_smooth
      (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis i))
      (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i)) j hφ hφc

/-- The boundary value trace of the smooth Green carrier is the boundary restriction of `ψ`. -/
@[simp] theorem smoothUpperGreenW22Data_valueTrace {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (t : ℝ) :
    (smoothUpperGreenW22Data hψ hψc).valueTrace t = ψ (boundaryPoint t) := rfl

/-! ### A concrete field with nonzero boundary trace (non-degeneracy witnessed) -/

/-- A one-dimensional bump function centred at the origin. -/
def b1 : ContDiffBump (0 : ℝ) := default

/-- A concrete smooth compactly-supported field: the product of two one-dimensional bumps. -/
def bumpField : CoordinatePlane → ℝ := fun x => b1 (x 0) * b1 (x 1)

theorem bumpField_contDiff : ContDiff ℝ ∞ bumpField :=
  (b1.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0)).mul (b1.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1))

theorem b1_support_lt {y : ℝ} (hy : b1 y ≠ 0) : |y| < b1.rOut := by
  have : y ∈ Metric.ball (0 : ℝ) b1.rOut := by rw [← b1.support_eq]; exact hy
  simpa [Real.dist_eq] using this

theorem bumpField_hasCompactSupport : HasCompactSupport bumpField := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : CoordinatePlane) b1.rOut) ?_
  intro x hx
  by_contra hne
  obtain ⟨h0, h1⟩ := mul_ne_zero_iff.mp hne
  apply hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg b1.rOut_pos.le]
  intro i
  fin_cases i
  · rw [Real.norm_eq_abs]; exact (b1_support_lt h0).le
  · rw [Real.norm_eq_abs]; exact (b1_support_lt h1).le

/-- **Non-degeneracy.**  The boundary trace of the smooth Green carrier of `bumpField` is nonzero at
the boundary origin: `bumpField (0, 0) = b1 0 · b1 0 = 1 ≠ 0`.  Hence `smoothUpperGreenW22Data` is a
genuinely non-degenerate inhabitant of the Green premise — the honest companion to the trivial
`upperGreenW22Data_zero`. -/
theorem bumpField_boundaryTrace_ne_zero :
    (smoothUpperGreenW22Data bumpField_contDiff bumpField_hasCompactSupport).valueTrace 0 ≠ 0 := by
  rw [smoothUpperGreenW22Data_valueTrace]
  have hb0 : b1 (0 : ℝ) = 1 := b1.one_of_mem_closedBall (by simpa using b1.rIn_pos.le)
  have : bumpField (boundaryPoint 0) = 1 := by
    have e0 : (boundaryPoint (0 : ℝ)) 0 = 0 := by simp [boundaryPoint]
    have e1 : (boundaryPoint (0 : ℝ)) 1 = 0 := by simp [boundaryPoint]
    rw [bumpField, e0, e1, hb0]; ring
  rw [this]; norm_num

end SteklovLean.HalfSpaceSmoothGreenWitness

section AxiomCheck
open SteklovLean.HalfSpaceSmoothGreenWitness

/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.cle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.cle
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.cle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.cle_apply
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.cle_symm_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.cle_symm_apply_zero
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.cle_symm_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.cle_symm_apply_one
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.cle_symm_zero_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.cle_symm_zero_snd
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.cle_symm_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.cle_symm_one_zero
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.cle_symm_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.cle_symm_zero_one
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.measurePreserving_cle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.measurePreserving_cle
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.measurableEmbedding_cle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.measurableEmbedding_cle
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.image_upperHalfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.image_upperHalfPlane
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.hasCompactSupport_slice_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.hasCompactSupport_slice_fst
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.hasCompactSupport_slice_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.hasCompactSupport_slice_snd
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.hasDerivAt_lineSlice_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.hasDerivAt_lineSlice_fst
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.hasDerivAt_lineSlice_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.hasDerivAt_lineSlice_snd
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.hasDerivAt_slice_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.hasDerivAt_slice_fst
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.hasDerivAt_slice_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.hasDerivAt_slice_snd
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.continuous_fderivComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.continuous_fderivComp
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.hasCompactSupport_fderivComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.hasCompactSupport_fderivComp
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.integrable_fderivComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.integrable_fderivComp
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.integrable_slice_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.integrable_slice_snd
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.integral_upperHalfPlane_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.integral_upperHalfPlane_eq_prod
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.inner_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.inner_normal
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.integral_upperHalfPlane_fderiv_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.integral_upperHalfPlane_fderiv_normal
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.integral_upperHalfPlane_fderiv_tangential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.integral_upperHalfPlane_fderiv_tangential
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.integral_upperHalfPlane_fderiv_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.integral_upperHalfPlane_fderiv_axis
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.green_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.green_of_smooth
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.memLp_boundaryComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.memLp_boundaryComp
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.smoothUpperGreenW22Data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.smoothUpperGreenW22Data
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.smoothUpperGreenW22Data_valueTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.smoothUpperGreenW22Data_valueTrace
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.b1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.b1
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.bumpField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.bumpField
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.bumpField_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.bumpField_contDiff
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.b1_support_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.b1_support_lt
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.bumpField_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.bumpField_hasCompactSupport
/-- info: 'SteklovLean.HalfSpaceSmoothGreenWitness.bumpField_boundaryTrace_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSmoothGreenWitness.bumpField_boundaryTrace_ne_zero

end AxiomCheck
