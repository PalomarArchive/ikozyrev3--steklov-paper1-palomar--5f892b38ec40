module

public import SteklovLean.HalfSpaceBoundaryLimits
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-!
# Locality of the actual half-space boundary traces

The proved Green identities determine traces locally: equality of the value
and normal derivative on an open ambient neighborhood gives equality of the
boundary traces there. The final results use interior approximation, so their
Green identities and boundary limits are derived, not assumed.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff

namespace SteklovLean.HalfSpaceTraceLocality

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits

/-- A genuine plane test extending a given boundary test. -/
def boundaryLift (η : ℝ → ℝ) : CoordinatePlane → ℝ :=
  fun x ↦ b1 (x 0) * η (x 1)

theorem boundaryLift_contDiff {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (boundaryLift η) :=
  (b1.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0)).mul (hη.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1))

theorem boundaryLift_hasCompactSupport {η : ℝ → ℝ} (hc : HasCompactSupport η) :
    HasCompactSupport (boundaryLift η) := by
  obtain ⟨R, _, hR⟩ := hc.isBounded.exists_pos_norm_le
  refine HasCompactSupport.intro
    (isCompact_closedBall (0 : CoordinatePlane) (max b1.rOut R)) ?_
  intro x hx
  by_contra hne
  obtain ⟨h0, h1⟩ := mul_ne_zero_iff.mp hne
  apply hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg (b1.rOut_pos.le.trans (le_max_left _ _))]
  intro i
  fin_cases i
  · rw [Real.norm_eq_abs]
    exact (b1_support_lt h0).le.trans (le_max_left _ _)
  · exact (hR _ (subset_tsupport η h1)).trans (le_max_right _ _)

theorem boundaryLift_boundary (η : ℝ → ℝ) (t : ℝ) :
    boundaryLift η (boundaryPoint t) = η t := by
  have hb : b1 (0 : ℝ) = 1 := b1.one_of_mem_closedBall (by simpa using b1.rIn_pos.le)
  simp [boundaryLift, boundaryPoint, hb]

private theorem continuous_boundaryPoint : Continuous boundaryPoint := by
  have : boundaryPoint = fun t : ℝ ↦ cle.symm (0, t) := funext fun t ↦ (cle_symm_zero_snd t).symm
  rw [this]
  fun_prop

/-- Local boundary uniqueness from the two actual normal Green identities.
The interior equality is required only on the specified open neighborhood. -/
theorem trace_ae_eq_on_of_green {f g f' g' : CoordinatePlane → ℝ} {b b' : ℝ → ℝ}
    (hb : MemLp b 2 volume) (hb' : MemLp b' 2 volume)
    (H : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f x * fderiv ℝ φ x (coordinateAxis 0) ∂(volume.restrict upperHalfPlane) =
        -boundaryPairing b φ - ∫ x, g x * φ x ∂(volume.restrict upperHalfPlane))
    (H' : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f' x * fderiv ℝ φ x (coordinateAxis 0) ∂(volume.restrict upperHalfPlane) =
        -boundaryPairing b' φ - ∫ x, g' x * φ x ∂(volume.restrict upperHalfPlane))
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (hv : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U → f x = f' x)
    (hd : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U → g x = g' x) :
    ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ U → b t = b' t := by
  obtain ⟨ψ, hsupport, hψ, hrange⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  have hz {x : CoordinatePlane} (hx : x ∉ U) : ψ x = 0 := by
    have hx' : x ∉ support ψ := by rwa [hsupport]
    exact not_not.mp hx'
  have hdz {x : CoordinatePlane} (hx : x ∉ U) : fderiv ℝ ψ x = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [hz hx]
      exact (hrange (mem_range_self y)).1
  have hpair (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      boundaryPairing b (ψ * φ) = boundaryPairing b' (ψ * φ) := by
    have hleft : (∫ x, f x * fderiv ℝ (ψ * φ) x (coordinateAxis 0)
        ∂(volume.restrict upperHalfPlane)) =
        ∫ x, f' x * fderiv ℝ (ψ * φ) x (coordinateAxis 0)
          ∂(volume.restrict upperHalfPlane) := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      by_cases hxu : x ∈ U
      · rw [hx hxu]
      · have he : fderiv ℝ (ψ * φ) x = 0 := by
          rw [fderiv_mul (hψ.differentiable (by simp)).differentiableAt
            (hφ.differentiable (by simp)).differentiableAt, hz hxu, hdz hxu]
          simp
        simp [he]
    have hright : (∫ x, g x * (ψ * φ) x ∂(volume.restrict upperHalfPlane)) =
        ∫ x, g' x * (ψ * φ) x ∂(volume.restrict upperHalfPlane) := by
      apply integral_congr_ae
      filter_upwards [hd] with x hx
      by_cases hxu : x ∈ U
      · rw [hx hxu]
      · simp [Pi.mul_apply, hz hxu]
    have h := H (ψ * φ) (hψ.mul hφ) hφc.mul_left
    have h' := H' (ψ * φ) (hψ.mul hφ) hφc.mul_left
    linarith
  have hψb : Continuous (fun t ↦ ψ (boundaryPoint t)) := hψ.continuous.comp continuous_boundaryPoint
  have he : ∀ᵐ t ∂(volume : Measure ℝ),
      ψ (boundaryPoint t) * b t = ψ (boundaryPoint t) * b' t := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (LocallyIntegrable.continuous_mul hψb (hb.locallyIntegrable (by norm_num)))
      (LocallyIntegrable.continuous_mul hψb (hb'.locallyIntegrable (by norm_num)))
    intro η hη hηc
    have hp := hpair (boundaryLift η) (boundaryLift_contDiff hη) (boundaryLift_hasCompactSupport hηc)
    simpa only [boundaryPairing, Pi.mul_apply, boundaryLift_boundary, smul_eq_mul,
      mul_comm, mul_left_comm, mul_assoc] using hp
  filter_upwards [he] with t ht htu
  have hne : ψ (boundaryPoint t) ≠ 0 := by
    change boundaryPoint t ∈ support ψ
    rwa [hsupport]
  exact mul_left_cancel₀ hne ht

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
  {f' : CoordinatePlane → ℝ} {g' : Fin 2 → CoordinatePlane → ℝ}
  {h' : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- The boundary value is local for the genuine limits constructed
from interior weak approximation. -/
theorem valueTrace_ae_eq_on (A : InteriorApprox f g h) (B : InteriorApprox f' g' h')
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (hv : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U → f x = f' x)
    (hd : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U → g 0 x = g' 0 x) :
    ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ U → valueTrace A t = valueTrace B t := by
  exact trace_ae_eq_on_of_green (exists_valueTrace A).choose_spec.1
    (exists_valueTrace B).choose_spec.1
    (fun φ hφ hφc ↦ by
      have H := (toUpperGreenW22Data A).firstGreen 0 φ hφ hφc
      simp only [ite_true] at H
      exact H)
    (fun φ hφ hφc ↦ by
      have H := (toUpperGreenW22Data B).firstGreen 0 φ hφ hφc
      simp only [ite_true] at H
      exact H) hU hv hd

/-- Each first trace is local in its actual first and normal second
interior slots, with no boundary equality as a premise. -/
theorem firstTrace_ae_eq_on (A : InteriorApprox f g h) (B : InteriorApprox f' g' h')
    (i : Fin 2) {U : Set CoordinatePlane} (hU : IsOpen U)
    (hv : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U → g i x = g' i x)
    (hd : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U → h i 0 x = h' i 0 x) :
    ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ U → firstTrace A i t = firstTrace B i t := by
  exact trace_ae_eq_on_of_green (exists_firstTrace A i).choose_spec.1
    (exists_firstTrace B i).choose_spec.1
    (fun φ hφ hφc ↦ by
      have H := (toUpperGreenW22Data A).secondGreen i 0 φ hφ hφc
      simp only [ite_true] at H
      exact H)
    (fun φ hφ hφc ↦ by
      have H := (toUpperGreenW22Data B).secondGreen i 0 φ hφ hφc
      simp only [ite_true] at H
      exact H) hU hv hd

/-- info: 'SteklovLean.HalfSpaceTraceLocality.boundaryLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundaryLift

/-- info: 'SteklovLean.HalfSpaceTraceLocality.boundaryLift_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundaryLift_contDiff

/-- info: 'SteklovLean.HalfSpaceTraceLocality.boundaryLift_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundaryLift_hasCompactSupport

/-- info: 'SteklovLean.HalfSpaceTraceLocality.boundaryLift_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundaryLift_boundary

/-- info: 'SteklovLean.HalfSpaceTraceLocality.trace_ae_eq_on_of_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_ae_eq_on_of_green

/-- info: 'SteklovLean.HalfSpaceTraceLocality.valueTrace_ae_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace_ae_eq_on

/-- info: 'SteklovLean.HalfSpaceTraceLocality.firstTrace_ae_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace_ae_eq_on

end SteklovLean.HalfSpaceTraceLocality
