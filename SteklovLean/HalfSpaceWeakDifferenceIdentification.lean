module

public import SteklovLean.HalfSpaceDifferenceWeakSubsequence
public import SteklovLean.CoordinateSmoothDifferenceLimit
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace SteklovLean.HalfSpaceWeakDifferenceIdentification
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- A local weak L2 limit of differences satisfies the derivative test
identity. The global L1/L2 reading is suitable for a compactly localized
original field; no smoothness of that field or derivative identity is assumed. -/
theorem equation (V : Set (CoordinatePlane)) (f g : CoordinatePlane → ℝ)
    (hf : MemLp f 2 ν) (hf1 : Integrable f ν)
    (hg : MemLp g 2 ((ν).restrict V))
    (s : ℕ → ℝ) (hs : ∀ n, s n ≠ 0) (ht : Tendsto s atTop (𝓝 0))
    (hw : ∀ φ : CoordinatePlane → ℝ, MemLp φ 2 ((ν).restrict V) →
      Tendsto (fun n ↦ ∫ x in V, difference f (s n) x*φ x ∂ν) atTop (𝓝 (∫ x in V, g x*φ x ∂ν)))
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ V) :
    IntegrableOn (fun x ↦ g x*φ x) V ν ∧
    IntegrableOn (fun x ↦ f x*fderiv ℝ φ x (coordinateAxis 1)) V ν ∧
    (∫ x in V, g x*φ x ∂ν) = -(∫ x in V, f x*fderiv ℝ φ x (coordinateAxis 1) ∂ν) := by
  have hquot (a : ℝ) (x : CoordinatePlane) :
      CoordinateSmoothDifferenceLimit.quotient φ (coordinateAxis 1) a x = difference φ a x := by
    have he : a • coordinateAxis 1 = boundaryPoint a := by
      ext i
      fin_cases i <;> simp [coordinateAxis, boundaryPoint]
    simp only [CoordinateSmoothDifferenceLimit.quotient, difference, tangentShift, he]
  have hφL : MemLp φ 2 ν := hφ.continuous.memLp_of_hasCompactSupport hc
  have hdL : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis 1)) 2 ν :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (coordinateAxis 1))
  have hleft := hw φ (hφL.restrict V)
  have hright := (CoordinateSmoothDifferenceLimit.pairing ν f φ hf1 hφ hc (coordinateAxis 1)
    (fun n ↦ -(s n)) (fun n ↦ neg_ne_zero.mpr (hs n)) (by simpa only [neg_zero] using ht.neg)).neg
  simp_rw [hquot] at hright
  have he (n : ℕ) : (∫ x in V, difference f (s n) x*φ x ∂ν) =
      -(∫ x, f x*difference φ (-(s n)) x ∂ν) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hy ↦ hx (hsub hy)), mul_zero])]
    exact (HalfSpaceDifferenceIntegration.integration_by_parts hf hφL (s n)).2.2
  simp_rw [← he] at hright
  have hlim := tendsto_nhds_unique hleft hright
  have heD : (∫ x in V, f x*fderiv ℝ φ x (coordinateAxis 1) ∂ν) = ∫ x, f x*fderiv ℝ φ x (coordinateAxis 1) ∂ν := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hd : fderiv ℝ φ x (coordinateAxis 1) = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ φ y (coordinateAxis 1))
      intro hy
      exact hx (hsub ((tsupport_fderiv_apply_subset ℝ (coordinateAxis 1)) hy))
    rw [hd, mul_zero]
  rw [← heD] at hlim
  exact ⟨hg.integrable_mul (hφL.restrict V), (hf.integrable_mul hdL).integrableOn, hlim⟩

/-- Uniform local tangent differences construct an actual L2 weak derivative
identity on the half-plane. Global L1 is explicit, for compact localized readings. -/
theorem exists_derivative (V : Set CoordinatePlane) (f : CoordinatePlane → ℝ)
    (hf : MemLp f 2 ν) (hf1 : Integrable f ν) (δ N : ℝ) (hδ : 0 < δ) (hN : 0 ≤ N)
    (hb : ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      (∫ x in V, (difference f a x)^2 ∂ν) ≤ N) :
    ∃ g : CoordinatePlane → ℝ, MemLp g 2 ((ν).restrict V) ∧
      (∫ x in V, (g x)^2 ∂ν) ≤ N ∧
      ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
        IntegrableOn (fun x ↦ g x*φ x) V ν ∧
        IntegrableOn (fun x ↦ f x*fderiv ℝ φ x (coordinateAxis 1)) V ν ∧
        (∫ x in V, g x*φ x ∂ν) = -(∫ x in V, f x*fderiv ℝ φ x (coordinateAxis 1) ∂ν) := by
  obtain ⟨s, hs, ht, g, hg, hgN, hw⟩ :=
    HalfSpaceDifferenceWeakSubsequence.exists_limit V f hf δ N hδ hN hb
  exact ⟨g, hg, hgN, fun φ hφ hc hsub ↦ equation V f g hf hf1 hg s
    (fun n ↦ ne_of_gt (hs n).1) ht hw φ hφ hc hsub⟩

end SteklovLean.HalfSpaceWeakDifferenceIdentification

/-- info: 'SteklovLean.HalfSpaceWeakDifferenceIdentification.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakDifferenceIdentification.equation

/-- info: 'SteklovLean.HalfSpaceWeakDifferenceIdentification.exists_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakDifferenceIdentification.exists_derivative
