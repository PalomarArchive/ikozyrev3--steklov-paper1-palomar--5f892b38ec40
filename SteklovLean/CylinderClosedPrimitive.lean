module

public import SteklovLean.PlanarFluxPrimitive
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # A periodic primitive from a closed cylinder form and vanishing limiting period

Poincare's lemma constructs a primitive on the convex covering half-plane.
The difference under one deck translation has zero derivative, hence is
constant. Its value is the angular integral of the original form; the assumed
zero limit forces that constant to vanish. Thus the primitive is single-valued
around the cylinder. Closedness and decay here are explicit analytic inputs;
this module does not infer them from an immersion or uniformize an end.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
namespace SteklovLean.CylinderClosedPrimitive

/-- A C1 closed periodic one-form on a cylinder cover whose angular integrals
tend to zero has zero angular integral at every height and a constructed C2
primitive periodic in the angle. No primitive or zero-period premise is used. -/
theorem exists_periodic_primitive (R : ℝ)
    (W : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ)
    (hW : ContDiffOn ℝ 1 W {z | R < z.1})
    (hclosed : ∀ z, R < z.1 → ∀ v w,
      fderiv ℝ W z v w = fderiv ℝ W z w v)
    (hperiod : ∀ z, R < z.1 → W (z + (0, 2 * Real.pi)) = W z)
    (hlim : Tendsto (fun r : ℝ ↦ ∫ θ in 0..2 * Real.pi, W (r, θ) (0, 1))
      atTop (𝓝 0)) :
    ∃ v : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 v {z | R < z.1} ∧
      (∀ z, R < z.1 → HasFDerivAt v (W z) z) ∧
      (∀ r, R < r → Function.Periodic (fun θ ↦ v (r, θ)) (2 * Real.pi)) ∧
      ∀ r, R < r → (∫ θ in 0..2 * Real.pi, W (r, θ) (0, 1)) = 0 := by
  let U : Set (ℝ × ℝ) := {z | R < z.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hconv : Convex ℝ U :=
    convex_halfSpace_gt (f := fun z : ℝ × ℝ ↦ z.1) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ R
  obtain ⟨v, hv⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
    (hW.differentiableOn (by norm_num)) hclosed
  have hvc : ContDiffOn ℝ 2 v U := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun z hz ↦ (hv z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hW.congr (fun z hz ↦ (hv z hz).fderiv)
  let d : ℝ × ℝ → ℝ := fun z ↦ v (z + (0, 2 * Real.pi)) - v z
  have hd (z : ℝ × ℝ) (hz : z ∈ U) : HasFDerivAt d (0 : (ℝ × ℝ) →L[ℝ] ℝ) z := by
    have hz' : z + (0, 2 * Real.pi) ∈ U := by simpa [U] using hz
    have hc := (hv _ hz').comp z ((hasFDerivAt_id z).add_const (0, 2 * Real.pi))
    have he := hc.sub (hv z hz)
    convert he using 1 <;> try simp [d, Function.comp_def, hperiod z hz]
    all_goals rfl
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_fderiv_eq_zero hconv.isPreconnected
    (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd z hz).fderiv)
  have hperiodIntegral (r : ℝ) (hr : R < r) :
      (∫ θ in 0..2 * Real.pi, W (r, θ) (0, 1)) = c := by
    have hang (θ : ℝ) : HasDerivAt (fun s ↦ v (r, s)) (W (r, θ) (0, 1)) θ := by
      exact (hv (r, θ) hr).comp_hasDerivAt θ
        ((hasDerivAt_const θ r).prodMk (hasDerivAt_id θ))
    have hcont : Continuous (fun θ ↦ W (r, θ) (0, 1)) := by
      have hread : Continuous (fun θ ↦ W (r, θ)) :=
        hW.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ hr)
      exact hread.clm_apply continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hang θ)
      (hcont.intervalIntegrable 0 (2 * Real.pi))]
    simpa only [d, Prod.mk_add_mk, add_zero, zero_add] using hc (r, 0) hr
  have hc0 : c = 0 := by
    have hcLim : Tendsto (fun r : ℝ ↦ ∫ θ in 0..2 * Real.pi, W (r, θ) (0, 1))
        atTop (𝓝 c) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop R] with r hr
      exact (hperiodIntegral r hr).symm
    exact tendsto_nhds_unique hcLim hlim
  refine ⟨v, hvc, hv, ?_, ?_⟩
  · intro r hr θ
    have he := hc (r, θ) hr
    simp only [d, Prod.mk_add_mk, add_zero] at he
    rw [hc0] at he
    exact sub_eq_zero.mp he
  · intro r hr
    exact (hperiodIntegral r hr).trans hc0

end SteklovLean.CylinderClosedPrimitive

/-- info: 'SteklovLean.CylinderClosedPrimitive.exists_periodic_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderClosedPrimitive.exists_periodic_primitive
