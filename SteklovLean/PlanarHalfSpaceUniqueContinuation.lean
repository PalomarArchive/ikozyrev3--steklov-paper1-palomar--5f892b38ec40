module

public import SteklovLean.PlanarCarlemanCutoffGeometry
public import SteklovLean.CarlemanWeightedVanishing

@[expose] public section

/-! # Local continuation from a zero half-space for C2 elliptic equations

The noncritical phase, compact cutoff, weight separation and Carleman constants
are all constructed from local C2 regularity and positive definiteness.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.PlanarHalfSpaceUniqueContinuation
open PlanarFluxReflection (Plane)
open PlanarZeroExtensionEquation (divergence)
open PlanarDivergenceProduct (energy)
open PlanarCarlemanPhase (phase)
open PlanarCarlemanCutoffGeometry

/-- Cauchy-side vanishing extends to a full neighborhood of the interface point.
No UCP or Carleman bound is a hypothesis. Coefficients may be arbitrary off U. -/
theorem eventually_eq_zero {U : Set Plane} (hU : IsOpen U) {p : Plane} (hp : p ∈ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {w : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hpos : ∀ x ∈ U, (A x).PosDef) (hw : ContDiffOn ℝ 2 w U)
    (heq : ∀ x ∈ U, divergence A w x = 0)
    (hzero : ∀ x ∈ U, x.1 < p.1 → w x = 0) : w =ᶠ[𝓝 p] 0 := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let r : ℝ := ε / 4
  have hr : 0 < r := by dsimp only [r]; positivity
  have hKU : closedBall p (2 * r) ⊆ U := by
    intro x hx
    apply hεU
    change dist x p < ε
    change dist x p ≤ 2 * r at hx
    exact lt_of_le_of_lt hx (by dsimp only [r]; linarith)
  let K := closedBall p (2 * r)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨χ, hχ, hχK, hχone, hgap⟩ := exists_cutoff hU p hr hKU
  have hψ : ContDiffOn ℝ 3 (phase p) U :=
    ((PlanarCarlemanPhase.contDiff_phase p).of_le (by norm_num)).contDiffOn
  have hs : ∀ x ∈ U, (A x).IsSymm :=
    fun x hx ↦ Matrix.isHermitian_iff_isSymm.mp (hpos x hx).isHermitian
  obtain ⟨κ, hκ, c, hc, T, hT, hcar⟩ :=
    PlanarCarlemanLocalization.exists_cutoff_estimate hU hK hKU hA hψ hs
      (fun x hx ↦ hpos x (hKU hx)) (fun x hx ↦ PlanarCarlemanPhase.energy_pos A p x (hpos x (hKU hx)))
  let φ : Plane → ℝ := fun x ↦ Real.exp (κ * phase p x)
  let f : Plane → ℝ := fun x ↦ χ x * w x
  let g : Plane → ℝ := cutoffError A χ w
  have hχ2 : ContDiffOn ℝ 2 χ U := (hχ.of_le (by norm_num)).contDiffOn
  have hfK : tsupport f ⊆ K := tsupport_mul_subset_left.trans hχK
  have hf : Continuous f :=
    (PlanarCarlemanLocalization.contDiff_of_local hU (hχ2.mul hw) (hfK.trans hKU)).continuous
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hfK
  have hgK : tsupport g ⊆ K := by
    apply (PlanarRellichIntegral.tsupport_subset_of_zero
      (fun x hx ↦ cutoffError_eq_zero_off A χ w hx)).trans hχK
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgK
  have hA1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U :=
    fun i j ↦ (hA i j).of_le (by norm_num)
  have hgU : ContinuousOn g U :=
    (hw.continuousOn.mul (PlanarZeroExtensionEquation.continuousOn_divergence hU hA1 hχ2)).add
      (continuousOn_const.mul (PlanarConjugationAdjoints.continuousOn_energy hU hA1 hχ2 hw))
  have hg : Continuous g := EuclideanC1Integration.continuous_of_tsupport_subset hU hgU (hgK.trans hKU)
  have hφ : Continuous φ := Real.continuous_exp.comp
    (continuous_const.mul (PlanarCarlemanPhase.contDiff_phase p).continuous)
  let β : ℝ := Real.exp (κ * (-min r (r ^ 2)))
  have herr : ∀ x, g x ≠ 0 → φ x ≤ β := by
    intro x hx
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (hgap A w hzero x hx) (by linarith)
  have hestimate : ∀ τ : ℝ, T ≤ τ →
      c * τ ^ 3 * (∫ x, (Real.exp (τ * φ x) * f x) ^ 2) ≤
        ∫ x, (Real.exp (τ * φ x) * g x) ^ 2 := by
    intro τ hτ
    exact hcar χ w hχ2 hχK hw heq τ hτ
  have hvan := CarlemanWeightedVanishing.eq_zero_on_superlevel hf hfc hg hgc hφ hc herr hestimate
  have hβ : β < φ p := by
    have hm : 0 < min r (r ^ 2) := lt_min hr (sq_pos_of_pos hr)
    apply Real.exp_lt_exp.mpr
    rw [PlanarCarlemanPhase.phase_at_center]
    have hk : 0 < κ := by linarith
    nlinarith [mul_pos hk hm]
  have hopen : IsOpen {x | β < φ x} := isOpen_lt continuous_const hφ
  filter_upwards [hopen.mem_nhds hβ, Metric.ball_mem_nhds p hr] with x hxφ hxball
  have hfzero := hvan hxφ
  change χ x * w x = 0 at hfzero
  rw [hχone hxball, Pi.one_apply, one_mul] at hfzero
  exact hfzero

end SteklovLean.PlanarHalfSpaceUniqueContinuation

/-- info: 'SteklovLean.PlanarHalfSpaceUniqueContinuation.eventually_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarHalfSpaceUniqueContinuation.eventually_eq_zero
