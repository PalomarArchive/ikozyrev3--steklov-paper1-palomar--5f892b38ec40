module

public import SteklovLean.PlanarLevelSetCutoff
public import SteklovLean.CarlemanWeightedVanishing

@[expose] public section

/-! # Local continuation across a regular level set for C2 elliptic equations

The noncritical phase, compact cutoff, weight separation and Carleman constants
are all constructed from local C2 regularity and positive definiteness.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.PlanarLevelSetUniqueContinuation
open PlanarFluxReflection (Plane)
open PlanarZeroExtensionEquation (divergence)
open PlanarDivergenceProduct (energy)
open PlanarLevelSetPhase (phase)
open PlanarCarlemanCutoffGeometry

/-- Vanishing on the positive side of a regular level set extends through p.
The point energy is the actual first-jet nondegeneracy, not a UCP hypothesis.
The PDE and cutoff estimate are derived for the original coefficient matrix. -/
theorem eventually_eq_zero {U : Set Plane} (hU : IsOpen U) {p : Plane} (hp : p ∈ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {w : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hpos : ∀ x ∈ U, (A x).PosDef) (hw : ContDiffOn ℝ 2 w U)
    (heq : ∀ x ∈ U, divergence A w x = 0)
    (f : Plane → ℝ) (hf : ContDiff ℝ 3 f) (hfp : f p = 0)
    (hq : 0 < energy A f f p)
    (hzero : ∀ x ∈ U, 0 < f x → w x = 0) : w =ᶠ[𝓝 p] 0 := by
  have hψ : ContDiffOn ℝ 3 (phase f p) U :=
    (PlanarLevelSetPhase.contDiff_phase hf p).contDiffOn
  have hA1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U :=
    fun i j ↦ (hA i j).of_le (by norm_num)
  have henergy := PlanarConjugationAdjoints.continuousOn_energy hU hA1
    (hψ.of_le (by norm_num)) (hψ.of_le (by norm_num))
  have hqp : 0 < energy A (phase f p) (phase f p) p := by
    rw [PlanarLevelSetPhase.energy_phase_self ((hf.differentiable (by norm_num)).differentiableAt)]
    exact hq
  have hqn : {x | 0 < energy A (phase f p) (phase f p) x} ∈ 𝓝 p :=
    (henergy.continuousAt (hU.mem_nhds hp)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hqp)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hp) hqn)
  let r : ℝ := ε / 4
  have hr : 0 < r := by dsimp only [r]; positivity
  have hsmall : closedBall p (2 * r) ⊆ U ∩ {x | 0 < energy A (phase f p) (phase f p) x} := by
    intro x hx
    apply hεU
    change dist x p < ε
    change dist x p ≤ 2 * r at hx
    exact lt_of_le_of_lt hx (by dsimp only [r]; linarith)
  have hKU : closedBall p (2 * r) ⊆ U := fun _ hx ↦ (hsmall hx).1
  let K := closedBall p (2 * r)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨χ, hχ, hχK, hχone, hgap⟩ := PlanarLevelSetCutoff.exists_cutoff hU p hr hKU f hf.continuous
  have hs : ∀ x ∈ U, (A x).IsSymm :=
    fun x hx ↦ Matrix.isHermitian_iff_isSymm.mp (hpos x hx).isHermitian
  obtain ⟨κ, hκ, c, hc, T, hT, hcar⟩ :=
    PlanarCarlemanLocalization.exists_cutoff_estimate hU hK hKU hA hψ hs
      (fun x hx ↦ hpos x (hKU hx)) (fun _ hx ↦ (hsmall hx).2)
  let φ : Plane → ℝ := fun x ↦ Real.exp (κ * phase f p x)
  let v : Plane → ℝ := fun x ↦ χ x * w x
  let g : Plane → ℝ := cutoffError A χ w
  have hχ2 : ContDiffOn ℝ 2 χ U := (hχ.of_le (by norm_num)).contDiffOn
  have hvK : tsupport v ⊆ K := tsupport_mul_subset_left.trans hχK
  have hv : Continuous v :=
    (PlanarCarlemanLocalization.contDiff_of_local hU (hχ2.mul hw) (hvK.trans hKU)).continuous
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have hgK : tsupport g ⊆ K := by
    apply (PlanarRellichIntegral.tsupport_subset_of_zero
      (fun x hx ↦ cutoffError_eq_zero_off A χ w hx)).trans hχK
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgK
  have hgU : ContinuousOn g U :=
    (hw.continuousOn.mul (PlanarZeroExtensionEquation.continuousOn_divergence hU hA1 hχ2)).add
      (continuousOn_const.mul (PlanarConjugationAdjoints.continuousOn_energy hU hA1 hχ2 hw))
  have hg : Continuous g := EuclideanC1Integration.continuous_of_tsupport_subset hU hgU (hgK.trans hKU)
  have hφ : Continuous φ := Real.continuous_exp.comp
    (continuous_const.mul (PlanarLevelSetPhase.contDiff_phase hf p).continuous)
  let β : ℝ := Real.exp (κ * (-(r ^ 2)))
  have herr : ∀ x, g x ≠ 0 → φ x ≤ β := by
    intro x hx
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (hgap A w hzero x hx) (by linarith)
  have hestimate : ∀ τ : ℝ, T ≤ τ →
      c * τ ^ 3 * (∫ x, (Real.exp (τ * φ x) * v x) ^ 2) ≤
        ∫ x, (Real.exp (τ * φ x) * g x) ^ 2 := by
    intro τ hτ
    exact hcar χ w hχ2 hχK hw heq τ hτ
  have hvan := CarlemanWeightedVanishing.eq_zero_on_superlevel hv hvc hg hgc hφ hc herr hestimate
  have hβ : β < φ p := by
    have hm : 0 < r ^ 2 := sq_pos_of_pos hr
    apply Real.exp_lt_exp.mpr
    rw [PlanarLevelSetPhase.phase_self, hfp]
    have hk : 0 < κ := by linarith
    nlinarith [mul_pos hk hm]
  have hopen : IsOpen {x | β < φ x} := isOpen_lt continuous_const hφ
  filter_upwards [hopen.mem_nhds hβ, Metric.ball_mem_nhds p hr] with x hxφ hxball
  have hfzero := hvan hxφ
  change χ x * w x = 0 at hfzero
  rw [hχone hxball, Pi.one_apply, one_mul] at hfzero
  exact hfzero

end SteklovLean.PlanarLevelSetUniqueContinuation

/-- info: 'SteklovLean.PlanarLevelSetUniqueContinuation.eventually_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarLevelSetUniqueContinuation.eventually_eq_zero
