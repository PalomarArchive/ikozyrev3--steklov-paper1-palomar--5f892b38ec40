module

public import SteklovLean.PlanarWeightedEnergy
public import SteklovLean.PlanarUniformEllipticity

@[expose] public section

/-! # Constructed ellipticity control for weighted scalar gradients

The compact ellipticity constant is chosen independently of the nonnegative
weight and the compact scalar. The energy is the literal matrix-gradient pairing.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators

namespace SteklovLean.PlanarWeightedEllipticity

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open HalfSpaceRellichStress (rderiv)
open PlanarDivergenceProduct (energy)
open PlanarRellichGradientBound (gradientSq)
open PlanarCarlemanSecondOrder (integrable_of_scalar_support)

/-- The pointwise energy equals the previously controlled matrix quadratic form. -/
theorem energy_eq_quadratic (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Plane → ℝ) (x : Plane) :
    energy A v v x = PlanarUniformEllipticity.quadratic (A x) (fun i ↦ rderiv v i x) := by
  simp only [energy, flux, rderiv, PlanarUniformEllipticity.quadratic, Fin.sum_univ_two]
  ring

theorem exists_gradient_control {K : Set Plane} (hK : IsCompact K)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) K)
    (hpos : ∀ x ∈ K, (A x).PosDef) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ v : Plane → ℝ, ∀ x ∈ K,
      gradientSq v x ≤ L * energy A v v x := by
  obtain ⟨L, hL, hb⟩ := PlanarUniformEllipticity.on_compact hK hA hpos
  refine ⟨L, hL, ?_⟩
  intro v x hx
  have hLp : 0 < L := by linarith
  have h := mul_le_mul_of_nonneg_left (hb x hx (fun i ↦ rderiv v i x)).1 hLp.le
  rw [← mul_assoc, mul_inv_cancel₀ hLp.ne', one_mul] at h
  rw [energy_eq_quadratic]
  exact h

/-- A derived uniform constant compares weighted gradient and energy integrals.
Only the weight's values on K must be nonnegative. -/
theorem exists_integral_gradient_control {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hpos : ∀ x ∈ K, (A x).PosDef) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ w : Plane → ℝ, ContinuousOn w U → (∀ x ∈ K, 0 ≤ w x) →
      ∀ v : Plane → ℝ, ContDiff ℝ 2 v → tsupport v ⊆ K →
      (∫ x, w x * gradientSq v x) ≤ L * ∫ x, w x * energy A v v x := by
  obtain ⟨L, hL, hb⟩ := exists_gradient_control hK (fun i j ↦ (hA i j).continuousOn.mono hKU) hpos
  refine ⟨L, hL, ?_⟩
  intro w hw hwpos v hv hvK
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have hvU := hvK.trans hKU
  have hgrad : ContinuousOn (gradientSq v) U :=
    (((hv.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const (y := Module.Basis.finTwoProd ℝ 0))).pow 2).continuousOn.add
    (((hv.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const (y := Module.Basis.finTwoProd ℝ 1))).pow 2).continuousOn
  have hiG : Integrable (fun x ↦ w x * gradientSq v x) := by
    apply integrable_of_scalar_support hU hvc hvU (hw.mul hgrad)
    intro x hx
    simp [gradientSq, rderiv, fderiv_of_notMem_tsupport ℝ hx]
  have hiE : Integrable (fun x ↦ w x * energy A v v x) := by
    apply integrable_of_scalar_support hU hvc hvU
      (hw.mul (PlanarCarlemanPotential.contDiffOn_energy hU hA hv.contDiffOn hv.contDiffOn).continuousOn)
    intro x hx
    simp [energy, fderiv_of_notMem_tsupport ℝ hx]
  rw [← integral_const_mul]
  apply integral_mono hiG (hiE.const_mul L)
  intro x
  by_cases hx : x ∈ K
  · have h := mul_le_mul_of_nonneg_left (hb v x hx) (hwpos x hx)
    change w x * gradientSq v x ≤ L * (w x * energy A v v x)
    nlinarith [h]
  · have hxs : x ∉ tsupport v := fun h ↦ hx (hvK h)
    simp [gradientSq, rderiv, energy, fderiv_of_notMem_tsupport ℝ hxs]

end SteklovLean.PlanarWeightedEllipticity

/-- info: 'SteklovLean.PlanarWeightedEllipticity.exists_integral_gradient_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarWeightedEllipticity.exists_integral_gradient_control
