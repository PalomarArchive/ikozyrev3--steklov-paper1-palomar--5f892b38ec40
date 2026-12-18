module

public import SteklovLean.MatrixEnergyAbsorption
public import SteklovLean.ImmersionFluxDifferenceBound
public import SteklovLean.ImmersionFluxElliptic
public import SteklovLean.ChartBridge
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ImmersionFluxUniformConstants
open ImmersionCoordinates ImmersionChartFlux ImmersionChartConormal
open ImmersionFluxDerivatives ImmersionChartFluxCalculus
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- One uniform bound for the sum of all squared actual flux entries. -/
theorem entries {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ClosableManifold.chartU I c) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (fluxCoeff F b c i j ((extChartAt I c).symm x))^2) ≤ A := by
  have hh (i j : Fin 2) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
      ‖fluxCoeff F b c i j ((extChartAt I c).symm x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((contDiffOn_fluxCoeff F b c i j).continuousOn.mono hKU)
    exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩
  choose C hC hb using hh
  refine ⟨(∑ i : Fin 2, ∑ j : Fin 2, (C i j)^2)+1, ?_, ?_⟩
  · positivity
  · intro x hx
    have hh : (∑ i : Fin 2, ∑ j : Fin 2, (fluxCoeff F b c i j ((extChartAt I c).symm x))^2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, (C i j)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hb i j x hx) 2
      simpa only [Real.norm_eq_abs, sq_abs] using hs
    linarith

/-- One step-independent bound for the sum of all squared coefficient
differences, retaining the exact squared directional norm. The zero step is included. -/
theorem differences {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x v : E) (h : ℝ), x ∈ K → x + h • v ∈ K →
      (∑ i : Fin 2, ∑ j : Fin 2,
        ((fluxCoeff F b c i j ((extChartAt I c).symm (x + h • v)) -
          fluxCoeff F b c i j ((extChartAt I c).symm x)) / h)^2) ≤ B * ‖v‖^2 := by
  choose C hC hb using (fun i j : Fin 2 ↦
    ImmersionFluxDifferenceBound.difference_quotient F b c hK hconv hKU i j)
  refine ⟨(∑ i : Fin 2, ∑ j : Fin 2, (C i j)^2)+1, by positivity, ?_⟩
  intro x v h hx hy
  by_cases hh : h = 0
  · subst h
    simp only [div_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    positivity
  · have hs : (∑ i : Fin 2, ∑ j : Fin 2,
        ((fluxCoeff F b c i j ((extChartAt I c).symm (x + h • v)) -
          fluxCoeff F b c i j ((extChartAt I c).symm x)) / h)^2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, (C i j)^2 * ‖v‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hb i j x v h hh hx hy) 2
      simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hs
    simp_rw [← Finset.sum_mul] at hs
    nlinarith [sq_nonneg ‖v‖]

/-- The original geometric ellipticity is expressed as a positive lower
constant on the same model compact used for the coefficient bounds. -/
theorem ellipticity {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ClosableManifold.chartU I c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ K, ∀ ξ : Fin 2 → ℝ,
      κ * (ξ 0^2 + ξ 1^2) ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        ξ i * fluxCoeff F b c i j ((extChartAt I c).symm x) * ξ j := by
  have hKT := hKU.trans (ChartBridge.chartU_subset_target'' I c)
  have hS := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  have hSS : (extChartAt I c).symm '' K ⊆ (chartAt H c).source := by
    rintro p ⟨x, hx, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hx)
  obtain ⟨C, hC, hb⟩ := ImmersionFluxElliptic.on_compact F b c hS hSS
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro x hx ξ
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hC).mpr
  simpa only [mul_comm] using hb _ (mem_image_of_mem _ hx) ξ

/-- The actual variable geometric coefficients satisfy the absorbed energy
inequality with constants independent of the signed step on a single convex
compact chart piece. Directional scaling is retained explicitly. -/
theorem energy {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I c) :
    ∃ κ A B : ℝ, 0 < κ ∧ 0 < A ∧ 0 < B ∧
      ∀ (x v : E) (h : ℝ), x ∈ K → x + h • v ∈ K →
      ∀ (η s : ℝ) (ξ g d : Fin 2 → ℝ), η^2 ≤ 1 →
        let a := fun i j ↦ fluxCoeff F b c i j ((extChartAt I c).symm (x + h • v))
        let q := fun i j ↦ (fluxCoeff F b c i j ((extChartAt I c).symm (x + h • v)) -
          fluxCoeff F b c i j ((extChartAt I c).symm x)) / h
        κ^2*η^2*(∑ i : Fin 2, (ξ i)^2) ≤
          2*κ*(∑ i : Fin 2, (η^2*ξ i+2*η*d i*s)*
            ((∑ j : Fin 2, a i j*ξ j)+(∑ j : Fin 2, q i j*g j))) +
          (2+κ)*B*‖v‖^2*(∑ i : Fin 2, (g i)^2) +
          (2*A+κ)*4*s^2*(∑ i : Fin 2, (d i)^2) := by
  obtain ⟨κ, hκ, hk⟩ := ellipticity F b c hK hKU
  obtain ⟨A, hA, ha⟩ := entries F b c hK hKU
  obtain ⟨B, hB, hb⟩ := differences F b c hK hconv hKU
  refine ⟨κ, A, B, hκ, hA, hB, ?_⟩
  intro x v h hx hy η s ξ g d hη a q
  have hell : κ*(∑ i : Fin 2, (ξ i)^2) ≤ ∑ i : Fin 2, ∑ j : Fin 2, ξ i*a i j*ξ j := by
    simpa only [Fin.sum_univ_two] using hk (x+h • v) hy ξ
  have he := MatrixEnergyAbsorption.localized a q ξ g d κ η s hκ hη hell
  have ha2 : (∑ i : Fin 2, ∑ j : Fin 2, (a i j)^2) ≤ A := ha _ hy
  have hb2 : (∑ i : Fin 2, ∑ j : Fin 2, (q i j)^2) ≤ B*‖v‖^2 := hb x v h hx hy
  have hg0 : 0 ≤ ∑ i : Fin 2, (g i)^2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hd0 : 0 ≤ 4*s^2*(∑ i : Fin 2, (d i)^2) := by positivity
  have hbe := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb2 (show 0 ≤ 2+κ by linarith)) hg0
  have hae := mul_le_mul_of_nonneg_right
    (show 2*(∑ i : Fin 2, ∑ j : Fin 2, (a i j)^2)+κ ≤ 2*A+κ by linarith) hd0
  nlinarith [he, hbe, hae]

end SteklovLean.ImmersionFluxUniformConstants

/-- info: 'SteklovLean.ImmersionFluxUniformConstants.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxUniformConstants.entries

/-- info: 'SteklovLean.ImmersionFluxUniformConstants.differences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxUniformConstants.differences

/-- info: 'SteklovLean.ImmersionFluxUniformConstants.ellipticity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxUniformConstants.ellipticity

/-- info: 'SteklovLean.ImmersionFluxUniformConstants.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxUniformConstants.energy
