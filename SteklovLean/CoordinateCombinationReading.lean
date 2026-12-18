module

public import SteklovLean.CatenoidalOriginalLinearData
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Filter
open scoped BigOperators
namespace SteklovLean.CoordinateCombinationReading
open ImmersionCoordinates RegularEndCompactCore RegularEndClassicalAsymptoticFlux

/-- Finite combinations retain the given physical representatives of a linear L² readout. -/
theorem value_sum_ae {M X ι : Type*} [MeasurableSpace M] (μ : Measure M)
    [AddCommGroup X] [Module ℝ X] [Fintype ι]
    (V : X →ₗ[ℝ] Lp ℝ 2 μ) (xi : ι → X) (f : ι → M → ℝ)
    (hf : ∀ i, (V (xi i) : M → ℝ) =ᵐ[μ] f i) (c : ι → ℝ) :
    (V (∑ i, c i • xi i) : M → ℝ) =ᵐ[μ] (fun x ↦ ∑ i, c i * f i x) := by
  rw [map_sum]
  simp only [map_smul]
  apply (Lp.coeFn_finsetSum _ _).trans
  have h := eventuallyEq_sum (s := Finset.univ) fun i _ ↦
    (Lp.coeFn_smul (c i) (V (xi i))).trans ((hf i).fun_comp fun t ↦ c i * t)
  filter_upwards [h] with x hx
  simpa using hx

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- Coordinate combinations inherit C¹ regularity from the original immersion. -/
theorem coordinate_sum_contMDiff (c : Fin 3 → ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) 1 (fun x ↦ ∑ i, c i * F.immersionCoordinate i x) := by
  have h (i : Fin 3) : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun x ↦ c i * F.immersionCoordinate i x) :=
    contMDiff_const.mul ((F.immersionCoordinate_contMDiff_two i).of_le (by norm_num))
  convert ((h 0).add (h 1)).add (h 2) using 1
  funext x
  simp [Fin.sum_univ_three]

/-- The full physical expansion reading and scalar-faithful coordinate representatives
imply independence of their data on a catenoidal end. -/
theorem data_independent [MeasurableSpace M] {X : Type*} [AddCommGroup X] [Module ℝ X]
    (μ : Measure M) (D : ExteriorRegularGraphEnd F) (ha : D.a ≠ 0)
    (V : X →ₗ[ℝ] Lp ℝ 2 μ) (Q : X →ₗ[ℝ] EndAsymptoticData.OneEndData)
    (xi : Fin 3 → X)
    (hxi : ∀ i, (V (xi i) : M → ℝ) =ᵐ[μ] F.immersionCoordinate i)
    (hQ : ∀ x f, ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M) →
      (V x : M → ℝ) =ᵐ[μ] f → HasExpansion D f (Q x)) :
    LinearIndependent ℝ (fun i ↦ Q (xi i)) := by
  apply CatenoidalOriginalLinearData.data_linearIndependent D ha
  intro c
  have h := hQ (∑ i, c i • xi i) (fun x ↦ ∑ i, c i * F.immersionCoordinate i x)
    (coordinate_sum_contMDiff c).contMDiffOn
    (value_sum_ae μ V xi F.immersionCoordinate hxi c)
  simpa only [map_sum, map_smul] using h
/-- One catenoidal component detects independence in the full end-data space. -/
theorem data_independent_at_end [MeasurableSpace M] {X J : Type*}
    [AddCommGroup X] [Module ℝ X] (μ : Measure M)
    (D : J → ExteriorRegularGraphEnd F) (j : J) (ha : (D j).a ≠ 0)
    (V : X →ₗ[ℝ] Lp ℝ 2 μ) (Q : X →ₗ[ℝ] (J → EndAsymptoticData.OneEndData))
    (xi : Fin 3 → X)
    (hxi : ∀ i, (V (xi i) : M → ℝ) =ᵐ[μ] F.immersionCoordinate i)
    (hQ : ∀ x f, ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M) →
      (V x : M → ℝ) =ᵐ[μ] f → ∀ k, HasExpansion (D k) f (Q x k)) :
    LinearIndependent ℝ (fun i ↦ Q (xi i)) := by
  let Qj := (LinearMap.proj j).comp Q
  have hlocal := data_independent μ (D j) ha V Qj xi hxi
    (fun x f hf hv ↦ hQ x f hf hv j)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hlocal c
  have h := congrArg (fun d : J → EndAsymptoticData.OneEndData ↦ d j) hc
  simpa [Qj, Finset.sum_apply] using h

end SteklovLean.CoordinateCombinationReading

/-- info: 'SteklovLean.CoordinateCombinationReading.value_sum_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateCombinationReading.value_sum_ae

/-- info: 'SteklovLean.CoordinateCombinationReading.coordinate_sum_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateCombinationReading.coordinate_sum_contMDiff

/-- info: 'SteklovLean.CoordinateCombinationReading.data_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateCombinationReading.data_independent

/-- info: 'SteklovLean.CoordinateCombinationReading.data_independent_at_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateCombinationReading.data_independent_at_end
