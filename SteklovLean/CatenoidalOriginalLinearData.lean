module

public import SteklovLean.AmbientAffineCoordinates
public import SteklovLean.CatenoidalEndAffineData

@[expose] public section

/-! Detection of original ambient linear forms by physical asymptotic data. -/
noncomputable section
open Bundle Manifold
open scoped BigOperators
namespace SteklovLean.CatenoidalOriginalLinearData
open ImmersionCoordinates RegularEndCompactCore RegularEndClassicalAsymptoticFlux
variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- A linear form of the original immersion with zero physical data is the zero ambient form. -/
theorem linear_eq_zero (D : ExteriorRegularGraphEnd F) (ha : D.a ≠ 0)
    (L : Ambient3 →L[ℝ] ℝ) (hL : HasExpansion D (fun x ↦ L (F.toFun x)) 0) : L = 0 := by
  obtain ⟨p, q, z, w, h⟩ := AmbientAffineCoordinates.exists_frame_coordinates D.frame L
  have he : (fun x ↦ L (F.toFun x)) = CatenoidalEndAffineData.frameAffine D p q z w := by
    funext x
    exact h (F.toFun x)
  rw [he] at hL
  obtain ⟨hp, hq, hz, hw⟩ := CatenoidalEndAffineData.coefficients_zero_of_expansion D ha p q z w hL
  ext x
  simpa only [hp, hq, hz, hw, zero_mul, zero_add, zero_apply] using h x

/-- Vanishing physical data detects coefficients of the original three coordinate functions. -/
theorem coordinate_coefficients_zero (D : ExteriorRegularGraphEnd F) (ha : D.a ≠ 0)
    (c : Fin 3 → ℝ)
    (hc : HasExpansion D (fun x ↦ ∑ i, c i * F.immersionCoordinate i x) 0) :
    ∀ i, c i = 0 := by
  let L : Ambient3 →L[ℝ] ℝ := ∑ i, c i • ambientCoordinate i
  have he : (fun x ↦ L (F.toFun x)) = (fun x ↦ ∑ i, c i * F.immersionCoordinate i x) := by
    funext x
    simp [L, C2Immersion.immersionCoordinate]
  have hL := linear_eq_zero D ha L (he ▸ hc)
  intro i
  have h := congrArg (fun A : Ambient3 →L[ℝ] ℝ ↦ A (EuclideanSpace.single i 1)) hL
  simpa [L, PiLp.single_apply] using h

/-- The expansion reading for linear combinations implies independence of the original
coordinate data on a catenoidal end. Assembly of that reading for a chosen q is separate. -/
theorem data_linearIndependent (D : ExteriorRegularGraphEnd F) (ha : D.a ≠ 0)
    (d : Fin 3 → EndAsymptoticData.OneEndData)
    (hd : ∀ c : Fin 3 → ℝ,
      HasExpansion D (fun x ↦ ∑ i, c i * F.immersionCoordinate i x) (∑ i, c i • d i)) :
    LinearIndependent ℝ d := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply coordinate_coefficients_zero D ha c
  simpa only [hc] using hd c

end SteklovLean.CatenoidalOriginalLinearData

/-- info: 'SteklovLean.CatenoidalOriginalLinearData.linear_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidalOriginalLinearData.linear_eq_zero

/-- info: 'SteklovLean.CatenoidalOriginalLinearData.coordinate_coefficients_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidalOriginalLinearData.coordinate_coefficients_zero

/-- info: 'SteklovLean.CatenoidalOriginalLinearData.data_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidalOriginalLinearData.data_linearIndependent
