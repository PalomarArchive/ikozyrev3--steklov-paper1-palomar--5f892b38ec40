module

public import SteklovLean.DenseI32FiniteTruncation
public import SteklovLean.FullChartPhysicalSobolevDenseTransfer

@[expose] public section

/-!
# Density of the finite product circle Sobolev inclusion

The one-circle Fourier truncation theorem is transported through the finite
`PiLp` presentation used by physical boundary localizations.
-/

noncomputable section

open Function

namespace SteklovLean.FiniteCircleSobolevDenseInclusion

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open FiniteCircleSobolevSynthesis
open FullChartPhysicalSobolevDenseTransfer

/-- The coefficient-preserving inclusion from finite `H³/²` data to finite
`H¹` data has dense range. -/
theorem dense_inclusion (r : ℕ) :
    DenseRange (inclusion (s := (1 : ℝ)) (t := (3 / 2 : ℝ)) r
      (by norm_num : (1 : ℝ) ≤ 3 / 2)) := by
  let S : ((i : Fin r) → B32 Unit) ≃L[ℝ] Data r (3 / 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ B32 Unit)).symm
  let T : ((i : Fin r) → V1 Unit) ≃L[ℝ] Data r 1 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ V1 Unit)).symm
  let J : ((i : Fin r) → B32 Unit) → ((i : Fin r) → V1 Unit) :=
    Pi.map (fun _ ↦ (i32 : B32 Unit → V1 Unit))
  have hJ : DenseRange J := by
    apply DenseRange.piMap
    intro i
    simpa only [DenseRange] using
      (DenseI32FiniteTruncation.dense_i32 (κ := Unit))
  apply (denseRange_iff_of_equiv
    (inclusion (s := (1 : ℝ)) (t := (3 / 2 : ℝ)) r (by norm_num)) J S T ?_).2 hJ
  intro f
  apply PiLp.ext
  intro i
  rfl

/-- A commuting pair of finite-data assembly maps transfers dense range to
the physical inclusion when the order-one assembly retracts the physical
local-data map. -/
theorem denseRange_of_assembly
    {D32 D1 X32 X1 : Type*}
    [NormedAddCommGroup D32] [NormedSpace ℝ D32]
    [NormedAddCommGroup D1] [NormedSpace ℝ D1]
    [NormedAddCommGroup X32] [NormedSpace ℝ X32]
    [NormedAddCommGroup X1] [NormedSpace ℝ X1]
    (iD : D32 →L[ℝ] D1) (iX : X32 →L[ℝ] X1)
    (assemble32 : D32 →L[ℝ] X32) (assemble1 : D1 →L[ℝ] X1)
    (localData1 : X1 →L[ℝ] D1)
    (hdense : DenseRange iD)
    (hretract : ∀ x, assemble1 (localData1 x) = x)
    (hcomm : ∀ d, iX (assemble32 d) = assemble1 (iD d)) :
    DenseRange iX := by
  have hasm : Function.Surjective assemble1 := fun x ↦ ⟨localData1 x, hretract x⟩
  have hd : DenseRange (assemble1 ∘ iD) :=
    hasm.denseRange.comp hdense assemble1.continuous
  have heq : assemble1 ∘ iD = iX ∘ assemble32 := by
    funext d
    exact (hcomm d).symm
  rw [heq] at hd
  exact DenseRange.of_comp hd

end SteklovLean.FiniteCircleSobolevDenseInclusion

section AxiomCheck

/-- info: 'SteklovLean.FiniteCircleSobolevDenseInclusion.dense_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevDenseInclusion.dense_inclusion

/-- info: 'SteklovLean.FiniteCircleSobolevDenseInclusion.denseRange_of_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevDenseInclusion.denseRange_of_assembly

end AxiomCheck
