module

public import SteklovLean.PlanarFluxOneSided
public import SteklovLean.HalfSpaceProductGreen

@[expose] public section

/-!
# Global extension of one-sided `C¹` symmetric matrices

The geometric coefficient matrix is naturally `C¹` only on the closed
physical half plane.  The established planar reflection glue gives a global
`C¹` extension of each independent entry.  Extending the off-diagonal entry
once preserves matrix symmetry exactly.
-/

noncomputable section

open Set Matrix
open scoped ContDiff Matrix

namespace SteklovLean.HalfSpaceC1SymmetricMatrixExtension

open PlanarFluxReflection PlanarFluxReflectionGlue PlanarFluxOneSided HalfSpaceProductGreen

/-- A scalar extracted from the first component of the one-sided vector glue. -/
def scalarExtension (a : Plane → ℝ) : Plane → ℝ :=
  fun z ↦ (glued (fun y ↦ (a y, (0 : ℝ))) z).1

theorem contDiff_scalarExtension {a : Plane → ℝ}
    (ha : ContDiffOn ℝ 1 a positive) :
    ContDiff ℝ 1 (scalarExtension a) := by
  have hpair : ContDiffOn ℝ 1 (fun z ↦ (a z, (0 : ℝ))) positive :=
    ha.prodMk contDiffOn_const
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (contDiff_glued hpair)

theorem scalarExtension_eq {a : Plane → ℝ} {z : Plane} (hz : z ∈ positive) :
    scalarExtension a z = a z := by
  have hz' : 0 ≤ z.1 := hz
  simp [scalarExtension, glued, hz']

/-- Every symmetric matrix that is `C¹` on the closed upper half plane has a
globally `C¹`, globally symmetric extension agreeing pointwise on that half
plane. -/
theorem exists_extension {A : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) positive)
    (hsymm : ∀ z ∈ positive, ∀ i j, A z i j = A z j i) :
    ∃ B : Plane → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, ContDiff ℝ 1 (fun z ↦ B z i j)) ∧
      (∀ z i j, B z i j = B z j i) ∧
      (∀ z ∈ positive, B z = A z) := by
  let b00 := scalarExtension (fun z ↦ A z 0 0)
  let b01 := scalarExtension (fun z ↦ A z 0 1)
  let b11 := scalarExtension (fun z ↦ A z 1 1)
  let B : Plane → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦ !![b00 z, b01 z; b01 z, b11 z]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [B, b00, b01, b11, contDiff_scalarExtension, hA]
  · intro z i j
    fin_cases i <;> fin_cases j <;> simp [B]
  · intro z hz
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · simp [B, b00, scalarExtension_eq hz]
    · simp [B, b01, scalarExtension_eq hz]
    · simp [B, b01, scalarExtension_eq hz, hsymm z hz 0 1]
    · simp [B, b11, scalarExtension_eq hz]

end SteklovLean.HalfSpaceC1SymmetricMatrixExtension

/-- info: 'SteklovLean.HalfSpaceC1SymmetricMatrixExtension.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceC1SymmetricMatrixExtension.exists_extension
