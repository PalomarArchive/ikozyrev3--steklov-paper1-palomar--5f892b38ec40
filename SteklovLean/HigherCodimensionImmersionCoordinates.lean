module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Ambient coordinates of a genuine C² immersion into Euclidean n-space

This file isolates the geometric coordinate layer needed before the paper's analytic claims about
the ambient coordinate functions can be addressed.  A `C2Immersion` contains an actual
Mathlib `IsImmersion` into Euclidean n-space.  Its scalar coordinate functions are therefore
genuinely C², their manifold differentials satisfy the chain rule, and they reconstruct the
immersion pointwise.

No Sobolev membership, harmonicity, Laplace equation, tension field, mean-curvature identity, or
boundary statement is assumed or proved here.  Those are separate geometric-analytic bridges.
-/

noncomputable section

open Manifold
open scoped BigOperators ContDiff Manifold

namespace SteklovLean.HigherCodimensionImmersionCoordinates

variable {n : ℕ}

/-- The paper's ambient Euclidean n-space. -/
abbrev AmbientN (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Projection onto one ambient Euclidean coordinate. -/
abbrev ambientCoordinate (i : Fin n) : (AmbientN n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
theorem ambientCoordinate_apply (i : Fin n) (x : (AmbientN n)) :
    ambientCoordinate i x = x i :=
  rfl

/-- A genuine C² immersion of a smooth manifold into Euclidean n-space.

The immersion property itself supplies the C² regularity; it is not duplicated as a separate
premise. -/
structure C2Immersion (n : ℕ)
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] where
  toFun : M → (AmbientN n)
  isImmersion : IsImmersion I 𝓘(ℝ, (AmbientN n)) 2 toFun

namespace C2Immersion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- A genuine C² immersion is C² as a map. -/
theorem contMDiff_two (F : C2Immersion n (M := M) I) :
    ContMDiff I 𝓘(ℝ, (AmbientN n)) 2 F.toFun :=
  F.isImmersion.contMDiff

/-- The scalar coordinate function induced by an ambient projection. -/
def immersionCoordinate (F : C2Immersion n (M := M) I) (i : Fin n) : M → ℝ :=
  ambientCoordinate i ∘ F.toFun

@[simp]
theorem immersionCoordinate_apply (F : C2Immersion n (M := M) I) (i : Fin n) (p : M) :
    immersionCoordinate F i p = F.toFun p i :=
  rfl

/-- Every ambient coordinate of a C² immersion is genuinely C². -/
theorem immersionCoordinate_contMDiff_two (F : C2Immersion n (M := M) I) (i : Fin n) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (immersionCoordinate F i) :=
  (ambientCoordinate i).contMDiff.comp F.contMDiff_two

/-- The differential of an immersion coordinate is the ambient projection composed with the
differential of the immersion. -/
theorem mfderiv_immersionCoordinate (F : C2Immersion n (M := M) I) (i : Fin n) (p : M) :
    mfderiv I 𝓘(ℝ, ℝ) (immersionCoordinate F i) p =
      (ambientCoordinate i).comp (mfderiv I 𝓘(ℝ, (AmbientN n)) F.toFun p) := by
  have hproj : MDifferentiableAt 𝓘(ℝ, (AmbientN n)) 𝓘(ℝ, ℝ)
      (ambientCoordinate i : (AmbientN n) → ℝ) (F.toFun p) :=
    (ambientCoordinate i).differentiableAt.mdifferentiableAt
  have hF : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) F.toFun p :=
    F.contMDiff_two.mdifferentiableAt (by norm_num)
  rw [immersionCoordinate, mfderiv_comp p hproj hF]
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- Pointwise form of the coordinate differential chain rule. -/
theorem mfderiv_immersionCoordinate_apply (F : C2Immersion n (M := M) I) (i : Fin n) (p : M)
    (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ, ℝ) (immersionCoordinate F i) p v =
      ambientCoordinate i (mfderiv I 𝓘(ℝ, (AmbientN n)) F.toFun p v) := by
  rw [mfderiv_immersionCoordinate]
  rfl

/-- The ambient scalar coordinate functions reconstruct the immersion pointwise. -/
theorem reconstruction (F : C2Immersion n (M := M) I) (p : M) :
    F.toFun p = (EuclideanSpace.equiv (Fin n) ℝ).symm
      (fun i ↦ immersionCoordinate F i p) := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  funext i
  simp [immersionCoordinate]

end C2Immersion

end SteklovLean.HigherCodimensionImmersionCoordinates

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinates.C2Immersion.immersionCoordinate_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinates.C2Immersion.immersionCoordinate_contMDiff_two

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinates.C2Immersion.mfderiv_immersionCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinates.C2Immersion.mfderiv_immersionCoordinate

/-- info: 'SteklovLean.HigherCodimensionImmersionCoordinates.C2Immersion.reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionCoordinates.C2Immersion.reconstruction

end AxiomCheck
