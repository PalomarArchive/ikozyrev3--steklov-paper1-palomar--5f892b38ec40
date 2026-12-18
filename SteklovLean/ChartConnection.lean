module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ChartDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

@[expose] public section

/-!
# A chart-local tangent connection

The coordinate derivative of a tangent section in one fixed tangent-bundle trivialization is a
covariant derivative on that chart.  The derivative itself is taken in the model space `E`; only
after the Fréchet derivative is formed is its value transported back by the inverse fibre
trivialization.

## Limitations

This file constructs a connection only on a single chart source and proves its algebraic
connection laws and its C^n regularity under a C^(n+2) manifold hypothesis. It does not prove regularity of the metric or torsion corrections, form the
locally finite global sum, remove torsion, construct the Levi--Civita connection, or define the
paper's Hessian or `W^{2,2}` norm.
-/

open Bundle Set
open scoped Classical Manifold Topology

noncomputable section

namespace SteklovLean.ChartConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]

/-- Fibre coordinates of a tangent section in the tangent-bundle trivialization based at `x₀`. -/
def trivializationCoords (x₀ : M) (σ : (p : M) → TangentSpace I p) (p : M) : E :=
  ((trivializationAt E (TangentSpace I (M := M)) x₀) ⟨p, σ p⟩).2

/-- On its chart source, the tangent-trivialization coordinate of a section is exactly the
manifold derivative of the extended chart applied to that section. -/
theorem trivializationCoords_eq_mfderiv_extChartAt (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    trivializationCoords I x₀ σ p = mfderiv% (extChartAt I x₀) p (σ p) := by
  simp only [trivializationCoords]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt E (TangentSpace I (M := M)) x₀) hp]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp]
  rfl

/-- The fixed-trivialization coordinate field agrees with Mathlib's pullback coordinate field
through the inverse extended chart. -/
theorem trivializationCoords_eq_mpullbackWithin_extChartAt_symm (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    trivializationCoords I x₀ σ p =
      VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I)
        (extChartAt I x₀ p) := by
  have hp' : p ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hinv :
      (mfderiv[range I] (extChartAt I x₀).symm (extChartAt I x₀ p)).inverse =
        mfderiv% (extChartAt I x₀) p := by
    apply ContinuousLinearMap.inverse_eq
    · convert!
      mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (x := x₀) hp'
    · convert!
      mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I) (x := x₀) hp'
  rw [trivializationCoords_eq_mfderiv_extChartAt I x₀ p σ hp,
    VectorField.mpullbackWithin_apply, hinv, (extChartAt I x₀).left_inv hp']

/-- On the target of a fixed extended chart, its pullback coordinate vector field is literally
the fixed-trivialization coordinate section composed with the chart inverse. -/
theorem trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin (x₀ : M)
    (σ : (q : M) → TangentSpace I q) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    trivializationCoords I x₀ σ ((extChartAt I x₀).symm y) =
      VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I) y := by
  have hp : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I x₀]
    exact (extChartAt I x₀).map_target hy
  rw [trivializationCoords_eq_mpullbackWithin_extChartAt_symm I x₀
    ((extChartAt I x₀).symm y) σ hp, (extChartAt I x₀).right_inv hy]

private theorem trivializationCoords_comp_extChartAt_symm_eventually (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I x₀).symm y))
      =ᶠ[𝓝[(range I : Set E)] (extChartAt I x₀ p)]
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin' (I := I) (x := x₀)
    (by rwa [extChartAt_source I x₀])] with y hy
  exact trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin I x₀ σ hy

/-- The derivative of fixed-trivialization coordinates in their own chart agrees with the
derivative of Mathlib's pullback coordinate vector field. -/
theorem fderivWithin_trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin
    (x₀ p : M) (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    fderivWithin ℝ
      (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I x₀).symm y))
      (range I) (extChartAt I x₀ p) =
    fderivWithin ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I))
      (range I) (extChartAt I x₀ p) :=
  (trivializationCoords_comp_extChartAt_symm_eventually I x₀ p σ hp).fderivWithin_eq_of_mem
    (mem_range_self _)

private theorem trivializationCoords_mfderiv_extChartAt_eventually (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
      =ᶠ[𝓝[(range I : Set E)] (extChartAt I p p)]
  (fun y : E ↦ mfderiv% (extChartAt I x₀) ((extChartAt I p).symm y)
      (σ ((extChartAt I p).symm y))) := by
  filter_upwards [(continuousAt_extChartAt_symm p).continuousWithinAt.preimage_mem_nhdsWithin
    ((chartAt H x₀).open_source.mem_nhds (by rwa [extChartAt_to_inv p]))] with y hy
  exact trivializationCoords_eq_mfderiv_extChartAt I x₀ ((extChartAt I p).symm y) σ hy

/-- The coordinate derivative in the fixed tangent trivialization at `x₀`, transported back to the
fibre at the evaluation point.  Its value is set to zero off the chart source; its connection law
is asserted only on that source. -/
def flatOnTrivialization (x₀ : M) (σ : (p : M) → TangentSpace I p) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  if _hp : p ∈ (chartAt H x₀).source then
    (Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p).comp
      (fderivWithin ℝ
        (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I : Set E) (extChartAt I p p))
  else 0

/-- The chart-flat derivative differentiates the `mfderiv` pushforward of the section; this is
the form compatible with Mathlib's pullback/Lie-bracket invariance theorem. -/
theorem flatOnTrivialization_apply_eq_fderiv_pushforward (x₀ p : M)
    (σ X : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    flatOnTrivialization I x₀ σ p (X p) =
      Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
        (fderivWithin ℝ
          (fun y : E ↦ mfderiv% (extChartAt I x₀) ((extChartAt I p).symm y)
            (σ ((extChartAt I p).symm y)))
          (range I : Set E) (extChartAt I p p) (X p)) := by
  rw [flatOnTrivialization, dite_eq_left hp]
  have hderiv :
      fderivWithin ℝ (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I : Set E) (extChartAt I p p) =
      fderivWithin ℝ
        (fun y : E ↦ mfderiv% (extChartAt I x₀) ((extChartAt I p).symm y)
          (σ ((extChartAt I p).symm y)))
        (range I : Set E) (extChartAt I p p) :=
    (trivializationCoords_mfderiv_extChartAt_eventually I x₀ p σ hp).fderivWithin_eq_of_mem
      (mem_range_self _)
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (fderivWithin ℝ (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I : Set E) (extChartAt I p p) (X p)) = _
  rw [hderiv]

/-- A differentiable tangent section has differentiable fibre coordinates wherever the fixed
trivialization is valid. -/
theorem trivializationCoords_mdifferentiableAt (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hσ : MDiffAt (T% σ) p)
    (hp : p ∈ (chartAt H x₀).source) :
    MDifferentiableAt I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) p := by
  let e := trivializationAt E (TangentSpace I (M := M)) x₀
  exact (e.mdifferentiableAt_section_iff I σ hp).mp hσ

/-- The recentered coordinate representative of a differentiable tangent section is
Fréchet-differentiable within the model-with-corners range. -/
theorem coord_differentiableWithinAt (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hσ : MDiffAt (T% σ) p)
    (hp : p ∈ (chartAt H x₀).source) :
    DifferentiableWithinAt ℝ
      (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) := by
  have h := MDifferentiableAt.differentiableWithinAt_writtenInExtChartAt
    (trivializationCoords_mdifferentiableAt I x₀ p σ hσ hp)
  convert h using 1
  ext y
  simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]

/-- On the chart source, the local connection is the manifold derivative of the fixed
trivialization coordinate section, transported back to the tangent fibre. -/
theorem flatOnTrivialization_apply_eq_symmL_mfderiv (x₀ p : M)
    (σ X : (q : M) → TangentSpace I q) (hσ : MDiffAt (T% σ) p)
    (hp : p ∈ (chartAt H x₀).source) :
    flatOnTrivialization I x₀ σ p (X p) =
      Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
        (mfderiv I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) p (X p)) := by
  rw [flatOnTrivialization, dite_eq_left hp]
  have hcoord := trivializationCoords_mdifferentiableAt I x₀ p σ hσ hp
  have hflat :
      fderivWithin ℝ (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) (X p) =
      mfderiv I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) p (X p) := by
    have hmfderiv :=
      (hcoord.mdifferentiableWithinAt (s := (chartAt H x₀).source) |>.mdifferentiableAt
        ((chartAt H x₀).open_source.mem_nhds hp)).mfderiv
    rw [hmfderiv]
    rfl
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (fderivWithin ℝ (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) (X p)) = _
  rw [hflat]

/-- The chart-local connection differentiates Mathlib's pullback coordinate field in the fixed
extended chart, with the direction written in that chart's tangent coordinates. -/
theorem flatOnTrivialization_apply_eq_symmL_fderivWithin_mpullback (x₀ p : M)
    (σ X : (q : M) → TangentSpace I q) (hσ : MDiffAt (T% σ) p)
    (hp : p ∈ (chartAt H x₀).source) :
    flatOnTrivialization I x₀ σ p (X p) =
      Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
        (fderivWithin ℝ
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I))
          (range I) (extChartAt I x₀ p) (trivializationCoords I x₀ X p)) := by
  rw [flatOnTrivialization_apply_eq_symmL_mfderiv I x₀ p σ X hσ hp]
  congr 1
  rw [← fderivWithin_trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin
    I x₀ p σ hp]
  have hp' : p ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hy : extChartAt I x₀ p ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source hp'
  let e := trivializationAt E (TangentSpace I (M := M)) x₀
  have hcoord : MDiffAt (trivializationCoords I x₀ σ) p :=
    (e.mdifferentiableAt_section_iff I σ hp).mp hσ
  have hcoord' : MDiffAt (trivializationCoords I x₀ σ)
      ((extChartAt I x₀).symm (extChartAt I x₀ p)) := by
    rw [(extChartAt I x₀).left_inv hp']
    exact hcoord
  have hcomp := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, E)) (I' := I)
    (f := (extChartAt I x₀).symm) (g := trivializationCoords I x₀ σ)
    (x := extChartAt I x₀ p) hcoord' (mdifferentiableWithinAt_extChartAt_symm hy)
    (I.uniqueMDiffOn _ (mem_range_self _))
  have happly := congrArg (fun L ↦ L (mfderiv% (extChartAt I x₀) p (X p))) hcomp
  rw [mfderivWithin_eq_fderivWithin, (extChartAt I x₀).left_inv hp'] at happly
  have hcancel := congrArg (fun L ↦ L (X p))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (x := x₀) hp')
  simp only [ContinuousLinearMap.comp_apply] at hcancel
  change
    fderivWithin ℝ (trivializationCoords I x₀ σ ∘ (extChartAt I x₀).symm)
        (range I) (extChartAt I x₀ p) (mfderiv% (extChartAt I x₀) p (X p)) =
      mfderiv I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) p
        (mfderiv[range I] (extChartAt I x₀).symm (extChartAt I x₀ p)
          (mfderiv% (extChartAt I x₀) p (X p))) at happly
  rw [hcancel] at happly
  rw [trivializationCoords_eq_mfderiv_extChartAt I x₀ p X hp]
  exact happly.symm

set_option linter.style.haveILetI false in
/-- At the centre of its own extended chart, the local flat connection is torsion-free. This uses
Mathlib's pullback invariance of the Lie bracket and therefore retains its `CompleteSpace E`
hypothesis; it does not compare the connection based at an arbitrary fixed chart `x₀` with the
bracket based at `p`. -/
theorem flatOnTrivialization_torsion_eq_zero_self [CompleteSpace E] (p : M)
    (X Y : (q : M) → TangentSpace I q)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    flatOnTrivialization I p Y p (X p) - flatOnTrivialization I p X p (Y p) =
      VectorField.mlieBracket I X Y p := by
  have hp : p ∈ (chartAt H p).source := by simp
  letI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  let U := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm X (range I)
  let V := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm Y (range I)
  have hbracket :
      trivializationCoords I p (VectorField.mlieBracket I X Y) p =
        VectorField.lieBracketWithin ℝ U V (range I) (extChartAt I p p) := by
    have hp' : p ∈ (extChartAt I p).source := by rwa [extChartAt_source]
    rw [trivializationCoords_eq_mpullbackWithin_extChartAt_symm I p p
      (VectorField.mlieBracket I X Y) hp]
    rw [← VectorField.mlieBracketWithin_univ]
    rw [VectorField.mpullbackWithin_mlieBracketWithin
      (I := 𝓘(ℝ, E)) (I' := I) (f := (extChartAt I p).symm) (V := X) (W := Y)
      (s := range I) (t := Set.univ)
      (by simpa only [mdifferentiableWithinAt_univ, (extChartAt I p).left_inv hp'] using hX)
      (by simpa only [mdifferentiableWithinAt_univ, (extChartAt I p).left_inv hp'] using hY)
      (I.uniqueMDiffOn) (contMDiffWithinAt_extChartAt_symm_range_self (n := 2) p)
      (mem_range_self _) (by norm_num) (by simp)
      (I.range_subset_closure_interior (mem_range_self _))]
    set_option backward.isDefEq.respectTransparency false in
    simpa only [U, V] using congrFun
      (VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := E)
        (V := U) (W := V) (s := range I)) (extChartAt I p p)
  rw [flatOnTrivialization_apply_eq_symmL_fderivWithin_mpullback I p p Y X hY hp,
    flatOnTrivialization_apply_eq_symmL_fderivWithin_mpullback I p p X Y hX hp]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
      (fderivWithin ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm Y
          (range I)) (range I) (extChartAt I p p) (trivializationCoords I p X p)) -
    Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
      (fderivWithin ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm X
          (range I)) (range I) (extChartAt I p p) (trivializationCoords I p Y p)) = _
  rw [trivializationCoords_eq_mpullbackWithin_extChartAt_symm I p p X hp,
    trivializationCoords_eq_mpullbackWithin_extChartAt_symm I p p Y hp]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
      (fderivWithin ℝ V (range I) (extChartAt I p p) (U (extChartAt I p p))) -
    Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
      (fderivWithin ℝ U (range I) (extChartAt I p p) (V (extChartAt I p p))) = _
  rw [← map_sub]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
      (VectorField.lieBracketWithin ℝ U V (range I) (extChartAt I p p)) = _
  rw [← hbracket]
  simp only [trivializationCoords]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
    ((trivializationAt E (TangentSpace I (M := M)) p
      ⟨p, VectorField.mlieBracket I X Y p⟩).2) = _
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp]
  exact Trivialization.symmL_continuousLinearMapAt _ hp _

set_option linter.style.haveILetI false in
/-- On the source of any fixed extended chart, the chart-local flat connection is torsion-free.
The use of Mathlib's pullback invariance of the Lie bracket retains its explicit
`CompleteSpace E` hypothesis. -/
theorem flatOnTrivialization_torsion_eq_zero [CompleteSpace E] (x₀ p : M)
    (X Y : (q : M) → TangentSpace I q)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p)
    (hp : p ∈ (chartAt H x₀).source) :
    flatOnTrivialization I x₀ Y p (X p) - flatOnTrivialization I x₀ X p (Y p) =
      VectorField.mlieBracket I X Y p := by
  letI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  let U := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X (range I)
  let V := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm Y (range I)
  have hbracket :
      trivializationCoords I x₀ (VectorField.mlieBracket I X Y) p =
        VectorField.lieBracketWithin ℝ U V (range I) (extChartAt I x₀ p) := by
    have hp' : p ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    rw [trivializationCoords_eq_mpullbackWithin_extChartAt_symm I x₀ p
      (VectorField.mlieBracket I X Y) hp]
    rw [← VectorField.mlieBracketWithin_univ]
    rw [VectorField.mpullbackWithin_mlieBracketWithin
      (I := 𝓘(ℝ, E)) (I' := I) (f := (extChartAt I x₀).symm) (V := X) (W := Y)
      (s := range I) (t := Set.univ)
      (by simpa only [mdifferentiableWithinAt_univ, (extChartAt I x₀).left_inv hp'] using hX)
      (by simpa only [mdifferentiableWithinAt_univ, (extChartAt I x₀).left_inv hp'] using hY)
      (I.uniqueMDiffOn) (contMDiffWithinAt_extChartAt_symm_range (n := 2) x₀
        ((extChartAt I x₀).map_source hp'))
      (mem_range_self _) (by norm_num) (by simp)
      (I.range_subset_closure_interior (mem_range_self _))]
    set_option backward.isDefEq.respectTransparency false in
    simpa only [U, V] using congrFun
      (VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := E)
        (V := U) (W := V) (s := range I)) (extChartAt I x₀ p)
  rw [flatOnTrivialization_apply_eq_symmL_fderivWithin_mpullback I x₀ p Y X hY hp,
    flatOnTrivialization_apply_eq_symmL_fderivWithin_mpullback I x₀ p X Y hX hp]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (fderivWithin ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm Y
          (range I)) (range I) (extChartAt I x₀ p) (trivializationCoords I x₀ X p)) -
    Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (fderivWithin ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm X
          (range I)) (range I) (extChartAt I x₀ p) (trivializationCoords I x₀ Y p)) = _
  rw [trivializationCoords_eq_mpullbackWithin_extChartAt_symm I x₀ p X hp,
    trivializationCoords_eq_mpullbackWithin_extChartAt_symm I x₀ p Y hp]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (fderivWithin ℝ V (range I) (extChartAt I x₀ p) (U (extChartAt I x₀ p))) -
    Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (fderivWithin ℝ U (range I) (extChartAt I x₀ p) (V (extChartAt I x₀ p))) = _
  rw [← map_sub]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (VectorField.lieBracketWithin ℝ U V (range I) (extChartAt I x₀ p)) = _
  rw [← hbracket]
  simp only [trivializationCoords]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
    ((trivializationAt E (TangentSpace I (M := M)) x₀
      ⟨p, VectorField.mlieBracket I X Y p⟩).2) = _
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp]
  exact Trivialization.symmL_continuousLinearMapAt _ hp _

private theorem trivializationCoords_add (x₀ p : M)
    (σ σ' : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    trivializationCoords I x₀ (σ + σ') p =
      trivializationCoords I x₀ σ p + trivializationCoords I x₀ σ' p := by
  simp only [trivializationCoords]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp,
    ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp,
    ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp]
  exact map_add _ _ _

private theorem trivializationCoords_smul (x₀ p : M) (g : M → ℝ)
    (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    trivializationCoords I x₀ (g • σ) p =
      g p • trivializationCoords I x₀ σ p := by
  simp only [trivializationCoords]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp,
    ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp]
  exact map_smul _ _ _

private theorem symmL_trivializationCoords (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (trivializationCoords I x₀ σ p) = σ p := by
  simp only [trivializationCoords]
  have hbase : p ∈ (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet := by
    change p ∈ (chartAt H x₀).source
    exact hp
  calc
    _ = Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
        (Trivialization.continuousLinearMapAt ℝ
          (trivializationAt E (TangentSpace I (M := M)) x₀) p (σ p)) := by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hbase]
    _ = σ p := Trivialization.symmL_continuousLinearMapAt _ hbase _

private theorem trivializationCoords_add_eventually (x₀ p : M)
    (σ σ' : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    (fun y : E ↦ trivializationCoords I x₀ (σ + σ') ((extChartAt I p).symm y))
      =ᶠ[𝓝[(range I : Set E)] (extChartAt I p p)]
    (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y) +
      trivializationCoords I x₀ σ' ((extChartAt I p).symm y)) := by
  filter_upwards [(continuousAt_extChartAt_symm p).continuousWithinAt.preimage_mem_nhdsWithin
    ((trivializationAt E (TangentSpace I (M := M)) x₀).open_baseSet.mem_nhds (by
      rw [extChartAt_to_inv p]
      exact hp))] with y hy
  exact trivializationCoords_add I x₀ _ σ σ' hy

private theorem flatOnTrivialization_add (x₀ : M)
    {σ σ' : (p : M) → TangentSpace I p} {p : M}
    (hσ : MDiffAt (T% σ) p) (hσ' : MDiffAt (T% σ') p)
    (hp : p ∈ (chartAt H x₀).source) :
    flatOnTrivialization I x₀ (σ + σ') p =
      flatOnTrivialization I x₀ σ p + flatOnTrivialization I x₀ σ' p := by
  rw [flatOnTrivialization, dite_eq_left hp, flatOnTrivialization, dite_eq_left hp,
    flatOnTrivialization, dite_eq_left hp]
  have hderiv :
      fderivWithin ℝ
        (fun y : E ↦ trivializationCoords I x₀ (σ + σ') ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) =
      fderivWithin ℝ
        (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y) +
          trivializationCoords I x₀ σ' ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) :=
    (trivializationCoords_add_eventually I x₀ p σ σ' hp).fderivWithin_eq_of_mem
      (mem_range_self _)
  change
    (Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p).comp
        (fderivWithin ℝ
          (fun y : E ↦ trivializationCoords I x₀ (σ + σ') ((extChartAt I p).symm y))
          (range I) (extChartAt I p p)) =
      (Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p).comp
          (fderivWithin ℝ
            (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
            (range I) (extChartAt I p p)) +
        (Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p).comp
          (fderivWithin ℝ
            (fun y : E ↦ trivializationCoords I x₀ σ' ((extChartAt I p).symm y))
            (range I) (extChartAt I p p))
  rw [hderiv]
  change
    (Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p).comp
        (fderivWithin ℝ
          ((fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y)) +
            (fun y : E ↦ trivializationCoords I x₀ σ' ((extChartAt I p).symm y)))
          (range I) (extChartAt I p p)) =
      (Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p).comp
          (fderivWithin ℝ
            (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
            (range I) (extChartAt I p p)) +
        (Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p).comp
          (fderivWithin ℝ
            (fun y : E ↦ trivializationCoords I x₀ σ' ((extChartAt I p).symm y))
            (range I) (extChartAt I p p))
  have hadd :
      fderivWithin ℝ
        ((fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y)) +
          (fun y : E ↦ trivializationCoords I x₀ σ' ((extChartAt I p).symm y)))
        (range I) (extChartAt I p p) =
      fderivWithin ℝ
        (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) +
      fderivWithin ℝ
        (fun y : E ↦ trivializationCoords I x₀ σ' ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) := by
    apply fderivWithin_add (I.uniqueDiffOn _ (mem_range_self _))
      (coord_differentiableWithinAt I x₀ p σ hσ hp)
      (coord_differentiableWithinAt I x₀ p σ' hσ' hp)
  calc
    _ = (Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p).comp
        (fderivWithin ℝ
          (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
          (range I) (extChartAt I p p) +
        fderivWithin ℝ
          (fun y : E ↦ trivializationCoords I x₀ σ' ((extChartAt I p).symm y))
          (range I) (extChartAt I p p)) :=
      congrArg _ hadd
    _ = _ := ContinuousLinearMap.comp_add _ _ _

private theorem trivializationCoords_smul_eventually (x₀ p : M) (g : M → ℝ)
    (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    (fun y : E ↦ trivializationCoords I x₀ (g • σ) ((extChartAt I p).symm y))
      =ᶠ[𝓝[range I] (extChartAt I p p)]
    (fun y : E ↦ g ((extChartAt I p).symm y) •
      trivializationCoords I x₀ σ ((extChartAt I p).symm y)) := by
  filter_upwards [(continuousAt_extChartAt_symm p).continuousWithinAt.preimage_mem_nhdsWithin
    ((trivializationAt E (TangentSpace I (M := M)) x₀).open_baseSet.mem_nhds (by
      rw [extChartAt_to_inv p]
      exact hp))] with y hy
  exact trivializationCoords_smul I x₀ _ g σ hy

omit [IsManifold I 2 M] in
private theorem scalarCoords_differentiableWithinAt (p : M) (g : M → ℝ)
    (hg : MDiffAt g p) :
    DifferentiableWithinAt ℝ (fun y : E ↦ g ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) := by
  have hfun : writtenInExtChartAt I 𝓘(ℝ, ℝ) p g =
      (fun y : E ↦ g ((extChartAt I p).symm y)) := by
    funext y
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  rw [← hfun]
  exact hg.differentiableWithinAt_writtenInExtChartAt

private theorem flatOnTrivialization_leibniz (x₀ : M)
    {σ : (p : M) → TangentSpace I p} {g : M → ℝ} {p : M}
    (hσ : MDiffAt (T% σ) p) (hg : MDiffAt g p)
    (hp : p ∈ (chartAt H x₀).source) :
    flatOnTrivialization I x₀ (g • σ) p =
      g p • flatOnTrivialization I x₀ σ p + (d% g p).smulRight (σ p) := by
  rw [flatOnTrivialization, dite_eq_left hp, flatOnTrivialization, dite_eq_left hp]
  ext v
  let vE : E := v
  change Trivialization.symmL ℝ
      (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (fderivWithin ℝ
        (fun y : E ↦ trivializationCoords I x₀ (g • σ) ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) vE) =
    g p • Trivialization.symmL ℝ
      (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (fderivWithin ℝ
        (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) vE) +
      mvfderiv I g p v • σ p
  have hevent :
      fderivWithin ℝ
        (fun y : E ↦ trivializationCoords I x₀ (g • σ) ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) =
      fderivWithin ℝ
        (fun y : E ↦ g ((extChartAt I p).symm y) •
          trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) :=
    (trivializationCoords_smul_eventually I x₀ p g σ hp).fderivWithin_eq_of_mem
      (mem_range_self _)
  have hprod :
      fderivWithin ℝ
        (fun y : E ↦ g ((extChartAt I p).symm y) •
          trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) =
      g p • fderivWithin ℝ
        (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) +
      (fderivWithin ℝ (fun y : E ↦ g ((extChartAt I p).symm y))
        (range I) (extChartAt I p p)).smulRight (trivializationCoords I x₀ σ p) := by
    have h := fderivWithin_smul (I.uniqueDiffOn _ (mem_range_self _))
      (scalarCoords_differentiableWithinAt I p g hg)
      (coord_differentiableWithinAt I x₀ p σ hσ hp)
    have hfun :
        (fun y : E ↦ g ((extChartAt I p).symm y) •
          trivializationCoords I x₀ σ ((extChartAt I p).symm y)) =
        ((fun y : E ↦ g ((extChartAt I p).symm y)) •
          (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))) := by
      funext y
      rfl
    rw [hfun]
    simpa [extChartAt_to_inv] using h
  rw [hevent]
  calc
    _ = Trivialization.symmL ℝ
        (trivializationAt E (TangentSpace I (M := M)) x₀) p
        ((g p • fderivWithin ℝ
          (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
          (range I) (extChartAt I p p) +
        (fderivWithin ℝ (fun y : E ↦ g ((extChartAt I p).symm y))
          (range I) (extChartAt I p p)).smulRight (trivializationCoords I x₀ σ p)) vE) :=
      congrArg (fun L : E →L[ℝ] E ↦
        Trivialization.symmL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x₀) p (L vE)) hprod
    _ = g p • Trivialization.symmL ℝ
        (trivializationAt E (TangentSpace I (M := M)) x₀) p
        (fderivWithin ℝ
          (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
          (range I) (extChartAt I p p) vE) +
      fderivWithin ℝ (fun y : E ↦ g ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) vE •
        Trivialization.symmL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x₀) p
          (trivializationCoords I x₀ σ p) := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    _ = _ := by
      rw [symmL_trivializationCoords I x₀ p σ hp]
      congr 1
      apply congrArg (fun z ↦ z • σ p)
      change fderivWithin ℝ (g ∘ (extChartAt I p).symm)
        (range I) (extChartAt I p p) vE = mvfderiv I g p v
      simpa [vE] using
        (SteklovLean.ChartDeriv.mvfderiv_eq_fderivWithin I hg v).symm

/-- The coordinate derivative in a fixed tangent trivialization satisfies the connection laws on
that chart source.

This is not yet a global connection and carries no regularity, metric-compatibility, torsion-free,
Levi--Civita, Hessian, or weighted-Sobolev conclusion. -/
theorem flatOnTrivialization_isCovariantDerivativeOn (x₀ : M) :
    IsCovariantDerivativeOn E (flatOnTrivialization I x₀) (chartAt H x₀).source where
  add hσ hσ' hp := flatOnTrivialization_add I x₀ hσ hσ' hp
  leibniz hσ hg hp := flatOnTrivialization_leibniz I x₀ hσ hg hp

set_option backward.isDefEq.respectTransparency false in
theorem flatOnTrivialization_contMDiffCovariantDerivativeOn_zero (x₀ : M) :
    ContMDiffCovariantDerivativeOn E 0 (flatOnTrivialization I x₀) (chartAt H x₀).source := by
  constructor
  intro σ hσ
  rw [← TangentBundle.trivializationAt_baseSet (I := I) x₀, ← inter_self
    (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet,
    ← hom_trivializationAt_baseSet (σ := RingHom.id ℝ)]
  rw [(trivializationAt (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x₀).contMDiffOn_section_baseSet_iff]
  intro p hp
  rw [hom_trivializationAt_baseSet (σ := RingHom.id ℝ), TangentBundle.trivializationAt_baseSet,
    inter_self] at hp ⊢
  have hcoord : ContMDiffWithinAt I 𝓘(ℝ, E) 1 (trivializationCoords I x₀ σ)
      (chartAt H x₀).source p := by
    exact ((trivializationAt E (TangentSpace I (M := M)) x₀).contMDiffWithinAt_section
      (chartAt H x₀).source hp).mp (by simpa using hσ p hp)
  have hderiv := hcoord.mfderivWithin_const (m := 0) (by norm_num) hp
    (chartAt H x₀).open_source.uniqueMDiffOn
  have htrans : ContMDiffWithinAt I 𝓘(ℝ, E →L[ℝ] E) 0
      (fun q ↦ (tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q)
      (chartAt H x₀).source p := by
    have hchange : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) 0
        (fun q ↦ (Trivialization.coordChangeL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x₀)
          (trivializationAt E (TangentSpace I (M := M)) p) q : E →L[ℝ] E)) p :=
      (contMDiffAt_coordChangeL (n := 0)
      (e := trivializationAt E (TangentSpace I (M := M)) x₀)
      (e' := trivializationAt E (TangentSpace I (M := M)) p) hp (by simp)).of_le (by norm_num)
    apply hchange.contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))] with q hq hqp
    ext v
    symm
    calc
      (Trivialization.coordChangeL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x₀)
          (trivializationAt E (TangentSpace I (M := M)) p) q : E →L[ℝ] E) v =
          ((trivializationAt E (TangentSpace I (M := M)) p)
            ⟨q, (trivializationAt E (TangentSpace I (M := M)) x₀).symm q v⟩).2 :=
        Trivialization.coordChangeL_apply
          (trivializationAt E (TangentSpace I (M := M)) x₀)
          (trivializationAt E (TangentSpace I (M := M)) p) ⟨hq, hqp⟩ v
      _ = (trivializationAt E (TangentSpace I (M := M)) p).continuousLinearMapAt ℝ q
          ((trivializationAt E (TangentSpace I (M := M)) x₀).symmL ℝ q v) := by
        rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ
          (trivializationAt E (TangentSpace I (M := M)) p) hqp]
        rw [Trivialization.symmL_apply
          (trivializationAt E (TangentSpace I (M := M)) x₀) hq]
      _ = (tangentBundleCore I M).coordChange (achart H q) (achart H p) q
          ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q v) := by
        rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hqp,
          TangentBundle.symmL_trivializationAt_eq_core hq]
        rfl
      _ = (tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q v :=
        (tangentBundleCore I M).coordChange_comp (achart H x₀) (achart H q)
          (achart H p) q (by
            simp only [tangentBundleCore_baseSet, coe_achart]
            exact ⟨⟨hq, by simp⟩, hqp⟩) v
  have hderiv' : ContMDiffWithinAt I 𝓘(ℝ, E →L[ℝ] E) 0
      (fun q ↦ (inTangentCoordinates I 𝓘(ℝ, E) id (trivializationCoords I x₀ σ)
        (mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ)) p q).comp
          ((tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q))
      (chartAt H x₀).source p :=
    hderiv.clm_comp htrans
  apply hderiv'.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))]
    with q hq hqp
  rw [hom_trivializationAt_apply (RingHom.id ℝ)]
  simp only [flatOnTrivialization, dite_eq_left hq]
  have hcoordq : ContMDiffWithinAt I 𝓘(ℝ, E) 1 (trivializationCoords I x₀ σ)
      (chartAt H x₀).source q := by
    exact ((trivializationAt E (TangentSpace I (M := M)) x₀).contMDiffWithinAt_section
      (chartAt H x₀).source hq).mp (by simpa using hσ q hq)
  have hflat :
      fderivWithin ℝ (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I q).symm y))
        (range I) (extChartAt I q q) = mfderiv I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) q := by
    have hd := (hcoordq.mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt
        ((chartAt H x₀).open_source.mem_nhds hq)).mfderiv
    rw [hd]
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    <;> rfl
  erw [hflat]
  rw [← mfderivWithin_of_isOpen (chartAt H x₀).open_source hq]
  rw [ContinuousLinearMap.inCoordinates_eq hq hq]
  rw [inTangentCoordinates_eq_mfderiv_comp (f := id) (g := trivializationCoords I x₀ σ)
    (ϕ := mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ)) hqp]
  ·
    rw [Trivialization.coe_continuousLinearEquivAt_eq' (R := ℝ)
      (trivializationAt E (TangentSpace I (M := M)) x₀) hq]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq,
      TangentBundle.symmL_trivializationAt_eq_core hq]
    rw [Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ)
      (trivializationAt E (TangentSpace I (M := M)) x₀) hq]
    rw [TangentBundle.symmL_trivializationAt_eq_core hq]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_eq_fderiv,
      fderiv_id]
    have hsymm : mfderiv[range I] (extChartAt I p).symm (extChartAt I p q) =
        (trivializationAt E (TangentSpace I (M := M)) p).symmL ℝ q := by
      exact (TangentBundle.symmL_trivializationAt hqp).symm
    simp only [id_eq]
    rw [hsymm, TangentBundle.symmL_trivializationAt_eq_core hqp]
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    have hmemCancel : q ∈ (tangentBundleCore I M).baseSet (achart H x₀) ∩
        (tangentBundleCore I M).baseSet (achart H q) ∩
          (tangentBundleCore I M).baseSet (achart H x₀) := by
      simp only [tangentBundleCore_baseSet, coe_achart]
      exact ⟨⟨hq, by simp⟩, hq⟩
    have hmemCompose : q ∈ (tangentBundleCore I M).baseSet (achart H x₀) ∩
        (tangentBundleCore I M).baseSet (achart H p) ∩
          (tangentBundleCore I M).baseSet (achart H q) := by
      simp only [tangentBundleCore_baseSet, coe_achart]
      exact ⟨⟨hq, hqp⟩, by simp⟩
    have hcancel (w : E) :
        (tangentBundleCore I M).coordChange (achart H q) (achart H x₀) q
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q w) = w := by
      calc
        _ = (tangentBundleCore I M).coordChange (achart H x₀) (achart H x₀) q w :=
          (tangentBundleCore I M).coordChange_comp (achart H x₀) (achart H q)
            (achart H x₀) q hmemCancel w
        _ = w := (tangentBundleCore I M).coordChange_self (achart H x₀) q
          (by simpa only [tangentBundleCore_baseSet, coe_achart]) w
    have hcompose (w : E) :
        (tangentBundleCore I M).coordChange (achart H p) (achart H q) q
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q w) =
          (tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q w :=
      (tangentBundleCore I M).coordChange_comp (achart H x₀) (achart H p)
        (achart H q) q hmemCompose w
    have hgoal :
        (tangentBundleCore I M).coordChange (achart H q) (achart H x₀) q
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q
              ((mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ) q)
                ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q v))) =
          ((ContinuousLinearMap.id ℝ E).comp
              ((mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ) q).comp
                ((tangentBundleCore I M).coordChange (achart H p) (achart H q) q)))
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q v) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [hcancel]
      exact congrArg
        (fun z : E ↦ (mfderiv[(chartAt H x₀).source]
          (trivializationCoords I x₀ σ) q) z) (hcompose v).symm
    rw [mvfderiv_eq_fderiv, fderiv_id]
    exact hgoal
  · simp


set_option backward.isDefEq.respectTransparency false in
theorem flatOnTrivialization_contMDiffCovariantDerivativeOn_one (x₀ : M) [IsManifold I 3 M] :
    ContMDiffCovariantDerivativeOn E 1 (flatOnTrivialization I x₀) (chartAt H x₀).source := by
  let _ : IsManifold I (2 + 1) M := by norm_num; infer_instance
  let _ : ContMDiffVectorBundle 2 E (TangentSpace I (M := M)) I :=
    TangentBundle.contMDiffVectorBundle
  constructor
  intro σ hσ
  rw [← TangentBundle.trivializationAt_baseSet (I := I) x₀, ← inter_self
    (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet,
    ← hom_trivializationAt_baseSet (σ := RingHom.id ℝ)]
  rw [(trivializationAt (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x₀).contMDiffOn_section_baseSet_iff]
  intro p hp
  rw [hom_trivializationAt_baseSet (σ := RingHom.id ℝ), TangentBundle.trivializationAt_baseSet,
    inter_self] at hp ⊢
  have hcoord : ContMDiffWithinAt I 𝓘(ℝ, E) 2 (trivializationCoords I x₀ σ)
      (chartAt H x₀).source p := by
    exact ((trivializationAt E (TangentSpace I (M := M)) x₀).contMDiffWithinAt_section
      (chartAt H x₀).source hp).mp (by convert hσ p hp using 1; norm_num)
  have hderiv := hcoord.mfderivWithin_const (m := 1) (by norm_num) hp
    (chartAt H x₀).open_source.uniqueMDiffOn
  have htrans : ContMDiffWithinAt I 𝓘(ℝ, E →L[ℝ] E) 1
      (fun q ↦ (tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q)
      (chartAt H x₀).source p := by
    have hchange : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) 1
        (fun q ↦ (Trivialization.coordChangeL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x₀)
          (trivializationAt E (TangentSpace I (M := M)) p) q : E →L[ℝ] E)) p :=
      (contMDiffAt_coordChangeL (n := 1)
      (e := trivializationAt E (TangentSpace I (M := M)) x₀)
      (e' := trivializationAt E (TangentSpace I (M := M)) p) hp (by simp)).of_le (by norm_num)
    apply hchange.contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))] with q hq hqp
    ext v
    symm
    calc
      (Trivialization.coordChangeL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x₀)
          (trivializationAt E (TangentSpace I (M := M)) p) q : E →L[ℝ] E) v =
          ((trivializationAt E (TangentSpace I (M := M)) p)
            ⟨q, (trivializationAt E (TangentSpace I (M := M)) x₀).symm q v⟩).2 :=
        Trivialization.coordChangeL_apply
          (trivializationAt E (TangentSpace I (M := M)) x₀)
          (trivializationAt E (TangentSpace I (M := M)) p) ⟨hq, hqp⟩ v
      _ = (trivializationAt E (TangentSpace I (M := M)) p).continuousLinearMapAt ℝ q
          ((trivializationAt E (TangentSpace I (M := M)) x₀).symmL ℝ q v) := by
        rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ
          (trivializationAt E (TangentSpace I (M := M)) p) hqp]
        rw [Trivialization.symmL_apply
          (trivializationAt E (TangentSpace I (M := M)) x₀) hq]
      _ = (tangentBundleCore I M).coordChange (achart H q) (achart H p) q
          ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q v) := by
        rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hqp,
          TangentBundle.symmL_trivializationAt_eq_core hq]
        rfl
      _ = (tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q v :=
        (tangentBundleCore I M).coordChange_comp (achart H x₀) (achart H q)
          (achart H p) q (by
            simp only [tangentBundleCore_baseSet, coe_achart]
            exact ⟨⟨hq, by simp⟩, hqp⟩) v
  have hderiv' : ContMDiffWithinAt I 𝓘(ℝ, E →L[ℝ] E) 1
      (fun q ↦ (inTangentCoordinates I 𝓘(ℝ, E) id (trivializationCoords I x₀ σ)
        (mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ)) p q).comp
          ((tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q))
      (chartAt H x₀).source p :=
    hderiv.clm_comp htrans
  apply hderiv'.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))]
    with q hq hqp
  rw [hom_trivializationAt_apply (RingHom.id ℝ)]
  simp only [flatOnTrivialization, dite_eq_left hq]
  have hcoordq : ContMDiffWithinAt I 𝓘(ℝ, E) 2 (trivializationCoords I x₀ σ)
      (chartAt H x₀).source q := by
    exact ((trivializationAt E (TangentSpace I (M := M)) x₀).contMDiffWithinAt_section
      (chartAt H x₀).source hq).mp (by convert hσ q hq using 1; norm_num)
  have hflat :
      fderivWithin ℝ (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I q).symm y))
        (range I) (extChartAt I q q) = mfderiv I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) q := by
    have hd := (hcoordq.mdifferentiableWithinAt two_ne_zero |>.mdifferentiableAt
        ((chartAt H x₀).open_source.mem_nhds hq)).mfderiv
    rw [hd]
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] <;> rfl
  erw [hflat]
  rw [← mfderivWithin_of_isOpen (chartAt H x₀).open_source hq]
  rw [ContinuousLinearMap.inCoordinates_eq hq hq]
  rw [inTangentCoordinates_eq_mfderiv_comp (f := id) (g := trivializationCoords I x₀ σ)
    (ϕ := mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ)) hqp]
  ·
    rw [Trivialization.coe_continuousLinearEquivAt_eq' (R := ℝ)
      (trivializationAt E (TangentSpace I (M := M)) x₀) hq]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq,
      TangentBundle.symmL_trivializationAt_eq_core hq]
    rw [Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ)
      (trivializationAt E (TangentSpace I (M := M)) x₀) hq]
    rw [TangentBundle.symmL_trivializationAt_eq_core hq]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_eq_fderiv,
      fderiv_id]
    have hsymm : mfderiv[range I] (extChartAt I p).symm (extChartAt I p q) =
        (trivializationAt E (TangentSpace I (M := M)) p).symmL ℝ q := by
      exact (TangentBundle.symmL_trivializationAt hqp).symm
    simp only [id_eq]
    rw [hsymm, TangentBundle.symmL_trivializationAt_eq_core hqp]
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    have hmemCancel : q ∈ (tangentBundleCore I M).baseSet (achart H x₀) ∩
        (tangentBundleCore I M).baseSet (achart H q) ∩
          (tangentBundleCore I M).baseSet (achart H x₀) := by
      simp only [tangentBundleCore_baseSet, coe_achart]
      exact ⟨⟨hq, by simp⟩, hq⟩
    have hmemCompose : q ∈ (tangentBundleCore I M).baseSet (achart H x₀) ∩
        (tangentBundleCore I M).baseSet (achart H p) ∩
          (tangentBundleCore I M).baseSet (achart H q) := by
      simp only [tangentBundleCore_baseSet, coe_achart]
      exact ⟨⟨hq, hqp⟩, by simp⟩
    have hcancel (w : E) :
        (tangentBundleCore I M).coordChange (achart H q) (achart H x₀) q
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q w) = w := by
      calc
        _ = (tangentBundleCore I M).coordChange (achart H x₀) (achart H x₀) q w :=
          (tangentBundleCore I M).coordChange_comp (achart H x₀) (achart H q)
            (achart H x₀) q hmemCancel w
        _ = w := (tangentBundleCore I M).coordChange_self (achart H x₀) q
          (by simpa only [tangentBundleCore_baseSet, coe_achart]) w
    have hcompose (w : E) :
        (tangentBundleCore I M).coordChange (achart H p) (achart H q) q
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q w) =
          (tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q w :=
      (tangentBundleCore I M).coordChange_comp (achart H x₀) (achart H p)
        (achart H q) q hmemCompose w
    have hgoal :
        (tangentBundleCore I M).coordChange (achart H q) (achart H x₀) q
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q
              ((mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ) q)
                ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q v))) =
          ((ContinuousLinearMap.id ℝ E).comp
              ((mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ) q).comp
                ((tangentBundleCore I M).coordChange (achart H p) (achart H q) q)))
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q v) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [hcancel]
      exact congrArg
        (fun z : E ↦ (mfderiv[(chartAt H x₀).source]
          (trivializationCoords I x₀ σ) q) z) (hcompose v).symm
    rw [mvfderiv_eq_fderiv, fderiv_id]
    exact hgoal
  · simp
set_option backward.isDefEq.respectTransparency false in
theorem flatOnTrivialization_contMDiffCovariantDerivativeOn (n : WithTop ℕ∞) [IsManifold I (n + 2) M] (x₀ : M) :
    ContMDiffCovariantDerivativeOn E n (flatOnTrivialization I x₀) (chartAt H x₀).source := by
  let _ : IsManifold I ((n + 1) + 1) M := by
    simpa only [add_assoc, one_add_one_eq_two] using (inferInstance : IsManifold I (n + 2) M)
  let _ : ContMDiffVectorBundle (n + 1) E (TangentSpace I (M := M)) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle n E (TangentSpace I (M := M)) I :=
    ContMDiffVectorBundle.of_le (m := n) (n := n + 1) (le_add_of_nonneg_right bot_le)
  constructor
  intro σ hσ
  rw [← TangentBundle.trivializationAt_baseSet (I := I) x₀, ← inter_self
    (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet,
    ← hom_trivializationAt_baseSet (σ := RingHom.id ℝ)]
  rw [(trivializationAt (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x₀).contMDiffOn_section_baseSet_iff]
  intro p hp
  rw [hom_trivializationAt_baseSet (σ := RingHom.id ℝ), TangentBundle.trivializationAt_baseSet,
    inter_self] at hp ⊢
  have hcoord : ContMDiffWithinAt I 𝓘(ℝ, E) (n + 1) (trivializationCoords I x₀ σ)
      (chartAt H x₀).source p := by
    exact ((trivializationAt E (TangentSpace I (M := M)) x₀).contMDiffWithinAt_section
      (chartAt H x₀).source hp).mp (by exact hσ p hp)
  have hderiv := hcoord.mfderivWithin_const (m := n) (by exact le_rfl) hp
    (chartAt H x₀).open_source.uniqueMDiffOn
  have htrans : ContMDiffWithinAt I 𝓘(ℝ, E →L[ℝ] E) n
      (fun q ↦ (tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q)
      (chartAt H x₀).source p := by
    have hchange : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) n
        (fun q ↦ (Trivialization.coordChangeL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x₀)
          (trivializationAt E (TangentSpace I (M := M)) p) q : E →L[ℝ] E)) p :=
      (contMDiffAt_coordChangeL (n := n)
      (e := trivializationAt E (TangentSpace I (M := M)) x₀)
      (e' := trivializationAt E (TangentSpace I (M := M)) p) hp (by simp))
    apply hchange.contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))] with q hq hqp
    ext v
    symm
    calc
      (Trivialization.coordChangeL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x₀)
          (trivializationAt E (TangentSpace I (M := M)) p) q : E →L[ℝ] E) v =
          ((trivializationAt E (TangentSpace I (M := M)) p)
            ⟨q, (trivializationAt E (TangentSpace I (M := M)) x₀).symm q v⟩).2 :=
        Trivialization.coordChangeL_apply
          (trivializationAt E (TangentSpace I (M := M)) x₀)
          (trivializationAt E (TangentSpace I (M := M)) p) ⟨hq, hqp⟩ v
      _ = (trivializationAt E (TangentSpace I (M := M)) p).continuousLinearMapAt ℝ q
          ((trivializationAt E (TangentSpace I (M := M)) x₀).symmL ℝ q v) := by
        rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ
          (trivializationAt E (TangentSpace I (M := M)) p) hqp]
        rw [Trivialization.symmL_apply
          (trivializationAt E (TangentSpace I (M := M)) x₀) hq]
      _ = (tangentBundleCore I M).coordChange (achart H q) (achart H p) q
          ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q v) := by
        rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hqp,
          TangentBundle.symmL_trivializationAt_eq_core hq]
        rfl
      _ = (tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q v :=
        (tangentBundleCore I M).coordChange_comp (achart H x₀) (achart H q)
          (achart H p) q (by
            simp only [tangentBundleCore_baseSet, coe_achart]
            exact ⟨⟨hq, by simp⟩, hqp⟩) v
  have hderiv' : ContMDiffWithinAt I 𝓘(ℝ, E →L[ℝ] E) n
      (fun q ↦ (inTangentCoordinates I 𝓘(ℝ, E) id (trivializationCoords I x₀ σ)
        (mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ)) p q).comp
          ((tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q))
      (chartAt H x₀).source p :=
    hderiv.clm_comp htrans
  apply hderiv'.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))]
    with q hq hqp
  rw [hom_trivializationAt_apply (RingHom.id ℝ)]
  simp only [flatOnTrivialization, dite_eq_left hq]
  have hcoordq : ContMDiffWithinAt I 𝓘(ℝ, E) (n + 1) (trivializationCoords I x₀ σ)
      (chartAt H x₀).source q := by
    exact ((trivializationAt E (TangentSpace I (M := M)) x₀).contMDiffWithinAt_section
      (chartAt H x₀).source hq).mp (by exact hσ q hq)
  have hflat :
      fderivWithin ℝ (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I q).symm y))
        (range I) (extChartAt I q q) = mfderiv I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) q := by
    have hd := (hcoordq.mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
        ((chartAt H x₀).open_source.mem_nhds hq)).mfderiv
    rw [hd]
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] <;> rfl
  erw [hflat]
  rw [← mfderivWithin_of_isOpen (chartAt H x₀).open_source hq]
  rw [ContinuousLinearMap.inCoordinates_eq hq hq]
  rw [inTangentCoordinates_eq_mfderiv_comp (f := id) (g := trivializationCoords I x₀ σ)
    (ϕ := mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ)) hqp]
  ·
    rw [Trivialization.coe_continuousLinearEquivAt_eq' (R := ℝ)
      (trivializationAt E (TangentSpace I (M := M)) x₀) hq]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq,
      TangentBundle.symmL_trivializationAt_eq_core hq]
    rw [Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ)
      (trivializationAt E (TangentSpace I (M := M)) x₀) hq]
    rw [TangentBundle.symmL_trivializationAt_eq_core hq]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_eq_fderiv,
      fderiv_id]
    have hsymm : mfderiv[range I] (extChartAt I p).symm (extChartAt I p q) =
        (trivializationAt E (TangentSpace I (M := M)) p).symmL ℝ q := by
      exact (TangentBundle.symmL_trivializationAt hqp).symm
    simp only [id_eq]
    rw [hsymm, TangentBundle.symmL_trivializationAt_eq_core hqp]
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    have hmemCancel : q ∈ (tangentBundleCore I M).baseSet (achart H x₀) ∩
        (tangentBundleCore I M).baseSet (achart H q) ∩
          (tangentBundleCore I M).baseSet (achart H x₀) := by
      simp only [tangentBundleCore_baseSet, coe_achart]
      exact ⟨⟨hq, by simp⟩, hq⟩
    have hmemCompose : q ∈ (tangentBundleCore I M).baseSet (achart H x₀) ∩
        (tangentBundleCore I M).baseSet (achart H p) ∩
          (tangentBundleCore I M).baseSet (achart H q) := by
      simp only [tangentBundleCore_baseSet, coe_achart]
      exact ⟨⟨hq, hqp⟩, by simp⟩
    have hcancel (w : E) :
        (tangentBundleCore I M).coordChange (achart H q) (achart H x₀) q
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q w) = w := by
      calc
        _ = (tangentBundleCore I M).coordChange (achart H x₀) (achart H x₀) q w :=
          (tangentBundleCore I M).coordChange_comp (achart H x₀) (achart H q)
            (achart H x₀) q hmemCancel w
        _ = w := (tangentBundleCore I M).coordChange_self (achart H x₀) q
          (by simpa only [tangentBundleCore_baseSet, coe_achart]) w
    have hcompose (w : E) :
        (tangentBundleCore I M).coordChange (achart H p) (achart H q) q
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q w) =
          (tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q w :=
      (tangentBundleCore I M).coordChange_comp (achart H x₀) (achart H p)
        (achart H q) q hmemCompose w
    have hgoal :
        (tangentBundleCore I M).coordChange (achart H q) (achart H x₀) q
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q
              ((mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ) q)
                ((tangentBundleCore I M).coordChange (achart H x₀) (achart H q) q v))) =
          ((ContinuousLinearMap.id ℝ E).comp
              ((mfderiv[(chartAt H x₀).source] (trivializationCoords I x₀ σ) q).comp
                ((tangentBundleCore I M).coordChange (achart H p) (achart H q) q)))
            ((tangentBundleCore I M).coordChange (achart H x₀) (achart H p) q v) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [hcancel]
      exact congrArg
        (fun z : E ↦ (mfderiv[(chartAt H x₀).source]
          (trivializationCoords I x₀ σ) q) z) (hcompose v).symm
    rw [mvfderiv_eq_fderiv, fderiv_id]
    exact hgoal
  · simp
section AxiomCheck

/-- info: 'SteklovLean.ChartConnection.trivializationCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.trivializationCoords

/-- info: 'SteklovLean.ChartConnection.trivializationCoords_eq_mfderiv_extChartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.trivializationCoords_eq_mfderiv_extChartAt

/-- info: 'SteklovLean.ChartConnection.trivializationCoords_eq_mpullbackWithin_extChartAt_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.trivializationCoords_eq_mpullbackWithin_extChartAt_symm

/-- info: 'SteklovLean.ChartConnection.trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin

/-- info: 'SteklovLean.ChartConnection.fderivWithin_trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.fderivWithin_trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin

/-- info: 'SteklovLean.ChartConnection.flatOnTrivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.flatOnTrivialization

/-- info: 'SteklovLean.ChartConnection.flatOnTrivialization_apply_eq_fderiv_pushforward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.flatOnTrivialization_apply_eq_fderiv_pushforward

/-- info: 'SteklovLean.ChartConnection.trivializationCoords_mdifferentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.trivializationCoords_mdifferentiableAt

/-- info: 'SteklovLean.ChartConnection.coord_differentiableWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.coord_differentiableWithinAt

/-- info: 'SteklovLean.ChartConnection.flatOnTrivialization_apply_eq_symmL_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.flatOnTrivialization_apply_eq_symmL_mfderiv

/-- info: 'SteklovLean.ChartConnection.flatOnTrivialization_apply_eq_symmL_fderivWithin_mpullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.flatOnTrivialization_apply_eq_symmL_fderivWithin_mpullback

/-- info: 'SteklovLean.ChartConnection.flatOnTrivialization_torsion_eq_zero_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.flatOnTrivialization_torsion_eq_zero_self

/-- info: 'SteklovLean.ChartConnection.flatOnTrivialization_torsion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.flatOnTrivialization_torsion_eq_zero

/-- info: 'SteklovLean.ChartConnection.flatOnTrivialization_isCovariantDerivativeOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.flatOnTrivialization_isCovariantDerivativeOn

/-- info: 'SteklovLean.ChartConnection.flatOnTrivialization_contMDiffCovariantDerivativeOn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.flatOnTrivialization_contMDiffCovariantDerivativeOn_zero

/-- info: 'SteklovLean.ChartConnection.flatOnTrivialization_contMDiffCovariantDerivativeOn_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.flatOnTrivialization_contMDiffCovariantDerivativeOn_one

/-- info: 'SteklovLean.ChartConnection.flatOnTrivialization_contMDiffCovariantDerivativeOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConnection.flatOnTrivialization_contMDiffCovariantDerivativeOn

end AxiomCheck
