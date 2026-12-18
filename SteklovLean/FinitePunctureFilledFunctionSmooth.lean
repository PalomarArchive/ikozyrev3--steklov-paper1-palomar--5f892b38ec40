module

public import SteklovLean.FinitePunctureFilledComplexSmooth
public import SteklovLean.FinitePunctureSmoothEmbedding
public import Mathlib.Analysis.Complex.Harmonic.Analytic

@[expose] public section

/-!
# Smoothness of functions glued across a finite puncture filling

A smooth function on the old surface and harmonic full-disk readings define
a smooth function on the filled surface, provided the readings agree with
the glued function. The proof uses the local inverse of the open smooth
embedding at old points and the genuine filled complex chart at new points.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open InnerProductSpace Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace SteklovLean.FinitePunctureFilledFunctionSmooth

open FinitePunctureValueGluing
open FinitePunctureTopology
open FinitePunctureOpenCharts
open FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions
open FinitePunctureSmoothEmbedding
open FinitePunctureFilledComplexSmooth

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Compatible smooth full-disk readings upgrade a glued carrier function
to a globally smooth scalar on the finite filling.  No PDE is needed for
this gluing statement. -/
theorem contMDiff_of_old_and_smooth_filledReadings
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (u : M → ℝ) (v : J → ℂ → ℝ)
    (w : Filling (M := M) (J := J) → ℝ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ∀ l, ContDiffOn ℝ ∞ (v l) (ball (0 : ℂ) (R l)))
    (hwOld : ∀ q, w (ofOriginal q) = u q)
    (hwRead : ∀ l z, z ∈ ball (0 : ℂ) (R l) →
      w (filledChartInverse p l z) = v l z) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  apply contMDiff_of_locally_contMDiffOn
  intro x
  cases x with
  | inl q =>
      let f : M → Filling (M := M) (J := J) := ofOriginal
      have hf := ofOriginal_isLocalDiffeomorph
        p R hR htarget hdisjoint hp hpInv q
      let U := hf.localInverse.source
      refine ⟨U, hf.localInverse_open_source, hf.localInverse_mem_source, ?_⟩
      have huOn : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u Set.univ :=
        hu.contMDiffOn
      have hcomp : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
          (u ∘ hf.localInverse) U :=
        huOn.comp (hf.localInverse_contMDiffOn.of_le (by simp))
          (fun _ _ ↦ Set.mem_univ _)
      apply hcomp.congr
      intro y hy
      have hright : f (hf.localInverse y) = y :=
        hf.localInverse_right_inv hy
      calc
        w y = w (f (hf.localInverse y)) := congrArg w hright.symm
        _ = u (hf.localInverse y) := hwOld _
        _ = (u ∘ hf.localInverse) y := rfl
  | inr l =>
      let e := filledChart p R hR htarget hdisjoint l
      refine ⟨e.source, e.open_source, ?_, ?_⟩
      · rw [filledChart_source,
          range_filledDiskMap_eq p R hR htarget l]
        exact Or.inl (Set.mem_singleton _)
      · have hcomp : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
            (v l ∘ e) e.source := by
          apply (hv l).contMDiffOn.comp
            ((contMDiffOn_filledChart
              p R hR htarget hdisjoint hp hpInv l).of_le (by simp))
          intro y hy
          have hytarget : e y ∈ e.target := e.map_source hy
          rw [filledChart_target] at hytarget
          exact hytarget
        apply hcomp.congr
        intro y hy
        have hytarget : e y ∈ e.target := e.map_source hy
        have hyball : e y ∈ ball (0 : ℂ) (R l) := by
          rwa [filledChart_target] at hytarget
        have hread := hwRead l (e y) hyball
        rw [← filledChart_symm_apply p R hR htarget hdisjoint l hyball,
          e.left_inv hy] at hread
        exact hread

/-- Compatible harmonic full-disk readings upgrade a glued carrier function
to a globally smooth scalar on the finite filling. -/
theorem contMDiff_of_old_and_harmonic_filledReadings
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (u : M → ℝ) (v : J → ℂ → ℝ)
    (w : Filling (M := M) (J := J) → ℝ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ∀ l, HarmonicOnNhd (v l) (ball (0 : ℂ) (R l)))
    (hwOld : ∀ q, w (ofOriginal q) = u q)
    (hwRead : ∀ l z, z ∈ ball (0 : ℂ) (R l) →
      w (filledChartInverse p l z) = v l z) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  apply contMDiff_of_locally_contMDiffOn
  intro x
  cases x with
  | inl q =>
      let f : M → Filling (M := M) (J := J) := ofOriginal
      have hf := ofOriginal_isLocalDiffeomorph
        p R hR htarget hdisjoint hp hpInv q
      let U := hf.localInverse.source
      refine ⟨U, hf.localInverse_open_source, hf.localInverse_mem_source, ?_⟩
      have huOn : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u Set.univ :=
        hu.contMDiffOn
      have hcomp : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
          (u ∘ hf.localInverse) U :=
        huOn.comp (hf.localInverse_contMDiffOn.of_le (by simp))
          (fun _ _ ↦ Set.mem_univ _)
      apply hcomp.congr
      intro y hy
      have hright : f (hf.localInverse y) = y :=
        hf.localInverse_right_inv hy
      calc
        w y = w (f (hf.localInverse y)) := congrArg w hright.symm
        _ = u (hf.localInverse y) := hwOld _
        _ = (u ∘ hf.localInverse) y := rfl
  | inr l =>
      let e := filledChart p R hR htarget hdisjoint l
      refine ⟨e.source, e.open_source, ?_, ?_⟩
      · rw [filledChart_source,
          range_filledDiskMap_eq p R hR htarget l]
        exact Or.inl (Set.mem_singleton _)
      · have hvSmooth : ContDiffOn ℝ ∞ (v l) (ball (0 : ℂ) (R l)) := by
          intro z hz
          exact ((HarmonicAt.analyticAt (hv l z hz)).contDiffAt).contDiffWithinAt
        have hcomp : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
            (v l ∘ e) e.source := by
          apply hvSmooth.contMDiffOn.comp
            ((contMDiffOn_filledChart
              p R hR htarget hdisjoint hp hpInv l).of_le (by simp))
          intro y hy
          have hytarget : e y ∈ e.target := e.map_source hy
          rw [filledChart_target] at hytarget
          exact hytarget
        apply hcomp.congr
        intro y hy
        have hytarget : e y ∈ e.target := e.map_source hy
        have hyball : e y ∈ ball (0 : ℂ) (R l) := by
          rwa [filledChart_target] at hytarget
        have hread := hwRead l (e y) hyball
        rw [← filledChart_symm_apply p R hR htarget hdisjoint l hyball,
          e.left_inv hy] at hread
        exact hread

end SteklovLean.FinitePunctureFilledFunctionSmooth

section AxiomCheck

/-- info: 'SteklovLean.FinitePunctureFilledFunctionSmooth.contMDiff_of_old_and_smooth_filledReadings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureFilledFunctionSmooth.contMDiff_of_old_and_smooth_filledReadings

/-- info: 'SteklovLean.FinitePunctureFilledFunctionSmooth.contMDiff_of_old_and_harmonic_filledReadings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureFilledFunctionSmooth.contMDiff_of_old_and_harmonic_filledReadings

end AxiomCheck
