module

public import SteklovLean.FinitePunctureSmoothEmbedding

@[expose] public section

/-! # Smooth scalar transport on the old part of a puncture filling

The values at added punctures may be arbitrary: smoothness at an old point
follows from the actual smooth local inverse of the old inclusion.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.FinitePunctureSmoothScalarTransport

open FinitePunctureValueGluing FinitePunctureTopology
open FinitePunctureHalfSpaceCharts FinitePunctureSmoothEmbedding
open FinitePunctureSmoothTransitions

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Assigning zero at the new punctures retains the smooth germ of the
original scalar at every original point. -/
theorem contMDiffAt_extend_at_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = Metric.ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (F : M → ℝ) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F) (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (Sum.elim F (fun _ : J ↦ 0))
      (ofOriginal q : Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts p R hR htarget hdisjoint hp hpInv
  have hloc := ofOriginal_isLocalDiffeomorph p R hR htarget hdisjoint hp hpInv q
  have hcomp := hF.contMDiffAt.comp (ofOriginal q) hloc.localInverse_contMDiffAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hloc.localInverse_eventuallyEq_right] with x hx
  exact (congrArg (Sum.elim F (fun _ : J ↦ (0 : ℝ))) hx).symm

end SteklovLean.FinitePunctureSmoothScalarTransport

/-- info: 'SteklovLean.FinitePunctureSmoothScalarTransport.contMDiffAt_extend_at_ofOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureSmoothScalarTransport.contMDiffAt_extend_at_ofOriginal
