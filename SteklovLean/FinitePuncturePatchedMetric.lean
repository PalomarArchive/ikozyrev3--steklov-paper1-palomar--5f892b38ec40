module

public import SteklovLean.FinitePunctureConformalMetricOverlap
public import SteklovLean.ConformalMetricPatching

@[expose] public section

/-!
# The patched metric tensor on one filled end chart

For one end this file realizes the paper's formula

`ĝ = (χ + (1 - χ) μ) |dζ|²`

as a genuine smooth positive tensor on the full filled disk.  It also proves
the two seam identities used in the global assembly: the tensor is flat where
`χ = 1`, and it is exactly the transported original metric on the punctured
overlap where `χ = 0`.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000

open Bundle Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.FinitePuncturePatchedMetric

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureOpenCharts FinitePunctureHalfSpaceCharts
  FinitePunctureSmoothTransitions FinitePunctureConformalFlatMetric
  FinitePunctureMetricTransport FinitePunctureConformalMetricOverlap
  ConformalMetricPatching

abbrev Model2 := FinitePunctureConformalFlatMetric.Model2

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Every point of a filled end chart has corrected complex coordinate in the
original full disk. -/
theorem complexFilledChartMap_mem_ball
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) {x : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R; Filling (M := M) (J := J)}
    (hx : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      x ∈ (halfSpaceFilledChart p R hR htarget hdisjoint l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    complexFilledChartMap p R hR htarget hdisjoint l x ∈
      ball (0 : ℂ) (R l) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  have hx' : x ∈ (filledChart p R hR htarget hdisjoint l).source := by
    rwa [halfSpaceFilledChart_source] at hx
  rw [complexFilledChartMap_eq_filledChart
    (x := x) p R hR htarget hdisjoint l hx]
  rw [← filledChart_target (M := M) (J := J)
    p R hR htarget hdisjoint l]
  exact (filledChart p R hR htarget hdisjoint l).map_source hx'

/-- The local compactification tensor on one filled end. -/
def patchedFilledChartInner
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (χ μ : ℂ → ℝ) (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  exact patchedCoefficient χ μ
      (complexFilledChartMap p R hR htarget hdisjoint l x) •
    conformalFlatFilledChartInner p R hR htarget hdisjoint l x

@[simp] theorem patchedFilledChartInner_apply
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (χ μ : ℂ → ℝ) (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J))
    (v w : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R hR htarget hdisjoint
      TangentSpace (𝓡∂ 2) x) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    patchedFilledChartInner p R hR htarget hdisjoint χ μ l x v w =
      patchedCoefficient χ μ
          (complexFilledChartMap p R hR htarget hdisjoint l x) *
        conformalFlatFilledChartInner p R hR htarget hdisjoint l x v w := by
  rfl

/-- Smoothness of the local patched tensor on the full filled chart. -/
theorem contMDiffOn_patchedFilledChartInner
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (χ μ : ℂ → ℝ) (l : J)
    (hpatch : ContDiffOn ℝ ∞ (patchedCoefficient χ μ) (ball (0 : ℂ) (R l))) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    ContMDiffOn (𝓡∂ 2)
      ((𝓡∂ 2).prod 𝓘(ℝ, Model2 →L[ℝ] Model2 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (Model2 →L[ℝ] Model2 →L[ℝ] ℝ) x
        (patchedFilledChartInner p R hR htarget hdisjoint χ μ l x))
      (halfSpaceFilledChart p R hR htarget hdisjoint l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  have hcoeff : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (patchedCoefficient χ μ ∘
        complexFilledChartMap p R hR htarget hdisjoint l)
      (halfSpaceFilledChart p R hR htarget hdisjoint l).source :=
    hpatch.contMDiffOn.comp
      ((contMDiffOn_complexFilledChartMap
        p R hR htarget hdisjoint hp hpInv l).of_le (by simp))
      (fun x hx ↦ complexFilledChartMap_mem_ball
        p R hR htarget hdisjoint l hx)
  change ContMDiffOn (𝓡∂ 2)
    ((𝓡∂ 2).prod 𝓘(ℝ, Model2 →L[ℝ] Model2 →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (Model2 →L[ℝ] Model2 →L[ℝ] ℝ) x
      ((patchedCoefficient χ μ ∘
          complexFilledChartMap p R hR htarget hdisjoint l) x •
        conformalFlatFilledChartInner p R hR htarget hdisjoint l x))
    (halfSpaceFilledChart p R hR htarget hdisjoint l).source
  exact hcoeff.smul_section
    ((contMDiffOn_conformalFlatFilledChartInner
      p R hR htarget hdisjoint hp hpInv l).of_le (by simp))

/-- Symmetry of the local patched tensor. -/
theorem patchedFilledChartInner_symm
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (χ μ : ℂ → ℝ) (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    ∀ v w, patchedFilledChartInner p R hR htarget hdisjoint χ μ l x v w =
      patchedFilledChartInner p R hR htarget hdisjoint χ μ l x w v := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  intro v w
  rw [patchedFilledChartInner_apply, patchedFilledChartInner_apply,
    conformalFlatFilledChartInner_symm
      p R hR htarget hdisjoint l x v w]

/-- Strict positivity of the local patched tensor. -/
theorem patchedFilledChartInner_pos
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (χ μ : ℂ → ℝ) (l : J)
    (hχ0 : ∀ z ∈ ball (0 : ℂ) (R l), 0 ≤ χ z)
    (hχ1 : ∀ z ∈ ball (0 : ℂ) (R l), χ z ≤ 1)
    (hμpos : ∀ z ∈ ball (0 : ℂ) (R l), 0 < μ z)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J))
    (hx : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      x ∈ (halfSpaceFilledChart p R hR htarget hdisjoint l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R hR htarget hdisjoint hp hpInv
    ∀ v ≠ 0, 0 < patchedFilledChartInner
      p R hR htarget hdisjoint χ μ l x v v := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  intro v hv
  rw [patchedFilledChartInner_apply]
  exact mul_pos
    (patchedCoefficient_pos
      (hχ0 _ (complexFilledChartMap_mem_ball p R hR htarget hdisjoint l hx))
      (hχ1 _ (complexFilledChartMap_mem_ball p R hR htarget hdisjoint l hx))
      (hμpos _ (complexFilledChartMap_mem_ball p R hR htarget hdisjoint l hx)))
    (conformalFlatFilledChartInner_pos
      p R hR htarget hdisjoint hp hpInv l x hx v hv)

/-- Where the cutoff is one, the local patched tensor is exactly flat. -/
theorem patchedFilledChartInner_eq_conformalFlat_of_cutoff_eq_one
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (χ μ : ℂ → ℝ) (l : J)
    (x : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      Filling (M := M) (J := J))
    (hχ : χ (complexFilledChartMap p R hR htarget hdisjoint l x) = 1) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    patchedFilledChartInner p R hR htarget hdisjoint χ μ l x =
      conformalFlatFilledChartInner p R hR htarget hdisjoint l x := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  ext v w
  simp [patchedFilledChartInner_apply, hχ]

/-- Where the cutoff is zero on the punctured overlap, the local patched
tensor is exactly the transported original metric. -/
theorem patchedFilledChartInner_ofOriginal_eq_transported_of_cutoff_eq_zero
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μall : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μall)
    (χ : ℂ → ℝ) (l : J) (q : M) (hq : q ∈ (p l).source)
    (hχ : χ (p l q) = 0) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    patchedFilledChartInner p R hR htarget hdisjoint χ (μall l) l
        (ofOriginal q) =
      transportedOriginalInner p R hR htarget hdisjoint hp hpInv g q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  ext v w
  rw [patchedFilledChartInner_apply,
    complexFilledChartMap_ofOriginal p R hR htarget hdisjoint l hq,
    patchedCoefficient_eq_original_of_eq_zero hχ]
  exact (transportedOriginalInner_eq_mu_mul_conformalFlat
    p R hR htarget hdisjoint hp hpInv g μall hconformal l q hq v w).symm

end SteklovLean.FinitePuncturePatchedMetric

section AxiomCheck

open SteklovLean.FinitePuncturePatchedMetric

/-- info: 'SteklovLean.FinitePuncturePatchedMetric.contMDiffOn_patchedFilledChartInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_patchedFilledChartInner

/-- info: 'SteklovLean.FinitePuncturePatchedMetric.patchedFilledChartInner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms patchedFilledChartInner_pos

end AxiomCheck
