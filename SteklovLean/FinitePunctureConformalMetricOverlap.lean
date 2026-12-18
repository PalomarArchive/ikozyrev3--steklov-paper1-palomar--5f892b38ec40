module

public import SteklovLean.FinitePunctureConformalFlatMetric
public import SteklovLean.FinitePunctureMetricTransport

@[expose] public section

/-!
# Identifying the two metric tensors on a punctured filled chart

This file records the standing conformal-coordinate hypothesis of Paper 1 in
an intrinsic tangent-vector form and transports it through the open embedding
of the original surface into its finite puncture filling.  The conclusion is
the exact overlap identity needed for the cutoff construction:

`transported old metric = μ(p q) • |dζ|²`.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Filter Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold RealInnerProductSpace Topology

namespace SteklovLean.FinitePunctureConformalMetricOverlap

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureOpenCharts FinitePunctureChartedSpace
  FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
  FinitePunctureSmoothEmbedding FinitePunctureMetricTransport
  FinitePunctureConformalFlatMetric

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The literal tensor meaning of the paper's standing hypothesis
`(p_l⁻¹)*g = μ_l |dζ|²`.  It is stated on the original end chart, with no
reference to the later filling. -/
def IsConformalPunctureMetric
    (p : J → OpenPartialHomeomorph M ℂ)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) : Prop :=
  ∀ l q, q ∈ (p l).source → ∀ v w : TangentSpace (𝓡∂ 2) q,
    g.inner q v w = μ l (p l q) *
      inner ℝ (mvfderiv (𝓡∂ 2) (p l) q v)
        (mvfderiv (𝓡∂ 2) (p l) q w)

/-- An old point belonging to an end chart lies in the corresponding filled
half-space chart. -/
theorem ofOriginal_mem_halfSpaceFilledChart_source
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) {q : M} (hq : q ∈ (p l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ofOriginal q ∈
      (halfSpaceFilledChart p R hR htarget hdisjoint l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rw [halfSpaceFilledChart_source, filledChart_source,
    range_filledDiskMap_eq p R hR htarget l]
  exact Or.inr ⟨q, hq, rfl⟩

private theorem mvfderiv_congr_of_eventuallyEq
    {E H N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace N]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : N → F} {x : N} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv I f x = mvfderiv I g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq, h.self_of_nhds]
  rfl

private theorem mvfderiv_comp_vector
    {E H E' H' N N' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace N] [TopologicalSpace N']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [ChartedSpace H N] [ChartedSpace H' N']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : N → N'} {g : N' → F} {x : N}
    (hg : MDifferentiableAt I' 𝓘(ℝ, F) g (f x))
    (hf : MDifferentiableAt I I' f x) :
    mvfderiv I (g ∘ f) x =
      (mvfderiv I' g (f x)).comp (mfderiv I I' f x) := by
  unfold mvfderiv
  rw [mfderiv_comp x hg hf]
  rfl

/-- Along the embedded original end, differentiating the corrected filled
complex coordinate and pulling back by `ofOriginal` gives exactly the
differential of the original puncture chart. -/
theorem mvfderiv_complexFilledChartMap_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target) (l : J) (q : M)
    (hq : q ∈ (p l).source)
    (v : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R hR htarget hdisjoint
      TangentSpace (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J))) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    mvfderiv (𝓡∂ 2) (complexFilledChartMap p R hR htarget hdisjoint l)
        (ofOriginal q) v =
      mvfderiv (𝓡∂ 2) (p l) q
        ((ofOriginalTangentEquiv p R hR htarget hdisjoint hp hpInv q).symm v) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  let f := complexFilledChartMap p R hR htarget hdisjoint l
  let a := ofOriginalTangentEquiv p R hR htarget hdisjoint hp hpInv q
  have hsource : ofOriginal q ∈
      (halfSpaceFilledChart p R hR htarget hdisjoint l).source :=
    ofOriginal_mem_halfSpaceFilledChart_source
      p R hR htarget hdisjoint l hq
  have hf : MDifferentiableAt (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) f
      (ofOriginal q) :=
    (contMDiffOn_complexFilledChartMap
      p R hR htarget hdisjoint hp hpInv l (ofOriginal q) hsource)
      |>.mdifferentiableWithinAt (by simp)
      |>.mdifferentiableAt
        ((halfSpaceFilledChart p R hR htarget hdisjoint l).open_source.mem_nhds hsource)
  have hof : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2)
      (ofOriginal : M → Filling (M := M) (J := J)) q :=
    (contMDiff_ofOriginal p R hR htarget hdisjoint hp hpInv).contMDiffAt
      |>.mdifferentiableAt (by simp)
  have heq : (f ∘ (ofOriginal : M → Filling (M := M) (J := J))) =ᶠ[𝓝 q]
      (p l : M → ℂ) :=
    Filter.eventuallyEq_of_mem ((p l).open_source.mem_nhds hq)
      (fun y hy ↦ complexFilledChartMap_ofOriginal
        p R hR htarget hdisjoint l hy)
  have hD : mvfderiv (𝓡∂ 2)
      (f ∘ (ofOriginal : M → Filling (M := M) (J := J))) q =
      mvfderiv (𝓡∂ 2) (p l) q :=
    mvfderiv_congr_of_eventuallyEq heq
  have hchain : mvfderiv (𝓡∂ 2)
      (f ∘ (ofOriginal : M → Filling (M := M) (J := J))) q =
      (mvfderiv (𝓡∂ 2) f (ofOriginal q)).comp
        (mfderiv (𝓡∂ 2) (𝓡∂ 2)
          (ofOriginal : M → Filling (M := M) (J := J)) q) :=
    mvfderiv_comp_vector hf hof
  rw [hchain] at hD
  have hv := congrArg (fun L ↦ L (a.symm v)) hD
  rw [ContinuousLinearMap.comp_apply] at hv
  have ha : (a : TangentSpace (𝓡∂ 2) q →L[ℝ]
      TangentSpace (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J))) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2)
        (ofOriginal : M → Filling (M := M) (J := J)) q :=
    ofOriginalTangentEquiv_coe p R hR htarget hdisjoint hp hpInv q
  have ha_apply : mfderiv (𝓡∂ 2) (𝓡∂ 2)
      (ofOriginal : M → Filling (M := M) (J := J)) q (a.symm v) = v := by
    rw [← ha]
    exact a.apply_symm_apply v
  rw [ha_apply] at hv
  simpa only [f, a] using hv

/-- Exact overlap identity obtained from the article's conformal-coordinate
hypothesis. -/
theorem transportedOriginalInner_eq_mu_mul_conformalFlat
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
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (l : J) (q : M) (hq : q ∈ (p l).source)
    (v w : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R hR htarget hdisjoint
      TangentSpace (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J))) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    transportedOriginalInner p R hR htarget hdisjoint hp hpInv g q v w =
      μ l (p l q) * conformalFlatFilledChartInner
        p R hR htarget hdisjoint l (ofOriginal q) v w := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R hR htarget hdisjoint hp hpInv
  rw [transportedOriginalInner_apply]
  rw [hconformal l q hq]
  rw [conformalFlatFilledChartInner_apply]
  rw [mvfderiv_complexFilledChartMap_ofOriginal
      p R hR htarget hdisjoint hp hpInv l q hq v,
    mvfderiv_complexFilledChartMap_ofOriginal
      p R hR htarget hdisjoint hp hpInv l q hq w]

end SteklovLean.FinitePunctureConformalMetricOverlap

section AxiomCheck

open SteklovLean.FinitePunctureConformalMetricOverlap

/-- info: 'SteklovLean.FinitePunctureConformalMetricOverlap.transportedOriginalInner_eq_mu_mul_conformalFlat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportedOriginalInner_eq_mu_mul_conformalFlat

end AxiomCheck
