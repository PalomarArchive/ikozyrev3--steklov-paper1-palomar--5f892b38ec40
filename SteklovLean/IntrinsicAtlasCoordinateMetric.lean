module

public import SteklovLean.IntrinsicAtlasMetricTransport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.IntrinsicAtlasCoordinateMetric
open ClosableManifold RiemannianBeltramiCoefficient BeltramiL2Resolvent
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]




open RiemannianSmallBeltramiSolution TemperedDistribution


open RiemannianNoncriticalMetricEquation









open IntrinsicComplexAtlas IntrinsicAtlasMetricTransport
variable (p : M → OpenPartialHomeomorph M ℂ)
  (hc : ∀ x, x ∈ (p x).source)
  (hs : ∀ x, ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (p x) (p x).source)
  (hi : ∀ x, ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (p x).symm (p x).target)
  (ha : ∀ x y : M, ∀ V : Set ℂ, IsOpen V → IsPreconnected V →
    V ⊆ ((p x).symm.trans (p y)).source →
    AnalyticOnNhd ℂ ((p y) ∘ (p x).symm) V ∨
      AnalyticOnNhd ℂ (((p y) ∘ (p x).symm) ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V))

include ha in
/-- Genuine inverse preferred charts are smooth in the NEW structure,
proved from actual chartAt equality, not an extra compatibility premise. -/
theorem inverse_smooth :
    letI := chartedSpace p hc
    letI := IntrinsicComplexAtlas.isManifold p hc ha
    ∀ c : M, ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (p c).symm (p c).target := by
  letI := chartedSpace p hc
  letI := IntrinsicComplexAtlas.isManifold p hc ha
  intro c
  have H := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ,ℂ)) (n := ∞) c
  simpa only [mfld_simps, show chartAt ℂ c = p c from rfl] using H

/-- The SAME constructed metric has the original conformal reading in the
NEW tangent bundle, with TRUE new inverse manifold differentials. -/
theorem coordinate_metric (κ : M → ℂ → ℝ)
    (hmetric : ∀ c : M, ∀ z ∈ (p c).target, ∀ ξ η : ℂ,
      metricOn I ((p c).symm z)
        (mfderiv 𝓘(ℝ,ℂ) I (p c).symm z ξ)
        (mfderiv 𝓘(ℝ,ℂ) I (p c).symm z η) = κ c z * inner ℝ ξ η) :
    letI := chartedSpace p hc
    letI := IntrinsicComplexAtlas.isManifold p hc ha
    ∀ c : M, ∀ z ∈ (p c).target, ∀ ξ η : ℂ,
      (transportedMetric I p hc hs hi ha).inner ((p c).symm z)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (p c).symm z ξ)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (p c).symm z η) = κ c z * inner ℝ ξ η := by
  letI := chartedSpace p hc
  letI := IntrinsicComplexAtlas.isManifold p hc ha
  intro c z hz ξ η
  have hnew := (inverse_smooth p hc ha c).contMDiffAt ((p c).open_target.mem_nhds hz)
  have hid := (smooth_to_original I p hc hi) ((p c).symm z)
  have hd := mfderiv_comp z (hid.mdifferentiableAt (by simp)) (hnew.mdifferentiableAt (by simp))
  simp only [Function.id_comp] at hd
  rw [transportedMetric_inner]
  change metricOn I ((p c).symm z)
    ((mfderiv 𝓘(ℝ,ℂ) I (id : M → M) ((p c).symm z)).comp
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (p c).symm z) ξ)
    ((mfderiv 𝓘(ℝ,ℂ) I (id : M → M) ((p c).symm z)).comp
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (p c).symm z) η) = _
  rw [← hd]
  exact hmetric c z hz ξ η

include hc hs hi ha in
/-- Smoothness of the SAME conformal factor is derived from the actual
smooth transported metric's Gram coefficient, not assumed or replaced. -/
theorem factor_smooth (κ : M → ℂ → ℝ)
    (hmetric : ∀ c : M, ∀ z ∈ (p c).target, ∀ ξ η : ℂ,
      metricOn I ((p c).symm z)
        (mfderiv 𝓘(ℝ,ℂ) I (p c).symm z ξ)
        (mfderiv 𝓘(ℝ,ℂ) I (p c).symm z η) = κ c z * inner ℝ ξ η) :
    ∀ c : M, ContDiffOn ℝ ∞ (κ c) (p c).target := by
  letI := chartedSpace p hc
  letI := IntrinsicComplexAtlas.isManifold p hc ha
  let g := transportedMetric I p hc hs hi ha
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle ℂ (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ,ℂ) ∞ ℂ (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨g.inner,g.contMDiff,fun _ _ _ ↦ rfl⟩
  intro c
  have hchart : chartAt ℂ c = p c := rfl
  have hgram (z : ℂ) (hz : z ∈ (p c).target) :
      chartGram 𝓘(ℝ,ℂ) Complex.basisOneI c ((p c).symm z) 0 0 = κ c z := by
    have hzu : z ∈ ClosableManifold.chartU 𝓘(ℝ,ℂ) c := by
      refine ⟨?_,?_⟩
      · simpa only [mfld_simps,hchart] using hz
      · simp
    have hframe : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (p c).symm z =
        chartFrame 𝓘(ℝ,ℂ) c ((p c).symm z) := by
      simpa only [mfld_simps,hchart] using!
        RiemannianIsothermalTangentMetric.inverse_chart_derivative 𝓘(ℝ,ℂ) c hzu
    rw [chartGram_apply]
    change g.inner _ (chartFrame 𝓘(ℝ,ℂ) c _ (Complex.basisOneI 0))
      (chartFrame 𝓘(ℝ,ℂ) c _ (Complex.basisOneI 0)) = _
    rw [← hframe]
    have H := coordinate_metric I p hc hs hi ha κ hmetric c z hz (1:ℂ) (1:ℂ)
    have hone : inner ℝ (1:ℂ) (1:ℂ)=1 := by
      norm_num [← IntrinsicComplexChartFamily.complex_dot]
    simpa only [g,Complex.coe_basisOneI,Matrix.cons_val_zero,hone,mul_one] using! H
  have hg : ContDiffOn ℝ ∞
      (fun z : ℂ ↦ chartGram 𝓘(ℝ,ℂ) Complex.basisOneI c ((p c).symm z) 0 0) (p c).target := by
    intro z hz
    have hsrc : (p c).symm z ∈ (chartAt ℂ c).source := by
      rw [hchart]
      exact (p c).map_target hz
    have H := RiemannianSmoothFluxRegularity.contMDiffAt_gram_top
      𝓘(ℝ,ℂ) Complex.basisOneI c _ hsrc 0 0
    have hin := (inverse_smooth p hc ha c).contMDiffAt ((p c).open_target.mem_nhds hz)
    exact ((H.comp z hin).contDiffAt).contDiffWithinAt
  exact hg.congr (fun z hz ↦ (hgram z hz).symm)

/-- Fully constructed smooth conformal factor and actual new-bundle metric,
from original intrinsic geometry with no chart/factor hypotheses. -/
theorem exists_smooth_conformal_metric_atlas [I.Boundaryless] (b : Basis (Fin 2) ℝ E) :
    ∃ (p : M → OpenPartialHomeomorph M ℂ) (κ : M → ℂ → ℝ) (cs : ChartedSpace ℂ M),
      (∀ c : M, c ∈ (p c).source ∧
        ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (p c) (p c).source ∧
        ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (p c).symm (p c).target ∧
        ∀ z ∈ (p c).target, 0 < κ c z ∧ ∀ ξ η : ℂ,
          metricOn I ((p c).symm z)
            (mfderiv 𝓘(ℝ,ℂ) I (p c).symm z ξ)
            (mfderiv 𝓘(ℝ,ℂ) I (p c).symm z η) = κ c z * inner ℝ ξ η) ∧
      (∀ x : M, letI := cs; chartAt ℂ x = p x) ∧
      (∀ x y : M, ∀ V : Set ℂ, IsOpen V → IsPreconnected V →
        V ⊆ ((p x).symm.trans (p y)).source →
        AnalyticOnNhd ℂ ((p y) ∘ (p x).symm) V ∨
          AnalyticOnNhd ℂ (((p y) ∘ (p x).symm) ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V)) ∧
      (∀ c : M, ContDiffOn ℝ ∞ (κ c) (p c).target) ∧
      (letI := cs;
        ∃ hm : IsManifold 𝓘(ℝ,ℂ) ∞ M, letI := hm;
        ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ,ℂ) ∞ ℂ (TangentSpace 𝓘(ℝ,ℂ) : M → Type _),
          (∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x), g.inner x v w =
            metricOn I x (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x v)
              (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x w)) ∧
          (∀ x : M, Function.Bijective (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x)) ∧
          (∀ c : M, ∀ z ∈ (p c).target, ∀ ξ η : ℂ,
            g.inner ((p c).symm z)
              (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (p c).symm z ξ)
              (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (p c).symm z η) = κ c z * inner ℝ ξ η)) := by
  obtain ⟨p,κ,hdata,hpoint,ha⟩ :=
    IntrinsicComplexChartTransition.exists_compatible_family (M := M) I b
  have hc : ∀ x : M, x ∈ (p x).source := fun x ↦ (hdata x).1
  have hs := fun x ↦ (hdata x).2.1
  have hi := fun x ↦ (hdata x).2.2.1
  have hmetric := fun c z hz ↦ ((hdata c).2.2.2 z hz).2
  let cs := chartedSpace p hc
  refine ⟨p,κ,cs,hdata,(fun x ↦ rfl),ha,?_,?_⟩
  · exact factor_smooth I p hc hs hi ha κ hmetric
  · letI := cs
    let hm := IntrinsicComplexAtlas.isManifold p hc ha
    letI := hm
    refine ⟨hm,transportedMetric I p hc hs hi ha,?_,?_,?_⟩
    · exact transportedMetric_inner I p hc hs hi ha
    · exact identity_bijective I p hc hs hi
    · exact coordinate_metric I p hc hs hi ha κ hmetric

end SteklovLean.IntrinsicAtlasCoordinateMetric
/-- info: 'SteklovLean.IntrinsicAtlasCoordinateMetric.inverse_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicAtlasCoordinateMetric.inverse_smooth
/-- info: 'SteklovLean.IntrinsicAtlasCoordinateMetric.coordinate_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicAtlasCoordinateMetric.coordinate_metric
/-- info: 'SteklovLean.IntrinsicAtlasCoordinateMetric.factor_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicAtlasCoordinateMetric.factor_smooth

/-- info: 'SteklovLean.IntrinsicAtlasCoordinateMetric.exists_smooth_conformal_metric_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicAtlasCoordinateMetric.exists_smooth_conformal_metric_atlas
