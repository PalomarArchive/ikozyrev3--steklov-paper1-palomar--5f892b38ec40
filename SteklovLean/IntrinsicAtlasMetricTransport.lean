module

public import SteklovLean.IntrinsicComplexAtlas
public import SteklovLean.SmoothImmersiveMetricPullback

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.IntrinsicAtlasMetricTransport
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








open IntrinsicComplexAtlas

/-- Bundle metric object of the EXACT installed original intrinsic metric;
only its already given smoothness certificate is unpacked. -/
def installedMetric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) where
  inner := RiemannianBundle.g.inner
  symm := RiemannianBundle.g.symm
  pos := RiemannianBundle.g.pos
  isVonNBounded := RiemannianBundle.g.isVonNBounded
  contMDiff := by
    obtain ⟨g,hg,he⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
      (IB := I) (n := ∞) (F := E) (E := (TangentSpace I : M → Type _))
    have hgeq : g = RiemannianBundle.g.inner := by
      funext x
      ext v w
      exact (he x v w).symm
    rwa [hgeq] at hg

theorem installedMetric_inner (x : M) (v w : TangentSpace I x) :
    (installedMetric I).inner x v w = metricOn I x v w := rfl

/-- Both identity maps were PROVED smooth. Their actual tangent derivatives
are inverse by true chain rule, so the forward one is bijective. -/
theorem identity_bijective (p : M → OpenPartialHomeomorph M ℂ)
    (hc : ∀ x, x ∈ (p x).source)
    (hs : ∀ x, ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (p x) (p x).source)
    (hi : ∀ x, ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (p x).symm (p x).target) :
    letI := chartedSpace p hc
    ∀ x : M, Function.Bijective (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x) := by
  letI := chartedSpace p hc
  have hf := smooth_to_original I p hc hi
  have hb := smooth_from_original I p hc hs
  intro x
  have hF := (hf x).mdifferentiableAt (by simp)
  have hB := (hb x).mdifferentiableAt (by simp)
  have hleft := mfderiv_comp x hB hF
  have hright := mfderiv_comp x hF hB
  simp only [Function.id_comp,mfderiv_id] at hleft hright
  have hl : Function.LeftInverse (mfderiv I 𝓘(ℝ,ℂ) (id : M → M) x)
      (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x) := by
    intro v
    exact (congrArg (fun (D : ℂ →L[ℝ] ℂ) ↦ D (show ℂ from v)) hleft).symm
  have hr : Function.RightInverse (mfderiv I 𝓘(ℝ,ℂ) (id : M → M) x)
      (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x) := by
    intro v
    exact (congrArg (fun (D : E →L[ℝ] E) ↦ D (show E from v)) hright).symm
  exact ⟨hl.injective,hr.surjective⟩

/-- Pull back the EXACT installed metric through the actual smooth identity.
Injectivity needed for positivity is proved, not supplied by the caller. -/
def transportedMetric (p : M → OpenPartialHomeomorph M ℂ)
    (hc : ∀ x, x ∈ (p x).source)
    (hs : ∀ x, ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (p x) (p x).source)
    (hi : ∀ x, ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (p x).symm (p x).target)
    (ha : ∀ x y : M, ∀ V : Set ℂ, IsOpen V → IsPreconnected V →
      V ⊆ ((p x).symm.trans (p y)).source →
      AnalyticOnNhd ℂ ((p y) ∘ (p x).symm) V ∨
        AnalyticOnNhd ℂ (((p y) ∘ (p x).symm) ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V)) :
    letI := chartedSpace p hc
    letI := IntrinsicComplexAtlas.isManifold p hc ha
    ContMDiffRiemannianMetric 𝓘(ℝ,ℂ) ∞ ℂ (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := by
  letI := chartedSpace p hc
  letI := IntrinsicComplexAtlas.isManifold p hc ha
  exact SmoothImmersiveMetricPullback.metric (I := 𝓘(ℝ,ℂ)) (I' := I)
    (installedMetric I) (id : M → M) (smooth_to_original I p hc hi)
    (fun x ↦ (identity_bijective I p hc hs hi x).1)

/-- No new metric is prescribed: the new tangent metric is the ORIGINAL
fiber metric evaluated on the TRUE identity manifold differential. -/
theorem transportedMetric_inner (p : M → OpenPartialHomeomorph M ℂ)
    (hc : ∀ x, x ∈ (p x).source)
    (hs : ∀ x, ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (p x) (p x).source)
    (hi : ∀ x, ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (p x).symm (p x).target)
    (ha : ∀ x y : M, ∀ V : Set ℂ, IsOpen V → IsPreconnected V →
      V ⊆ ((p x).symm.trans (p y)).source →
      AnalyticOnNhd ℂ ((p y) ∘ (p x).symm) V ∨
        AnalyticOnNhd ℂ (((p y) ∘ (p x).symm) ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V)) :
    letI := chartedSpace p hc
    letI := IntrinsicComplexAtlas.isManifold p hc ha
    ∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      (transportedMetric I p hc hs hi ha).inner x v w =
        metricOn I x (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x v)
          (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x w) := by
  letI := chartedSpace p hc
  letI := IntrinsicComplexAtlas.isManifold p hc ha
  intro x v w
  exact SmoothRiemannianMetricPullback.metricPullbackInner_apply (installedMetric I) (id : M → M) x v w

/-- Construct atlas AND smooth metric on its actual new tangent bundle,
with exact original metric identity and genuine tangent bijectivity. -/
theorem exists_metric_atlas [I.Boundaryless] (b : Basis (Fin 2) ℝ E) :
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
      (letI := cs;
        ∃ hm : IsManifold 𝓘(ℝ,ℂ) ∞ M, letI := hm;
        ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ,ℂ) ∞ ℂ (TangentSpace 𝓘(ℝ,ℂ) : M → Type _),
          (∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x), g.inner x v w =
            metricOn I x (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x v)
              (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x w)) ∧
          (∀ x : M, Function.Bijective (mfderiv 𝓘(ℝ,ℂ) I (id : M → M) x))) := by
  obtain ⟨p,κ,hdata,hpoint,ha⟩ :=
    IntrinsicComplexChartTransition.exists_compatible_family (M := M) I b
  have hc : ∀ x : M, x ∈ (p x).source := fun x ↦ (hdata x).1
  have hs := fun x ↦ (hdata x).2.1
  have hi := fun x ↦ (hdata x).2.2.1
  let cs := chartedSpace p hc
  refine ⟨p,κ,cs,hdata,(fun x ↦ rfl),ha,?_⟩
  letI := cs
  let hm := IntrinsicComplexAtlas.isManifold p hc ha
  letI := hm
  refine ⟨hm,transportedMetric I p hc hs hi ha,?_,?_⟩
  · exact transportedMetric_inner I p hc hs hi ha
  · exact identity_bijective I p hc hs hi

end SteklovLean.IntrinsicAtlasMetricTransport
/-- info: 'SteklovLean.IntrinsicAtlasMetricTransport.installedMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicAtlasMetricTransport.installedMetric
/-- info: 'SteklovLean.IntrinsicAtlasMetricTransport.installedMetric_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicAtlasMetricTransport.installedMetric_inner
/-- info: 'SteklovLean.IntrinsicAtlasMetricTransport.identity_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicAtlasMetricTransport.identity_bijective
/-- info: 'SteklovLean.IntrinsicAtlasMetricTransport.transportedMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicAtlasMetricTransport.transportedMetric
/-- info: 'SteklovLean.IntrinsicAtlasMetricTransport.transportedMetric_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicAtlasMetricTransport.transportedMetric_inner

/-- info: 'SteklovLean.IntrinsicAtlasMetricTransport.exists_metric_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicAtlasMetricTransport.exists_metric_atlas
