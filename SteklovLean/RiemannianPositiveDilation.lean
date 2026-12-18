module

public import SteklovLean.RiemannianSmallBeltramiSolution
public import SteklovLean.DilationL2Source
public import SteklovLean.BeltramiL2Resolvent
public import SteklovLean.BeltramiDistributionCompatibility
public import SteklovLean.BeltramiTemperedPrimitive
public import SteklovLean.BeltramiLocalH1Potential
public import SteklovLean.RiemannianBeltramiCoefficient
public import SteklovLean.BasisPairJacobian
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.RiemannianPositiveDilation
open ClosableManifold RiemannianBeltramiCoefficient BeltramiL2Resolvent
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (b : Basis (Fin 2) ℝ E) (c : M)



open RiemannianSmallBeltramiSolution

/-- Original arbitrary metric constructs actual normalized solution with a
strictly positive continuous affine x field, preserving exact local normalized
metric coefficient. Classical scalar derivative identification remains separate. -/
theorem exists_positive_solution {x : E} (hx : x ∈ ClosableManifold.chartU I c)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (h00 : RiemannianHarmonicConformalChart.coefficient I b c x 0 0 ≠ 0)
      (t : ℝ) (m : 𝓢(ℂ,ℂ)) (h : PlaneL2) (g : ℂ →ᵇ ℂ),
      0 < t ∧ t < ρ ∧ HasCompactSupport (m : ℂ → ℂ) ∧
      BeltramiH2Multiplication.bound m < 1 ∧ DilationL2Source.affineEstimate m < 1 ∧
      ((m : ℂ → ℂ) =ᶠ[𝓝 0] (fun z : ℂ ↦ DetOneBeltrami.mu
        (FrozenSmallBeltrami.normalized (RiemannianHarmonicConformalChart.coefficient I b c)
          x (x + (normalizer I b c x h00).symm (t • z))))) ∧
      MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume ∧
      ((h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1+beurling h z))) ∧
      (∀ φ : 𝓢(ℂ,ℂ), (Lp.toTemperedDistribution (BeltramiDistributionCompatibility.xField h)) φ =
        ∫ z : ℂ, φ z * g z) ∧ (∀ z : ℂ, 0 < 1 + (g z).re) ∧
      (∀ h' : PlaneL2,
        ((h' : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1+beurling h' z))) → h'=h) := by
  let A := RiemannianHarmonicConformalChart.coefficient I b c
  have hsource : (extChartAt I c).symm x ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using
      (extChartAt I c).map_target (ClosableManifold.chartU_subset_target I c hx)
  have hp : (A x).PosDef := RiemannianChartFlux.flux_posDef I b c _ hsource
  have hs := RiemannianChartFlux.fluxCoeff_symm I b c ((extChartAt I c).symm x) 1 0
  have hd := RiemannianChartFlux.det_fluxMatrix I b c _ hsource
  have h00 : A x 0 0 ≠ 0 := hp.diag_pos.ne'
  obtain ⟨ν,hν,hνc,hνU,he,hb⟩ := FrozenSmallBeltrami.exists_small_extension
    (ClosableManifold.isOpen_chartU I c) hx
    (RiemannianHarmonicConformalChart.coefficient_smooth I b c) hs hd hp.diag_pos
    (by norm_num : (0:ℝ)<1)
  have hn : FrozenSmallBeltrami.normalized A x x = 1 :=
    ConjugateMetricMatrix.boundaryNormalizer_normalized (A x) hs hd hp.diag_pos
  have hν0 : ν x = 0 := by
    have hh : ν x = DetOneBeltrami.mu (FrozenSmallBeltrami.normalized A x x) := he.self_of_nhds
    rw [hn] at hh
    exact hh.trans (by apply Complex.ext <;> simp [DetOneBeltrami.mu])
  let L := normalizer I b c x h00
  let f : ℂ → ℂ := fun z ↦ ν (x + L.symm z)
  have hf : ContDiff ℝ ∞ f := hν.comp (contDiff_const.add L.symm.contDiff)
  have hf0 : f 0=0 := by simpa [f] using hν0
  obtain ⟨η,hη,hηc,hηs,hηone,hηrange⟩ :=
    ConformalMetricPatching.exists_contDiff_cutoff_one_on_compact_subset_open_Icc
      (isCompact_singleton (x := (0:ℂ))) (Metric.isOpen_ball : IsOpen (Metric.ball (0:ℂ) 2))
      (by simp)
  let χ : ℂ → ℂ := fun z ↦ (η z : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hη
  have hχc : HasCompactSupport χ := hηc.comp_left (g := (Complex.ofReal : ℝ → ℂ)) (by simp)
  have hχone : χ =ᶠ[𝓝 0] (fun _ ↦ (1:ℂ)) := by
    have hh : ∀ᶠ z : ℂ in 𝓝 0, η z=1 := by simpa only [nhdsSet_singleton] using hηone
    filter_upwards [hh] with z hz
    change (η z : ℂ)=1
    rw [hz]
    rfl
  obtain ⟨t,ht,htρ,htq,htsmall⟩ := DilationL2Source.exists_good_scale hχ hf hχc hf0 hρ
  let m := FixedSupportDilation.schwartz χ f hχ hf hχc t
  have hmc : HasCompactSupport (m : ℂ → ℂ) := hχc.mul_right (f' := fun z : ℂ ↦ f (t • z))
  have hm := FixedSupportDilation.agrees_near_zero hχ hf hχc hχone t
  have htend : Tendsto (fun z : ℂ ↦ x + L.symm (t • z)) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun z : ℂ ↦ x + L.symm (t • z)) := by fun_prop
    simpa using (hc.continuousAt (x := (0:ℂ))).tendsto
  have hmatch := he.comp_tendsto htend
  obtain ⟨h,g,hsolve,hrep,hpos,hu⟩ :=
    BeltramiNormalizedH2Resolvent.exists_positive_affine m hmc htq htsmall
  obtain ⟨h2,he2,⟨hh2,hb2⟩,hu2⟩ := BeltramiNormalizedH2Resolvent.exists_normalized m hmc htq
  have heqh : h2=h := hu h2 he2
  rw [heqh] at hh2
  exact ⟨h00,t,m,h,g,ht,htρ,hmc,htq,htsmall,hm.trans hmatch,hh2,hsolve,hrep,hpos,hu⟩
end SteklovLean.RiemannianPositiveDilation
/-- info: 'SteklovLean.RiemannianPositiveDilation.exists_positive_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPositiveDilation.exists_positive_solution
