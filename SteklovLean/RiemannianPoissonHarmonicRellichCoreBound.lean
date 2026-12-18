module

public import SteklovLean.RiemannianPoissonHarmonicRellichGlobal
public import SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound
public import SteklovLean.RiemannianPoissonHarmonicRellichUniformBound
public import SteklovLean.RiemannianPoissonHarmonicRobinCore
public import SteklovLean.RiemannianRobinPrescribedH1
public import SteklovLean.RobinResponseGraphCore
public import SteklovLean.RiemannianPhysicalSmoothDensity

@[expose] public section

/-!
# Uniform Rellich control and the exact physical `H¹` domain

This file joins the geometric harmonic-lift constructor to the quantitative
Rellich estimate.  A fixed finite cover is chosen before the core datum, so
one conormal constant controls the full physical `H³⁄²` core.  The resulting
bound supplies the exact-domain criterion for the compact intrinsic DtN.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPoissonHarmonicRellichCoreBound

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition RiemannianGlobalBoundaryMeasure
open RiemannianPhysicalSobolevSpace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := RiemannianFullChartAffineWeakJet.halfSpaceBasis e

/-- Every physical `H³⁄²` core datum has a harmonic global conormal bounded
by the norm of its physical `H¹` inclusion.  The constant is independent of
the representative fields inside this one package, but is still selected
after `v`; uniformizing that constant is the remaining geometric seam. -/
theorem exists_harmonic_global_conormal_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale)
      (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      ∃ (w : RobinEnergyCompletion.Space (I e) dA ds)
        (f : M → ℝ)
        (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
        (n : Lp ℝ 2 ds) (c : ℝ),
        RobinEnergyCompletion.boundary (I e) dA ds w =
            A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n ∧
        0 ≤ c ∧
        ‖n‖ ≤ c * ‖A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (by norm_num : (1 : ℝ) ≤ 3 / 2) v‖ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    r P Q R hE scale A v
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨_w₀, w, f, G, n, _hw, hboundary, _hcorrection, hglobal,
      F, htrace⟩ :=
    RiemannianPoissonHarmonicRellichGlobal.exists_harmonic_lift_finite_rellich_with_physical_trace
      e metric C hb hcomponent hM P Q R hE scale A v
  let u := A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (by norm_num : (1 : ℝ) ≤ 3 / 2) v
  have hphysical : A.physical (by norm_num : (0 : ℝ) ≤ 1) u =
      A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v := by
    exact A.physical_inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (1 : ℝ) ≤ 3 / 2) v
  obtain ⟨c, hc, hn⟩ :=
    RiemannianPoissonHarmonicRellichEnergyBound.exists_conormal_bound_of_physical_h1
      e metric C hb F w hglobal
        (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v)
        hboundary htrace P Q R A u hphysical
  exact ⟨w, f, G, n, c, hboundary, hglobal, hc, hn⟩

/-- On every physical `H³⁄²` datum, the intrinsic operator reconstructed
from the Robin response acts by the actual global Green conormal of the
harmonic continuation constructed above.  Thus `K_g⁻¹ - I` is identified with
the weak physical Dirichlet-to-Neumann action on this core. -/
theorem exists_harmonic_global_conormal_dtn_action
    [CompactSpace M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M)
      (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∃ (w : RobinEnergyCompletion.Space (I e) dA ds)
      (f : M → ℝ)
      (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (n : Lp ℝ 2 ds)
      (hx : A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∈
        (CompactIntrinsicRobinOperator.dtn e C metric hb).domain),
      RobinEnergyCompletion.boundary (I e) dA ds w =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
      RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
        e dA ds w f G n ∧
      CompactIntrinsicRobinOperator.dtn e C metric hb
          ⟨A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v, hx⟩ = n := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨w, f, G, n, _c, hboundary, hglobal, _hc, _hn⟩ :=
    exists_harmonic_global_conormal_bound
      e metric C hb hcomponent hM P Q R hE scale A v
  have hglobal' := hglobal
  obtain ⟨_Tread, _hOnTests, _hreads, _hdiff, _hmem, _henergy, hpair,
      _hgreen⟩ := hglobal'
  let load : BoundaryL2 e C metric hb :=
    n + RobinEnergyCompletion.boundary (I e) dA ds w
  have hresponse : CompactIntrinsicRobin.response e C metric hb load =
      RobinEnergyCompletion.boundary (I e) dA ds w := by
    change RobinBoundaryResponse.response (I e) dA ds load = _
    exact RobinBoundaryResponse.response_add_conormal_eq_boundary
      (I e) dA ds n w hpair
  have hxBoundary : RobinEnergyCompletion.boundary (I e) dA ds w ∈
      (CompactIntrinsicRobinOperator.dtn e C metric hb).domain := by
    rw [← hresponse]
    exact CompactIntrinsicRobinOperator.response_mem_domain
      e C metric hb load
  have hx : A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∈
      (CompactIntrinsicRobinOperator.dtn e C metric hb).domain := by
    rw [← hboundary]
    exact hxBoundary
  refine ⟨w, f, G, n, hx, hboundary, hglobal, ?_⟩
  let K := CompactIntrinsicRobin.response e C metric hb
  have hsubtype :
      (⟨A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v, hx⟩ :
        (CompactIntrinsicRobinOperator.dtn e C metric hb).domain) =
        CompactResolverOperator.resolverValue K load := by
    apply Subtype.ext
    exact hboundary.symm.trans hresponse.symm
  rw [hsubtype]
  change CompactResolverOperator.shiftedInverse K
      (CompactResolverOperator.resolverValue K load) = n
  rw [CompactResolverOperator.shiftedInverse_apply_resolver K
    (CompactIntrinsicRobin.properties e C metric hb).2.2.2.1 load,
    hresponse]
  simp [load]

/-- The fixed-cover construction improves the pointwise result to the
quantifier order required by the exact-domain theorem: one constant controls
all physical `H³⁄²` core data. -/
theorem exists_uniform_harmonic_global_conormal_bound
    [CompactSpace M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
        ∃ (w : RobinEnergyCompletion.Space (I e) dA ds)
          (f : M → ℝ)
          (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
          (n : Lp ℝ 2 ds),
          RobinEnergyCompletion.boundary (I e) dA ds w =
              A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
          RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
            e dA ds w f G n ∧
          ‖n‖ ≤ c * ‖A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (by norm_num : (1 : ℝ) ≤ 3 / 2) v‖ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨U, hlift⟩ :=
    RiemannianPoissonHarmonicRellichGlobal.exists_uniform_harmonic_lift_finite_rellich_with_physical_trace
      e metric C hb hcomponent hM
  obtain ⟨c, hc, hbound⟩ :=
    RiemannianPoissonHarmonicRellichUniformBound.exists_conormal_bound_for_matching_fixed_family
      e metric C hb hcomponent P Q R scale A hE U
  refine ⟨c, hc, ?_⟩
  intro v
  obtain ⟨w, f, G, n, FC, hboundary, hglobal, htrace, hr, hgeometry⟩ :=
    hlift P Q R hE scale A v
  let u := A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (by norm_num : (1 : ℝ) ≤ 3 / 2) v
  have hphysical : A.physical (by norm_num : (0 : ℝ) ≤ 1) u =
      A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v :=
    A.physical_inclusion (by norm_num) (by norm_num) (by norm_num) v
  have hn := hbound FC w
    (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v) u
      hboundary hglobal htrace hphysical hr hgeometry
  exact ⟨w, f, G, n, hboundary, hglobal, hn⟩

/-- The exact-domain theorem needs only the uniform version of the package
above: one constant before all core data.  This bridge accepts existence of
one bounded harmonic global conormal for each datum, rather than demanding
an estimate for every possible representative of that datum. -/
theorem dtn_domain_eq_of_uniform_harmonic_global_conormal_bound
    [CompactSpace M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (T : BoundaryL2 e C metric hb →L[ℝ]
      A.Space (by norm_num : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical (by norm_num : (0 : ℝ) ≤ 1)).comp T =
      CompactIntrinsicRobin.response e C metric hb)
    (c : ℝ)
    (hbound :
      let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
        ⟨metric.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E
          (fun p : M ↦ TangentSpace (I e) p) :=
        ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      let _ : IsContMDiffRiemannianBundle (I e) 1 E
          (fun p : M ↦ TangentSpace (I e) p) :=
        ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
      let dA := Pointwise.riemannianMeasure (M := M)
        (I e) (b e).addHaar (b e)
      let _ : IsFiniteMeasureOnCompacts dA :=
        isFiniteMeasureOnCompacts_riemannianMeasure
          (M := M) (I e) (b e).addHaar (b e)
      let ds := boundaryMeasure e C metric hb
      let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
      ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
        ∃ (w : RobinEnergyCompletion.Space (I e) dA ds)
          (f : M → ℝ)
          (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
          (n : Lp ℝ 2 ds),
          RobinEnergyCompletion.boundary (I e) dA ds w =
              A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
          RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
            e dA ds w f G n ∧
          ‖n‖ ≤ c * ‖A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (by norm_num : (1 : ℝ) ≤ 3 / 2) v‖) :
    (CompactIntrinsicRobinOperator.dtn e C metric hb).domain =
      LinearMap.range
        (A.physical (by norm_num : (0 : ℝ) ≤ 1)).toLinearMap := by
  apply RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_bounded_green_conormal
    e metric C hb hcomponent hM P Q R hE scale A T hfactor c
  intro instMetric instContinuous dA instFinite ds instDsFinite v
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨w, f, G, n, hboundary, hglobal, hn⟩ := hbound v
  have hglobal' := hglobal
  obtain ⟨_Tread, _hOnTests, _hreads, _hdiff, _hmem, _henergy, hpair,
      _hgreen⟩ := hglobal'
  exact ⟨w, n, hboundary, hpair, hn⟩

/-- The fixed-cover Rellich construction supplies the uniform hypothesis of
the domain bridge, hence the intrinsic DtN domain is exactly physical
`H¹` whenever the chosen physical localization factors the Robin response. -/
theorem dtn_domain_eq_of_fixed_rellich
    [CompactSpace M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (T : BoundaryL2 e C metric hb →L[ℝ]
      A.Space (by norm_num : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical (by norm_num : (0 : ℝ) ≤ 1)).comp T =
      CompactIntrinsicRobin.response e C metric hb) :
    (CompactIntrinsicRobinOperator.dtn e C metric hb).domain =
      LinearMap.range
        (A.physical (by norm_num : (0 : ℝ) ≤ 1)).toLinearMap := by
  obtain ⟨c, _hc, hbound⟩ :=
    exists_uniform_harmonic_global_conormal_bound
      e metric C hb hcomponent hM P Q R hE scale A
  exact dtn_domain_eq_of_uniform_harmonic_global_conormal_bound
    e metric C hb hcomponent hM P Q R hE scale A T hfactor c hbound

/-- Intrinsic geometry constructs the response lift into every prescribed
physical localization, so the compact intrinsic DtN has exact physical
`H¹` domain without any additional analytic premise. -/
theorem dtn_domain_eq_physical_h1
    [CompactSpace M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale) :
    (CompactIntrinsicRobinOperator.dtn e C metric hb).domain =
      LinearMap.range
        (A.physical (by norm_num : (0 : ℝ) ≤ 1)).toLinearMap := by
  obtain ⟨T, hfactor⟩ :=
    RiemannianRobinPrescribedH1.exists_operator
      e metric C hb hcomponent A
  exact dtn_domain_eq_of_fixed_rellich
    e metric C hb hcomponent hM P Q R hE scale A T hfactor

/-- Intrinsic geometry therefore supplies a bounded physical conormal on the
whole `H¹` boundary space, with both the Robin response identity and the exact
unbounded DtN action.  No reverse estimate remains in the statement. -/
theorem exists_physical_conormal_dtn_action
    [CompactSpace M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale) :
    ∃ N : A.Space (by norm_num : (0 : ℝ) ≤ 1) →L[ℝ]
        BoundaryL2 e C metric hb,
      (∀ v,
        CompactIntrinsicRobin.response e C metric hb
            (N v + A.physical (by norm_num : (0 : ℝ) ≤ 1) v) =
          A.physical (by norm_num : (0 : ℝ) ≤ 1) v) ∧
      ∀ v, ∃ hv : A.physical (by norm_num : (0 : ℝ) ≤ 1) v ∈
          (CompactIntrinsicRobinOperator.dtn e C metric hb).domain,
        CompactIntrinsicRobinOperator.dtn e C metric hb
          ⟨A.physical (by norm_num : (0 : ℝ) ≤ 1) v, hv⟩ = N v := by
  let h1 : (0 : ℝ) ≤ 1 := by norm_num
  let instV : NormedSpace ℝ (A.Space h1) := inferInstance
  let emb := A.physical h1
  let K := CompactIntrinsicRobin.response e C metric hb
  obtain ⟨T, hfactor⟩ :=
    RiemannianRobinPrescribedH1.exists_operator
      e metric C hb hcomponent A
  have hdomain := dtn_domain_eq_of_fixed_rellich
    e metric C hb hcomponent hM P Q R hE scale A T hfactor
  have hsurj : Function.Surjective T :=
    (CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_iff_surjective
      e C metric hb A T hfactor).mp hdomain
  have hK : Function.Injective K :=
    (CompactIntrinsicRobin.properties e C metric hb).2.2.2.1
  have hT : Function.Injective T :=
    @DenseCoreRobinSurjectivity.lift_injective
      (A.Space h1) (BoundaryL2 e C metric hb)
      inferInstance instV inferInstance inferInstance
      emb T K hfactor hK
  let N : A.Space h1 →L[ℝ] BoundaryL2 e C metric hb :=
    @RobinResponseGraphCore.conormal
      (A.Space h1) (BoundaryL2 e C metric hb)
      inferInstance instV inferInstance inferInstance inferInstance inferInstance
      emb T hT hsurj
  refine ⟨N, ?_, ?_⟩
  · intro v
    exact @RobinResponseGraphCore.response_conormal_add_emb
      (A.Space h1) (BoundaryL2 e C metric hb)
      inferInstance instV inferInstance inferInstance inferInstance inferInstance
      emb T K hfactor hT hsurj v
  · intro v
    let hv := @RobinResponseGraphCore.emb_mem_shiftedInverse_domain
      (A.Space h1) (BoundaryL2 e C metric hb)
      inferInstance instV inferInstance inferInstance inferInstance inferInstance
      emb T K (A.physical_injective h1) hfactor hsurj v
    refine ⟨hv, ?_⟩
    change CompactResolverOperator.shiftedInverse K ⟨emb v, hv⟩ = N v
    exact @RobinResponseGraphCore.shiftedInverse_emb_eq_conormal
      (A.Space h1) (BoundaryL2 e C metric hb)
      inferInstance instV inferInstance inferInstance inferInstance inferInstance
      emb T K (A.physical_injective h1) hfactor hK hT hsurj v

/-- The bounded physical conormal with the Robin identity and exact DtN
action is unique.  In particular, any independently constructed Green
conormal is this operator as soon as it satisfies the response equation. -/
theorem existsUnique_physical_conormal_dtn_action
    [CompactSpace M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale) :
    ∃! N : A.Space (by norm_num : (0 : ℝ) ≤ 1) →L[ℝ]
        BoundaryL2 e C metric hb,
      (∀ v,
        CompactIntrinsicRobin.response e C metric hb
            (N v + A.physical (by norm_num : (0 : ℝ) ≤ 1) v) =
          A.physical (by norm_num : (0 : ℝ) ≤ 1) v) ∧
      ∀ v, ∃ hv : A.physical (by norm_num : (0 : ℝ) ≤ 1) v ∈
          (CompactIntrinsicRobinOperator.dtn e C metric hb).domain,
        CompactIntrinsicRobinOperator.dtn e C metric hb
          ⟨A.physical (by norm_num : (0 : ℝ) ≤ 1) v, hv⟩ = N v := by
  let h1 : (0 : ℝ) ≤ 1 := by norm_num
  let instV : NormedSpace ℝ (A.Space h1) := inferInstance
  obtain ⟨N, hresponse, hdtn⟩ := exists_physical_conormal_dtn_action
    e metric C hb hcomponent hM P Q R hE scale A
  refine ⟨N, ⟨hresponse, hdtn⟩, ?_⟩
  intro D hD
  exact @RobinResponseGraphCore.conormal_unique_of_response
    (A.Space h1) (BoundaryL2 e C metric hb)
    inferInstance instV inferInstance inferInstance inferInstance inferInstance
    (A.physical h1)
    (CompactIntrinsicRobin.response e C metric hb)
    (CompactIntrinsicRobin.properties e C metric hb).2.2.2.1
    D N hD.1 hresponse

set_option synthInstance.maxHeartbeats 300000 in
/-- The physical `H³⁄²` range is a graph core of the intrinsic DtN.  The
proof uses the exact `H¹` domain to make the prescribed Robin lift a bounded
equivalence, then transports ordinary `H³⁄² → H¹` density to graph density. -/
theorem dtn_hasCore_physical_threeHalf
    [CompactSpace M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale) :
    (CompactIntrinsicRobinOperator.dtn e C metric hb).HasCore
      (LinearMap.range
        (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2)).toLinearMap) := by
  let h1 : (0 : ℝ) ≤ 1 := by norm_num
  let h32 : (0 : ℝ) ≤ 3 / 2 := by norm_num
  let hle : (1 : ℝ) ≤ 3 / 2 := by norm_num
  let instV : NormedSpace ℝ (A.Space h1) := inferInstance
  let instB : NormedSpace ℝ (A.Space h32) := inferInstance
  obtain ⟨T, hfactor⟩ :=
    RiemannianRobinPrescribedH1.exists_operator
      e metric C hb hcomponent A
  have hdomain := dtn_domain_eq_of_fixed_rellich
    e metric C hb hcomponent hM P Q R hE scale A T hfactor
  have hsurj : Function.Surjective T :=
    (CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_iff_surjective
      e C metric hb A T hfactor).mp hdomain
  have hK : Function.Injective (CompactIntrinsicRobin.response e C metric hb) :=
    (CompactIntrinsicRobin.properties e C metric hb).2.2.2.1
  have hT : Function.Injective T :=
    @DenseCoreRobinSurjectivity.lift_injective
      (A.Space h1) (BoundaryL2 e C metric hb)
      inferInstance instV inferInstance inferInstance
      (A.physical h1) T (CompactIntrinsicRobin.response e C metric hb)
      hfactor hK
  exact @RobinResponseGraphCore.shiftedInverse_hasCore_of_dense
    (A.Space h1) (BoundaryL2 e C metric hb)
    inferInstance instV inferInstance inferInstance inferInstance inferInstance
    (A.physical h1) T (CompactIntrinsicRobin.response e C metric hb)
    (A.physical_injective h1) hfactor hK hT hsurj
    (CompactIntrinsicRobinOperator.dtn_isSelfAdjoint
      e C metric hb hcomponent).isClosed
    (A.Space h32) inferInstance instB
    (A.physical h32) (A.physical_injective h32)
    (A.inclusion h1 h32 hle)
    (RiemannianPhysicalSobolevDensity.denseRange_inclusion e C metric hb A)
    (fun v ↦ (A.physical_inclusion h1 h32 hle v).symm)

set_option synthInstance.maxHeartbeats 300000 in
/-- Literal globally smooth physical boundary data form a graph core of the
intrinsic DtN.  Smoothness means that the genuine boundary `L²` class has a
globally `C∞` representative on the manifold. -/
theorem dtn_hasCore_smoothPhysical
    [CompactSpace M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (h32 : (0 : ℝ) ≤ 3 / 2) :
    (CompactIntrinsicRobinOperator.dtn e C metric hb).HasCore
      (LinearMap.range
        ((A.physical h32).comp
          (RiemannianPhysicalSmoothDensity.smoothSubmodule
            e C metric hb A h32).subtypeL).toLinearMap) := by
  let h1 : (0 : ℝ) ≤ 1 := by norm_num
  let hle : (1 : ℝ) ≤ 3 / 2 := by norm_num
  let instW : NormedSpace ℝ (A.Space h32) := inferInstance
  let B := RiemannianPhysicalSmoothDensity.smoothSubmodule e C metric hb A h32
  let instV : NormedSpace ℝ (A.Space h1) := inferInstance
  let instB : NormedSpace ℝ B := @NormedSpace.mk ℝ B
    inferInstance inferInstance B.module (fun c b ↦ by
      change ‖c • (b : A.Space h32)‖ ≤ ‖c‖ * ‖(b : A.Space h32)‖
      exact instW.norm_smul_le c b)
  obtain ⟨T, hfactor⟩ :=
    RiemannianRobinPrescribedH1.exists_operator
      e metric C hb hcomponent A
  have hdomain := dtn_domain_eq_of_fixed_rellich
    e metric C hb hcomponent hM P Q R hE scale A T hfactor
  have hsurj : Function.Surjective T :=
    (CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_iff_surjective
      e C metric hb A T hfactor).mp hdomain
  have hK : Function.Injective (CompactIntrinsicRobin.response e C metric hb) :=
    (CompactIntrinsicRobin.properties e C metric hb).2.2.2.1
  have hT : Function.Injective T :=
    @DenseCoreRobinSurjectivity.lift_injective
      (A.Space h1) (BoundaryL2 e C metric hb)
      inferInstance instV inferInstance inferInstance
      (A.physical h1) T (CompactIntrinsicRobin.response e C metric hb)
      hfactor hK
  have hdB : DenseRange B.subtype :=
    (RiemannianPhysicalSmoothDensity.dense_smoothSubmodule
      e C metric hb A h32).denseRange_val
  have hd : DenseRange ((A.inclusion h1 h32 hle).comp B.subtypeL) := by
    exact (RiemannianPhysicalSobolevDensity.denseRange_inclusion
      e C metric hb A).comp hdB (A.inclusion h1 h32 hle).continuous
  exact @RobinResponseGraphCore.shiftedInverse_hasCore_of_dense
    (A.Space h1) (BoundaryL2 e C metric hb)
    inferInstance instV inferInstance inferInstance inferInstance inferInstance
    (A.physical h1) T (CompactIntrinsicRobin.response e C metric hb)
    (A.physical_injective h1) hfactor hK hT hsurj
    (CompactIntrinsicRobinOperator.dtn_isSelfAdjoint
      e C metric hb hcomponent).isClosed
    B inferInstance instB
    ((A.physical h32).comp B.subtypeL)
    (fun _ _ h ↦ Subtype.ext ((A.physical_injective h32) h))
    ((A.inclusion h1 h32 hle).comp B.subtypeL) hd
    (fun b ↦ (A.physical_inclusion h1 h32 hle b).symm)

end SteklovLean.RiemannianPoissonHarmonicRellichCoreBound

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.exists_harmonic_global_conormal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.exists_harmonic_global_conormal_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.exists_harmonic_global_conormal_dtn_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.exists_harmonic_global_conormal_dtn_action

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.dtn_domain_eq_of_uniform_harmonic_global_conormal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.dtn_domain_eq_of_uniform_harmonic_global_conormal_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.exists_uniform_harmonic_global_conormal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.exists_uniform_harmonic_global_conormal_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.dtn_domain_eq_of_fixed_rellich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.dtn_domain_eq_of_fixed_rellich

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.exists_physical_conormal_dtn_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.exists_physical_conormal_dtn_action

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.existsUnique_physical_conormal_dtn_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.existsUnique_physical_conormal_dtn_action

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.dtn_domain_eq_physical_h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.dtn_domain_eq_physical_h1

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.dtn_hasCore_physical_threeHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.dtn_hasCore_physical_threeHalf

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.dtn_hasCore_smoothPhysical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCoreBound.dtn_hasCore_smoothPhysical
