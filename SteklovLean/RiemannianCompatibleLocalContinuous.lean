module

public import SteklovLean.RiemannianCompatibleInteriorChartCutoff
public import SteklovLean.CompactWeakHaarContinuous
public import SteklovLean.BoundaryWeakUniqueness
public import SteklovLean.PhysicalC1Patching
public import SteklovLean.MeasureFinite

@[expose] public section

/-!
# Local continuous representatives for intrinsic compatible weak W22 fields

The intrinsic Riemannian weak carrier already supplies genuine local weak
second derivatives in every full chart.  A compactly supported smooth cutoff
turns these into a global weak H2 jet.  The two-dimensional Sobolev embedding
then constructs a continuous representative.  No immersion and no regularity
of the original representative are assumed.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCompatibleLocalContinuous

open GenuineWeakW22 InvariantWeakW22 WeakDeriv ClosableManifold ChartLocalH2
open RiemannianCompatibleInteriorChartCutoff
open BoundaryInteriorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
  (n : ℕ) (ψ : E → ℝ)

variable (u : RiemannianCompatibleWeakW22.CompatibleWeakW22
  I μ b rho δ hE (C.fullAtlas I))

/-- A smooth compact cutoff of an intrinsic compatible weak scalar has an
actual continuous representative on the whole chart model. -/
theorem exists_continuous_cutoff (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ WeakW22Atlas.testDomain I (C.fullAtlas I) n) :
    ∃ v : E → ℝ, Continuous v ∧
      chartRep I (C.centres n)
        (scalar I μ b rho δ hE C n ψ u) =ᵐ[μ] v := by
  let f0 := chartRep I (C.centres n) (scalar I μ b rho δ hE C n ψ u)
  let g0 := first I μ b rho δ hE C n ψ u
  let h0 := fun i : Fin 2 ↦ second I μ b rho δ hE C n ψ u i i
  have H := global_jet I μ b rho δ hE C n ψ u hψ hψc hs
  let f : Lp ℝ 2 μ := H.2.1.toLp f0
  let g : Fin 2 → Lp ℝ 2 μ := fun i ↦ (H.2.2.1 i).toLp (g0 i)
  let h : Fin 2 → Lp ℝ 2 μ := fun i ↦ (H.2.2.2 i i).toLp (h0 i)
  have hf : f0 =ᵐ[μ] (f : E → ℝ) := H.2.1.coeFn_toLp.symm
  have hg (i : Fin 2) : g0 i =ᵐ[μ] (g i : E → ℝ) := (H.2.2.1 i).coeFn_toLp.symm
  have hh (i : Fin 2) : h0 i =ᵐ[μ] (h i : E → ℝ) := (H.2.2.2 i i).coeFn_toLp.symm
  have hw (i : Fin 2) : HasWeakSecondLineDerivAtOnLocallyL2 μ
      f (g i) (h i) (b i) (b i) univ :=
    ((H.1 i i).congr hf (hg i) (hh i)).toOnLocallyL2
      (Lp.memLp f) (Lp.memLp (g i)) (Lp.memLp (h i))
  have hzero0 : ∀ x ∉ tsupport ψ, f0 x = 0 := by
    intro x hx
    have he : f0 = fun z ↦ ψ z *
        chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn z :=
      chartRep_chartPush_mul I (C.centres n) ψ _
    rw [he]
    simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hzero1 (i : Fin 2) : ∀ x ∉ tsupport ψ, g0 i x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun hx' ↦ hx (LocalWeakSecondCutoff.tsupport_first _ _ _ _ hx'))
  have hzero2 (i : Fin 2) : ∀ x ∉ tsupport ψ, h0 i x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun hx' ↦ hx (LocalWeakSecondCutoff.tsupport_second _ _ _ _ _ _ _ hx'))
  have hz : ∀ᵐ x ∂μ, x ∉ tsupport ψ →
      f x = 0 ∧ (∀ i, g i x = 0) ∧ ∀ i, h i x = 0 := by
    have hga : ∀ᵐ x ∂μ, ∀ i, g0 i x = g i x := ae_all_iff.mpr hg
    have hha : ∀ᵐ x ∂μ, ∀ i, h0 i x = h i x := ae_all_iff.mpr hh
    filter_upwards [hf, hga, hha] with x hfx hgx hhx hx
    exact ⟨hfx ▸ hzero0 x hx, fun i ↦ (hgx i) ▸ hzero1 i x hx,
      fun i ↦ (hhx i) ▸ hzero2 i x hx⟩
  obtain ⟨v, hv, hev⟩ := CompactWeakHaarContinuous.exists_continuous_ae μ b
    f g h hψc hz hw
  exact ⟨v, hv, hf.trans hev⟩

/-- At every point of an intrinsic full-chart test domain, every compatible
weak scalar agrees almost everywhere on a fixed smaller neighborhood with a
continuous function of the chart variables. -/
theorem exists_local_continuous_raw {z : E}
    (hz : z ∈ WeakW22Atlas.testDomain I (C.fullAtlas I) n) :
    ∃ U : Set E, IsOpen U ∧ z ∈ U ∧
      U ⊆ WeakW22Atlas.testDomain I (C.fullAtlas I) n ∧
      ∀ u : RiemannianCompatibleWeakW22.CompatibleWeakW22
          I μ b rho δ hE (C.fullAtlas I),
        ∃ v : E → ℝ, Continuous v ∧
          ∀ᵐ y ∂μ, y ∈ U →
            chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn y = v y := by
  have hD : IsOpen (WeakW22Atlas.testDomain I (C.fullAtlas I) n) := isOpen_interior
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hz)
  let ψ : ContDiffBump z :=
    { rIn := r / 8, rOut := r / 4,
      rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hs : tsupport (ψ : E → ℝ) ⊆ WeakW22Atlas.testDomain I (C.fullAtlas I) n := by
    rw [ψ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [ψ]; linarith)).trans hball
  refine ⟨Metric.ball z (r / 8), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity),
    (Metric.ball_subset_ball (by linarith)).trans hball, ?_⟩
  intro u
  obtain ⟨v, hv, hev⟩ := exists_continuous_cutoff I μ b rho δ hE C n
    (ψ : E → ℝ) u ψ.contDiff ψ.hasCompactSupport hs
  refine ⟨v, hv, ?_⟩
  filter_upwards [hev] with y hy hyU
  have hψy : (ψ : E → ℝ) y = 1 := by
    exact ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hyU)
  have hyD := ((Metric.ball_subset_ball (by linarith)).trans hball) hyU
  have hyt : y ∈ (extChartAt I (C.centres n)).target := by
    rw [WeakW22Atlas.testDomain, C.modelPatch_fullAtlas I n] at hyD
    exact interior_subset hyD
  have hys : (extChartAt I (C.centres n)).symm y ∈
      (extChartAt I (C.centres n)).source := (extChartAt I (C.centres n)).map_target hyt
  have hscalar := scalar_eq_of_one I μ b rho δ hE C n (ψ : E → ℝ) u hys
    (by simpa only [(extChartAt I (C.centres n)).right_inv hyt] using hψy)
  have hrep : chartRep I (C.centres n)
      (scalar I μ b rho δ hE C n (ψ : E → ℝ) u) y =
      chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn y := by
    have hyc : y ∈ chartU I (C.centres n) :=
      CompactChartL2Transport.testDomain_subset_chartU I (C.fullAtlas I) n hyD
    rw [ClosableManifold.chartRep_eq_of_mem I (C.centres n) _ hyc,
      ClosableManifold.chartRep_eq_of_mem I (C.centres n) _ hyc]
    exact hscalar
  exact hrep.symm.trans hy

/-- Every interior physical point has a neighborhood on which each intrinsic
compatible weak scalar has a continuous representative for its original
weighted value measure. -/
theorem exists_local_continuous_physical {p : M} (hp : I.IsInteriorPoint p) :
    ∃ S : Set M, IsOpen S ∧ p ∈ S ∧ S ⊆ I.interior M ∧
      ∀ u : RiemannianCompatibleWeakW22.CompatibleWeakW22
          I μ b rho δ hE (C.fullAtlas I),
        ∃ f : M → ℝ, ContinuousOn f S ∧
          ∀ᵐ q ∂MS.mu0 I μ b rho δ, q ∈ S →
            (InvariantWeakW22T.raw I μ b u.1).fn q = f q := by
  obtain ⟨n, hn⟩ := C.cover p
  let c := C.centres n
  have hz : extChartAt I c p ∈ WeakW22Atlas.testDomain I (C.fullAtlas I) n := by
    rw [C.testDomain_fullAtlas I n]
    exact (mem_chartU_iff_isInteriorPoint I c p hn).mpr hp
  obtain ⟨U, hU, hpU, hUD, hrep⟩ :=
    exists_local_continuous_raw I μ b rho δ hE C n hz
  let S := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' U
  have hS : IsOpen S := (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) hU
  have hSI : S ⊆ I.interior M := by
    rintro q ⟨hqs, hqU⟩
    apply (mem_chartU_iff_isInteriorPoint I c q hqs).mp
    have H := hUD hqU
    rwa [C.testDomain_fullAtlas I n] at H
  refine ⟨S, hS, ⟨hn, hpU⟩, hSI, ?_⟩
  intro u
  obtain ⟨v, hv, hev⟩ := hrep u
  refine ⟨v ∘ extChartAt I c,
    hv.comp_continuousOn ((continuousOn_extChartAt c).mono inter_subset_left), ?_⟩
  have H : ∀ᵐ q ∂(MS.mu0 I μ b rho δ).restrict (extChartAt I c).source,
      q ∈ S → (InvariantWeakW22T.raw I μ b u.1).fn q = v (extChartAt I c q) := by
    apply BoundaryWeakUniqueness.ae_weighted_source_of_ae_interior_chart
      I μ b c (Pointwise.wt rho (2 * δ))
    filter_upwards [hev] with y hy hyC hyS
    have he := (extChartAt I c).right_inv hyC.1
    have hyU : y ∈ U := by
      have H : extChartAt I c ((extChartAt I c).symm y) ∈ U := hyS.2
      rwa [he] at H
    have hyr := hy hyU
    rw [ClosableManifold.chartRep_eq_of_mem I c _ hyC] at hyr
    simpa only [he] using hyr
  have H' := (ae_restrict_iff' (isOpen_extChartAt_source c).measurableSet).mp H
  filter_upwards [H'] with q hq hqS
  exact hq hqS.1 hqS

/-- The local representatives glue to one continuous representative on the
whole physical interior.  Its almost-everywhere equality is global because
the manifold boundary has zero weighted Riemannian measure. -/
theorem exists_global_continuous_interior (hrho : Continuous rho)
    (hpos : ∀ p, 0 < rho p) :
    ∀ u : RiemannianCompatibleWeakW22.CompatibleWeakW22
        I μ b rho δ hE (C.fullAtlas I),
      ∃ f : M → ℝ, ContinuousOn f (I.interior M) ∧
        (InvariantWeakW22T.raw I μ b u.1).fn =ᵐ[MS.mu0 I μ b rho δ] f := by
  intro u
  let _ : Measure.IsOpenPosMeasure (MS.mu0 I μ b rho δ) :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_withDensity_wt
      I μ b hrho hpos (2 * δ)
  obtain ⟨f, hf, he⟩ := PhysicalC1Patching.exists_global_continuous
    (MS.mu0 I μ b rho δ) (U := I.interior M)
      (s := (InvariantWeakW22T.raw I μ b u.1).fn) (by
        intro p hp
        obtain ⟨S, hS, hpS, hSI, hrep⟩ :=
          exists_local_continuous_physical I μ b rho δ hE C hp
        obtain ⟨r, hr, hae⟩ := hrep u
        exact ⟨S, hS, hpS, hSI, r, hr,
          (ae_restrict_iff' hS.measurableSet).mpr hae⟩)
  refine ⟨f, hf, ?_⟩
  filter_upwards [ae_imp_of_ae_restrict he,
    BoundaryInteriorAtlas.ae_isInteriorPoint I μ b
      (Pointwise.wt rho (2 * δ))] with p hp hi
  exact hp hi

end SteklovLean.RiemannianCompatibleLocalContinuous

section AxiomCheck

/-- info: 'SteklovLean.RiemannianCompatibleLocalContinuous.exists_continuous_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleLocalContinuous.exists_continuous_cutoff

/-- info: 'SteklovLean.RiemannianCompatibleLocalContinuous.exists_local_continuous_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleLocalContinuous.exists_local_continuous_raw

/-- info: 'SteklovLean.RiemannianCompatibleLocalContinuous.exists_local_continuous_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleLocalContinuous.exists_local_continuous_physical

/-- info: 'SteklovLean.RiemannianCompatibleLocalContinuous.exists_global_continuous_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleLocalContinuous.exists_global_continuous_interior

end AxiomCheck
