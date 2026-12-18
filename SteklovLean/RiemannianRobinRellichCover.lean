module

public import SteklovLean.RiemannianRobinFixedConormalTrace
public import SteklovLean.OriginalRobinRellichCover
public import SteklovLean.RiemannianBoundarySmallFluxCover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinRellichCover
open FullChartAffineWeakJet RiemannianGlobalBoundaryMeasure RiemannianBoundaryLength
open RiemannianChartFlux BoundaryInteriorAtlas
open RiemannianGradient FullChartBoundaryParameter WeakW12LocalTraceClassical
open AffineHaarWeakTransport InvariantFieldChartLimits
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open FullChartFiniteBoundaryCover RiemannianBoundaryFrozenNormalizer
open OriginalRobinRellichCover (point)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e


/-- Shrink the existing small-flux patch inside a prescribed fixed Robin
unit region. Its chart and center stay the same, so all absorption constants
and the frozen physical metric are retained. -/
theorem exists_patch (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p)) (C : CountableChartCover (M := M) I)
    (O : OriginalRobinFixedH2Regularity.Point (M := M) e → Set CoordinatePlane)
    (hO : ∀ q, IsOpen (O q))
    (hcenter : ∀ q, (affine (coordinateFrame e) (-coordinateFrame e q.coordinate)) q.coordinate ∈ O q)
    {p : M} (hp : p ∈ (I).boundary M) :
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ (P : Patch I C) (err : ℝ), P.anchor.val = p ∧
      (∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1) ∧ 0 ≤ err ∧
      (∀ y ∈ P.buffer, ∀ i j : Fin 2,
        ‖boundaryFluxMatrixAt e C P y i j - frozenBoundaryFluxMatrix e C P i j‖ ≤ err) ∧
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2 ∧
      ∀ y ∈ P.buffer,
        (affine (coordinateFrame e) (-coordinateFrame e (point e C P).coordinate)) y ∈ O (point e C P) := by
  intro instMetric instContinuous
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨P0, err, hP0, _hcut, herr, hclose, hsmall⟩ :=
    RiemannianBoundarySmallFluxCover.exists_patch_at_small_flux_bounded e C hp
  let q := point e C P0
  let T := affine (coordinateFrame e) (-coordinateFrame e q.coordinate)
  have hbuffer : P0.buffer ∈ 𝓝[range I] P0.modelPoint := by
    have hu := P0.cutoff_one_on_core P0.anchor.val (P0.region_subset_core P0.anchor_mem_region)
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hry
    exact P0.support_range ⟨subset_tsupport P0.cutoff (by change P0.cutoff y ≠ 0; rw [hy]; norm_num), hry⟩
  let W := P0.buffer ∩ T ⁻¹' O q
  have hW : W ∈ 𝓝[range I] P0.modelPoint :=
    inter_mem hbuffer (nhdsWithin_le_nhds (((hO q).preimage T.continuous).mem_nhds (hcenter q)))
  have hpSource : p ∈ (extChartAt I (C.centres P0.chartIndex)).source := by
    rw [← hP0]
    exact P0.core_subset_source (P0.region_subset_core P0.anchor_mem_region)
  have hzEq : P0.modelPoint = extChartAt I (C.centres P0.chartIndex) p := by
    simp only [Patch.modelPoint, hP0]
  obtain ⟨P, hPa, hPi, hPW, hPcut⟩ := exists_patch_at_buffer_subset_bounded
    I C hp P0.chartIndex hpSource (W := W) (by rw [← hzEq]; exact hW)
  have hvar (y : E) : boundaryFluxMatrixAt e C P y = boundaryFluxMatrixAt e C P0 y := by
    simp only [boundaryFluxMatrixAt, hPi]
  have hfreeze : frozenBoundaryFluxMatrix e C P = frozenBoundaryFluxMatrix e C P0 := by
    apply Matrix.ext
    intro i j
    simp only [frozenBoundaryFluxMatrix, Patch.modelPoint, hPi, hPa, hP0]
  have hpoint : point e C P = point e C P0 := by
    simp only [point, Patch.modelPoint, hPi, hPa, hP0]
  refine ⟨P, err, hPa, hPcut, herr, ?_, ?_, ?_⟩
  · intro y hy i j
    rw [hvar, hfreeze]
    exact hclose y (hPW hy).1 i j
  · rw [hfreeze]
    exact hsmall
  · intro y hy
    rw [hpoint]
    exact (hPW hy).2

/-- A finite physical boundary cover whose entire compact buffers lie
inside the prescribed fixed unit regions, with the existing Rellich
absorption hypotheses. This construction has no load parameter. -/
theorem exists_finite_cover (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p)) (C : CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (O : OriginalRobinFixedH2Regularity.Point (M := M) e → Set CoordinatePlane)
    (hO : ∀ q, IsOpen (O q))
    (hcenter : ∀ q, (affine (coordinateFrame e) (-coordinateFrame e q.coordinate)) q.coordinate ∈ O q) :
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ (N : ℕ) (P : Fin N → Patch I C) (err : Fin N → ℝ),
      (∀ p ∈ (I).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧ (∀ i, 0 ≤ err i) ∧
      (∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C (P i) y k l - frozenBoundaryFluxMatrix e C (P i) k l‖ ≤ err i) ∧
      (∀ i, WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C (P i)) * err i) ≤ 1 / 2) ∧
      ∀ i y, y ∈ (P i).buffer →
        (affine (coordinateFrame e) (-coordinateFrame e (point e C (P i)).coordinate)) y ∈ O (point e C (P i)) := by
  intro instMetric instContinuous
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  classical
  choose P err hdata using fun p : (I).boundary M ↦ exists_patch e g C O hO hcenter p.property
  have hcover : (I).boundary M ⊆ ⋃ p : (I).boundary M, (P p).region := by
    intro p hp
    apply mem_iUnion.mpr
    refine ⟨⟨p, hp⟩, ?_⟩
    simpa only [(hdata ⟨p, hp⟩).1] using (P ⟨p, hp⟩).anchor_mem_region
  obtain ⟨s, hs⟩ := hb.elim_finite_subcover
    (fun p : (I).boundary M ↦ (P p).region) (fun p ↦ (P p).open_region) hcover
  let pick (i : Fin (Fintype.card s)) : (I).boundary M := ((Fintype.equivFin s).symm i).val
  refine ⟨Fintype.card s, fun i ↦ P (pick i), fun i ↦ err (pick i), ?_,
    fun i ↦ (hdata (pick i)).2.1, fun i ↦ (hdata (pick i)).2.2.1,
    fun i ↦ (hdata (pick i)).2.2.2.1, fun i ↦ (hdata (pick i)).2.2.2.2.1,
    fun i ↦ (hdata (pick i)).2.2.2.2.2⟩
  intro p hp
  obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hs hp)
  refine ⟨Fintype.equivFin s ⟨q, hqs⟩, ?_⟩
  simpa only [pick, Equiv.symm_apply_apply] using hpq

/-- Choose the chart radii, smooth Green cutoffs, and nonempty open unit
regions BEFORE ALL loads. Every C1 physical load then has the SAME canonical
Robin solution, whose compact Green data have the actual value and signed
physical conormal traces on those fixed regions. This does not assert an
L2-controlled H1 estimate, nor a conormal identity outside the unit regions. -/
theorem exists_physical_solution (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (b).addHaar b
    let ν := boundaryMeasure e C g hb
    let : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hb).1
    ∃ Tread : RobinEnergyLocalReading.Family I μ ν,
      RobinEnergyLocalReading.OnTests I μ ν Tread ∧
    ∃ (radius : OriginalRobinFixedH2Regularity.Point (M := M) e → ℝ)
      (χ : OriginalRobinFixedH2Regularity.Point (M := M) e → CoordinatePlane → ℝ)
      (O : OriginalRobinFixedH2Regularity.Point (M := M) e → Set CoordinatePlane),
      (∀ p, let T := affine (coordinateFrame e) (-coordinateFrame e p.coordinate)
        0 < radius p ∧ ContDiff ℝ ∞ (χ p) ∧ HasCompactSupport (χ p) ∧
        tsupport (χ p) ⊆ Metric.ball (T p.coordinate) (radius p) ∧
        (∀ x, 0 ≤ χ p x ∧ χ p x ≤ 1) ∧
        IsOpen (O p) ∧ T p.coordinate ∈ O p ∧
        O p ⊆ Metric.ball (T p.coordinate) (radius p) ∧
        ∀ x ∈ O p, χ p =ᶠ[𝓝 x] fun _ ↦ 1) ∧
    ∃ (N : ℕ) (P : Fin N → Patch I C) (err : Fin N → ℝ),
      (∀ p ∈ (I).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧ (∀ i, 0 ≤ err i) ∧
      (∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C (P i) y k l - frozenBoundaryFluxMatrix e C (P i) k l‖ ≤ err i) ∧
      (∀ i, WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C (P i)) * err i) ≤ 1 / 2) ∧
      (∀ i y, y ∈ (P i).buffer →
        (affine (coordinateFrame e) (-coordinateFrame e (point e C (P i)).coordinate)) y ∈ O (point e C (P i))) ∧
    ∀ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν), ContMDiff I 𝓘(ℝ, ℝ) 1 ρ →
      let w := RobinBoundaryResponse.solution I μ ν (hρ.toLp ρ)
      let τ := RobinBoundaryResponse.response I μ ν (hρ.toLp ρ)
      ∃ (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
        Measurable f ∧ MemLp (fun p ↦ ‖G p‖) 2 μ ∧
        (∀ K : Set M, IsCompact K → MemLp f 2 (μ.restrict K)) ∧
        RobinEnergyLocalReading.Reads I μ ν Tread w f ∧
        WeakFirstChartSemantics.HasWeakDifferential I (b).addHaar b f G ∧
        ‖w‖^2 = (∫ p, ‖G p‖^2 ∂μ) + ∫ p, ((τ : M → ℝ) p)^2 ∂ν ∧
        (∀ v : RobinEnergySeminorm.Test I μ ν,
          Integrable (fun p ↦ G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p)) μ ∧
          Integrable (fun p ↦ (τ : M → ℝ) p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
          Integrable (fun p ↦ ρ p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
          (∫ p, G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p) ∂μ) +
            (∫ p, (τ : M → ℝ) p * RobinEnergySeminorm.fn I μ ν v p ∂ν) =
              ∫ p, ρ p * RobinEnergySeminorm.fn I μ ν v p ∂ν) ∧
        ∀ p : OriginalRobinFixedH2Regularity.Point (M := M) e,
          let c := p.chart
          let z := p.coordinate
          let T := affine (coordinateFrame e) (-coordinateFrame e z)
          (∀ x ∈ Metric.closedBall (T z) (radius p) ∩ upperHalfPlane,
            T.symm x ∈ (extChartAt I c).target) ∧
          RiemannianRobinFixedConormalTrace.Trace
            (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading I b c G i (T.symm x))
            (fun t ↦ (τ : M → ℝ) (physicalPoint e z c t))
            (fun t ↦ ρ (physicalPoint e z c t) - (τ : M → ℝ) (physicalPoint e z c t))
            (density e g z c)
            (fun j t ↦ fluxCoeff I b c 0 j (physicalPoint e z c t))
            (fun j t ↦ RiemannianChartConormal.conormalCoeff I b c j (physicalPoint e z c t))
            (χ p) (O p) := by
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨Tread, hTread, radius, χ, O, hregions, hsolutions⟩ :=
    RiemannianRobinFixedConormalTrace.exists_physical_solution e g C hb hcomponent
  obtain ⟨N, P, err, hcover, hcut, herr, hclose, hsmall, hinside⟩ :=
    exists_finite_cover e g C hb O (fun p ↦ (hregions p).2.2.2.2.2.1)
      (fun p ↦ (hregions p).2.2.2.2.2.2.1)
  exact ⟨Tread, hTread, radius, χ, O, hregions, N, P, err, hcover, hcut, herr,
    hclose, hsmall, hinside, hsolutions⟩

end SteklovLean.RiemannianRobinRellichCover

/-- info: 'SteklovLean.RiemannianRobinRellichCover.exists_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinRellichCover.exists_patch

/-- info: 'SteklovLean.RiemannianRobinRellichCover.exists_finite_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinRellichCover.exists_finite_cover

/-- info: 'SteklovLean.RiemannianRobinRellichCover.exists_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinRellichCover.exists_physical_solution
