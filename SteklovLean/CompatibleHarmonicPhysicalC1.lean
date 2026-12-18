module

public import SteklovLean.CompatibleHarmonicChartC1
public import SteklovLean.PhysicalChartC1Pullback

@[expose] public section

/-! # Local C1 representatives in the original physical weighted measure -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.CompatibleHarmonicPhysicalC1
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ClosableManifold BoundaryWeakUniqueness BoundaryInteriorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)

/-- One geometric interior neighborhood works for every original completed
harmonic input, with C1 and a.e. equality in its actual weighted value slot. -/
theorem exists_local (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {p : M} (hp : I.IsInteriorPoint p) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ S : Set M, IsOpen S ∧ p ∈ S ∧ S ⊆ I.interior M ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x = 0 →
        ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S ∧
          ∀ᵐ q ∂MS.mu0 I μ b rho δ, q ∈ S →
            (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
              CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x) q = f q := by
  intro g instMetric instContinuous
  obtain ⟨n, hn⟩ := C.cover p
  let c := C.centres n
  have hz : extChartAt I c p ∈ chartU I c :=
    (mem_chartU_iff_isInteriorPoint I c p hn).mpr hp
  obtain ⟨U, hU, hpU, hUD, hrep⟩ :=
    CompatibleHarmonicChartC1.exists_local I μ b F rho δ hE C c hrho hpos hminimal hz
  let S := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' U
  have hS : IsOpen S := (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) hU
  have hSI : S ⊆ I.interior M := by
    rintro q ⟨hqs, hqU⟩
    exact (mem_chartU_iff_isInteriorPoint I c q hqs).mp (hUD hqU)
  refine ⟨S, hS, ⟨hn, hpU⟩, hSI, ?_⟩
  intro x hxzero
  obtain ⟨u, hu, r, hr, he⟩ := hrep x hxzero
  have hclass := CompatibleWeakLaplacian.completedValueToW02_coe_ae I μ b C F rho δ hE u
  have hvalue := congrArg
    (fun y : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) ↦
      ((show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE y) : M → ℝ)) hu
  have hpull := PhysicalChartC1Pullback.pullback I μ b c (Pointwise.wt rho (2 * δ)) hU hUD hr he
  refine ⟨r ∘ extChartAt I c, hpull.2.2.1, ?_⟩
  filter_upwards [hpull.2.2.2, hclass] with q hq hc hqS
  exact (congrFun hvalue q).symm.trans (hc.trans (hq hqS))

end SteklovLean.CompatibleHarmonicPhysicalC1

/-- info: 'SteklovLean.CompatibleHarmonicPhysicalC1.exists_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicPhysicalC1.exists_local
