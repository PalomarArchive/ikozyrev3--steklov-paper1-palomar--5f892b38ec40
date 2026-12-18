module

public import SteklovLean.CompatibleHarmonicLocalC1
public import SteklovLean.LocalHaarC1Pullback

@[expose] public section

/-! # C1 representatives in the original chart and original Haar measure

The neighborhood is selected by the geometry and a genuine cutoff before the
completed harmonic input. Both true coordinate changes and their a.e.
transport are used; the original weak representative is retained.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology BigOperators ENNReal Matrix
namespace SteklovLean.CompatibleHarmonicChartC1
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ClosableManifold MinimalConjugateMetric EuclideanWeakHarmonic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I) (c : M)

/-- Every original interior chart point has a fixed open neighborhood with
C1 representatives of all original completed harmonic inputs in the true Haar measure. -/
theorem exists_local (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ U ⊆ chartU I c ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x = 0 →
        ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x ∧
          ∃ r : E → ℝ, ContDiffOn ℝ 1 r U ∧
            chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn =ᵐ[μ.restrict U] r := by
  intro g instMetric instContinuous
  obtain ⟨a, v, e, hze, hsub, _, hce, _, hp, H⟩ :=
    CompatibleHarmonicLocalC1.exists_local_representatives I μ b F rho δ hE C c
      hrho hpos hminimal hz
  have hO : IsOpen (fromPair '' e.target) := fromPair.toHomeomorph.isOpenMap _ e.open_target
  have hzO : fromPair (e z) ∈ fromPair '' e.target := mem_image_of_mem _ (e.map_source hze)
  obtain ⟨ψ, hψ, hψc, hψU, hψone, _⟩ :=
    SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_open
      (isCompact_singleton (x := fromPair (e z))) hO (singleton_subset_iff.mpr hzO)
  have hone : ∀ᶠ y in 𝓝 (fromPair (e z)), ψ y = 1 :=
    eventually_nhdsSet_iff_forall.mp hψone _ (mem_singleton _)
  obtain ⟨V, hVone, hV, hzV⟩ := mem_nhds_iff.mp hone
  let U := e.source ∩ e ⁻¹' (fromPair ⁻¹' V)
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source
    (hV.preimage fromPair.continuous)
  have hj (w : E) (hw : w ∈ e.source) :
      LocalHaarJacobian.jacobian (BasisPairJacobian.toPair b) e w ≠ 0 := by
    rw [MinimalConformalMeasure.jacobian_eq_derivativeMatrix F b c a v e w (hp w hw).2.2.1]
    exact (hp w hw).2.2.2.1.ne'
  refine ⟨U, hU, ⟨hze, hzV⟩, inter_subset_left.trans hsub, ?_⟩
  intro x hxzero
  obtain ⟨u, hu, _, _, _, hcut, _⟩ := H x hxzero
  obtain ⟨_, _, _, _, _, _, _, r, hr, hae⟩ := hcut ψ hψ hψc hψU
  let s := chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn
  have heq : ((s ∘ e.symm) ∘ fromPair.symm) =ᵐ[volume.restrict V] r := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hV.measurableSet] with y hy hyV
    have hψy : ψ y = 1 := hVone hyV
    change ψ y * ((s ∘ e.symm) ∘ fromPair.symm) y = r y at hy
    rwa [hψy, one_mul] at hy
  have hpull := LocalHaarC1Pullback.pullback μ volume volume
    (BasisPairJacobian.toPair b) fromPair e (hce.of_le (by norm_num)) hj hV hr heq
  exact ⟨u, hu, (r ∘ fromPair) ∘ e, hpull.2⟩

end SteklovLean.CompatibleHarmonicChartC1

/-- info: 'SteklovLean.CompatibleHarmonicChartC1.exists_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicChartC1.exists_local
