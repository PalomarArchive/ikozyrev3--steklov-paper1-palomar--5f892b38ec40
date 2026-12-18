module

public import SteklovLean.CompatibleHarmonicLocalAnalytic
public import SteklovLean.LocalHaarC1OnPullback
public import SteklovLean.PhysicalChartC1Pullback
public import SteklovLean.CompatibleHarmonicGlobalC1
public import SteklovLean.EuclideanWeakHarmonic
public import SteklovLean.LocalWeakHarmonicAnalytic

@[expose] public section

/-! # Physical identification of the original local analytic readings

Actual Haar changes and the original physical measure carry the constructed
analytic reading back to a C1 function on the surface. Every C1 interior reading
of the same original scalar agrees pointwise with this literal pullback.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal Matrix Laplacian
namespace SteklovLean.CompatibleHarmonicPhysicalAnalytic
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ImmersionChartFlux ClosableManifold CompatibleWeakFlux
open MinimalCoordinateChartFlux MinimalConjugateMetric LocalWeakDivergenceTransport
open LocalWeakChainRule CompatibleInteriorCanonicalReadings WeakDeriv
open EuclideanWeakHarmonic

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "o" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I) (c : M)

/-- Analytic local readings retain their literal pullback to the original
surface, with C1 regularity and the original weighted physical scalar equality. -/
theorem exists_local (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x = 0 →
        ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x ∧
          ∀ w ∈ e.source, ∃ V : Set P, IsOpen V ∧ fromPair (e w) ∈ V ∧
            V ⊆ fromPair '' e.target ∧ ∃ r : P → ℝ,
              InnerProductSpace.HarmonicOnNhd r V ∧ AnalyticOnNhd ℝ r V ∧
              let U := e.source ∩ e ⁻¹' (fromPair ⁻¹' V)
              let S := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' U
              let k : M → P := fun p ↦ fromPair (e (extChartAt I c p))
              IsOpen S ∧ (extChartAt I c).symm w ∈ S ∧ S ⊆ I.interior M ∧
              MapsTo k S V ∧ ContMDiffOn I 𝓘(ℝ, ℝ) 1 (r ∘ k) S ∧
              (∀ᵐ p ∂MS.mu0 I μ b rho δ, p ∈ S →
                (InvariantWeakW22T.raw I μ b u.1).fn p = r (k p)) ∧
              ∀ f : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M) →
                (InvariantWeakW22T.raw I μ b u.1).fn =ᵐ[MS.mu0 I μ b rho δ] f →
                EqOn f (r ∘ k) S := by
  intro g instMetric instContinuous
  let _ : Measure.IsOpenPosMeasure (MS.mu0 I μ b rho δ) :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_withDensity_wt I μ b hrho hpos (2 * δ)
  obtain ⟨a, v, e, hze, hsub, _, hce, hci, hp, H⟩ :=
    CompatibleHarmonicLocalAnalytic.exists_local_analytic I μ b F rho δ hE C c
      hrho hpos hminimal hz
  have hj (w : E) (hw : w ∈ e.source) :
      LocalHaarJacobian.jacobian (BasisPairJacobian.toPair b) e w ≠ 0 := by
    rw [MinimalConformalMeasure.jacobian_eq_derivativeMatrix F b c a v e w (hp w hw).2.2.1]
    exact (hp w hw).2.2.2.1.ne'
  refine ⟨e, hze, hsub, hce, hci, ?_⟩
  intro x hx
  obtain ⟨u, hu, Hu⟩ := H x hx
  refine ⟨u, hu, ?_⟩
  intro w hw
  obtain ⟨V, hV, hwV, hVT, r, hae, hr, hharm, ha, _⟩ :=
    Hu (fromPair (e w)) (mem_image_of_mem _ (e.map_source hw))
  have hback := LocalHaarC1OnPullback.pullback μ volume volume
    (BasisPairJacobian.toPair b) fromPair e (hce.of_le (by norm_num)) hj hV
    (hr.of_le (by simp)) hae
  let U := e.source ∩ e ⁻¹' (fromPair ⁻¹' V)
  have hUD : U ⊆ chartU I c := inter_subset_left.trans hsub
  have hphys := PhysicalChartC1Pullback.pullback I μ b c (Pointwise.wt rho (2 * δ))
    hback.1 hUD hback.2.1 hback.2.2
  refine ⟨V, hV, hwV, hVT, r, hharm, ha, ?_⟩
  dsimp only
  refine ⟨hphys.1, ?_, hphys.2.1, ?_, hphys.2.2.1, hphys.2.2.2, ?_⟩
  · have hwt := (hsub hw).1
    refine ⟨(extChartAt I c).map_target hwt, ?_⟩
    change extChartAt I c ((extChartAt I c).symm w) ∈ U
    rw [(extChartAt I c).right_inv hwt]
    exact ⟨hw, hwV⟩
  · intro p hpS
    exact hpS.2.2
  · intro f hf hraw
    apply Measure.eqOn_open_of_ae_eq (μ := MS.mu0 I μ b rho δ) ?_ hphys.1
      (hf.continuousOn.mono hphys.2.1) hphys.2.2.1.continuousOn
    apply (ae_restrict_iff' hphys.1.measurableSet).mpr
    filter_upwards [hraw, hphys.2.2.2] with p hp hp' hpS
    exact hp.symm.trans (hp' hpS)

end SteklovLean.CompatibleHarmonicPhysicalAnalytic

/-- info: 'SteklovLean.CompatibleHarmonicPhysicalAnalytic.exists_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicPhysicalAnalytic.exists_local
