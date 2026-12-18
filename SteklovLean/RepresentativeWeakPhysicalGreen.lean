module

public import SteklovLean.CompactWeakPhysicalGreen

@[expose] public section

/-! # Compact weak Green for every original representative and canonical trace
The constructed operators are unique by their actual physical readings.
Equality in the original completion determines the covector almost everywhere,
so the formula holds for every compatible representative of the same input.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RepresentativeWeakPhysicalGreen
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartCompactBoundaryCompatibility
open AffineHaarWeakTransport ImmersionPullbackMetric FullChartGlobalBoundaryMeasure
open WeakW12Carrier WeakCovectorPairing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "X" => Domain e μ C F rho δ hE
local notation "ν" => boundaryMeasure e C F hboundary
local notation "κ" => ENNReal.toReal (haarFactor μ volume (coordinateFrame e))

set_option maxHeartbeats 800000 in
/-- Every old compatible representative and every set of operators with the
canonical physical readings satisfy the compact weak formula. The Green
identity itself is derived from the geometric constructor, not assumed. -/
theorem representative_green :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
      (T : WeakW12.Space I μ b rho δ →L[ℝ] BoundaryL2 e C F hboundary),
      FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N →
      WeakW12TraceCompatibility.Reads e μ C F hrho hpos hboundary T →
      ∀ (x : X) (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE), (u : X) = x →
        let rm := Pointwise.riemannianMeasure I μ b
        let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
          CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
        ∀ v : Carrier I μ b rho δ, ∀ S : Set M, IsCompact S →
          (∀ p, p ∉ S → (raw I μ b v).1 p = 0) →
          Integrable (fun p ↦ pair I p ((InvariantWeakW22T.raw I μ b u.1).gradient p)
            ((raw I μ b v).2 p)) rm ∧
          Integrable (fun p ↦ lap p * (raw I μ b v).1 p) rm ∧
          Integrable (fun p ↦ (N x : M → ℝ) p * (T (SeparationQuotient.mk v) : M → ℝ) p) (ν) ∧
          (∫ p, pair I p ((InvariantWeakW22T.raw I μ b u.1).gradient p)
            ((raw I μ b v).2 p) ∂rm) =
            κ * (∫ p, (N x : M → ℝ) p * (T (SeparationQuotient.mk v) : M → ℝ) p ∂ν) -
              ∫ p, lap p * (raw I μ b v).1 p ∂rm := by
  intro g instMetric instContinuous V N T hVN hT x u hu rm lap v S hS hv
  obtain ⟨V₀, N₀, T₀, hVN₀, hT₀, _, _, hgreen⟩ :=
    CompactWeakPhysicalGreen.exists_operators_green e μ C F rho δ hE hrho hpos hboundary
  obtain ⟨hV, hN⟩ := FullChartGlobalL2Traces.operators_unique
    e μ C F rho δ hE hrho hpos hboundary V₀ N₀ V N hVN₀ hVN
  have hTr := WeakW12TraceCompatibility.unique_of_reads e μ C F hrho hpos hboundary T₀ T hT₀ hT
  subst V₀
  subst N₀
  subst T₀
  obtain ⟨r, hr, hGr⟩ := hgreen x
  have h := hGr v S hS hv
  have hg := CompatibleWeakRepresentativeGradient.gradient_eq_ae_of_coe_eq
    I μ b C F rho δ hE hrho.measurable hpos r u (hr.trans hu.symm)
  have he : (fun p ↦ pair I p ((InvariantWeakW22T.raw I μ b r.1).gradient p) ((raw I μ b v).2 p)) =ᵐ[rm]
      (fun p ↦ pair I p ((InvariantWeakW22T.raw I μ b u.1).gradient p) ((raw I μ b v).2 p)) := by
    filter_upwards [hg] with p hp
    exact congrArg (fun α : TangentSpace I p →L[ℝ] ℝ ↦ α (dual I p ((raw I μ b v).2 p))) hp
  exact ⟨h.1.congr he, h.2.1, h.2.2.1, (integral_congr_ae he).symm.trans h.2.2.2⟩

end SteklovLean.RepresentativeWeakPhysicalGreen

/-- info: 'SteklovLean.RepresentativeWeakPhysicalGreen.representative_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RepresentativeWeakPhysicalGreen.representative_green
