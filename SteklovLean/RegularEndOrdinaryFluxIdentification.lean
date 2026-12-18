module

public import SteklovLean.RegularEndRadialAverageLimit

@[expose] public section

/-! # Identification of ordinary physical flux limits, once they exist
The full original weak Green theorem supplies its boundary operators and all
weighted integrability. The actual-kernel theorem identifies the sum of any
independently proved ordinary cut limits with that boundary pairing. This
implication does not prove existence or the asymptotic q/omega formula.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RegularEndOrdinaryFluxIdentification
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartCompactBoundaryCompatibility
open AffineHaarWeakTransport ImmersionPullbackMetric FullChartGlobalBoundaryMeasure
open RegularEndCompactCore RegularEndCutoffWeight RegularEndFramedConstruction
open RegularEndPhysicalArea RegularEndCoordinateGrowth RegularEndCoordinateLiteralIntegrability
open RegularEndRadialLocalization RegularEndRadialProduct RegularEndRadialCoarea
open RegularEndRadialFlux RegularEndRadialAreaGreen

private theorem below_twice {a c : ℝ} (h : a < c) (hc : 0 < c) : a < 2 * c := by
  linarith

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] WithLp 2 (ℝ × ℝ))
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure (WithLp 2 (ℝ × ℝ))) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {J : Type*} [Fintype J] (D : J → ExteriorRegularGraphEnd F) (R₀ : J → ℝ)
  (hDR : ∀ a, (D a).R < R₀ a) (hR₀ : ∀ a, 1 < R₀ a)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "ν" => boundaryMeasure e C F hboundary
local notation "κ" => ENNReal.toReal (haarFactor μ volume (coordinateFrame e))

set_option maxHeartbeats 800000 in
/-- Original geometry constructs the compatible trace operators; for every full weak harmonic pair,
any actual ordinary cut limits are forced to give the boundary pairing. Existence of those
limits remains an explicit hypothesis, while weighted integrability is derived. -/
theorem exists_operators_limit_identification
    (hdisj : Pairwise (fun a c ↦ Disjoint (D a).endSet (D c).endSet))
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ a, (D a).endSet = Set.univ) (δ : ℝ) :
    let rho := globalWeight D R₀
    let hrho : Continuous rho := (contMDiff_two_globalWeight D R₀ hDR hR₀).continuous
    let hpos : ∀ p, 0 < rho p :=
      fun p ↦ zero_lt_one.trans_le (one_le_globalWeight D R₀ (fun a ↦ (hR₀ a).le) p)
    let hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
      simpa using e.toLinearEquiv.finrank_eq.symm
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ)) (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let X := Domain e μ C F rho δ hE
    let hDR₂ : ∀ a, (D a).R < 2 * R₀ a :=
      fun a ↦ below_twice (hDR a) (zero_lt_one.trans (hR₀ a))
    ∃ (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
      (T : WeakW12.Space I μ b rho δ →L[ℝ] BoundaryL2 e C F hboundary),
      FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N ∧
      WeakW12TraceCompatibility.Reads e μ C F hrho hpos hboundary T ∧
      IsCompactOperator T ∧
      V = T.comp (CompatibleWeakToW12.toWeak I μ b C F rho δ hE hrho hpos) ∧
      (∀ x : X, ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE, (u : X) = x) ∧
      ∀ x y : X,
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x = 0 →
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) y = 0 →
        ∀ u v : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : X) = x → (v : X) = y →
          let fu := (InvariantWeakW22T.raw I μ b u.1).fn
          let fv := (InvariantWeakW22T.raw I μ b v.1).fn
          let du := (InvariantWeakW22T.raw I μ b u.1).gradient
          let dv := (InvariantWeakW22T.raw I μ b v.1).gradient
          let boundaryPair := (∫ p, (V x : M → ℝ) p * (N y : M → ℝ) p ∂ν) -
            ∫ p, (V y : M → ℝ) p * (N x : M → ℝ) p ∂ν
          ∀ L : J → ℝ,
            (∀ a, Tendsto (cutFlux (D a) (hDR₂ a) fu fv du dv) atTop (𝓝 (L a))) →
            (∑ a, L a) = boundaryPair := by
  intro rho hrho hpos hE g instMetric instContinuous X hDR₂
  let Q := fun a ↦ framedDatum (D a) (hDR₂ a)
  obtain ⟨V, N, T, hVN, hT, hTc, hcompat, hrep, hharm⟩ :=
    RegularEndRadialCutGreen.exists_operators_cut_identity
      e μ C F D R₀ hDR hR₀ hboundary hdisj hproper hK hcover δ
  refine ⟨V, N, T, hVN, hT, hTc, hcompat, hrep, ?_⟩
  intro x y hx hy u v hu hv fu fv du dv boundaryPair L hlim
  have hg := hharm x y hx hy u v hu hv
  have hsum : Tendsto
      (fun n ↦ ∑ a, ∫ t, logWeight n t.1 * cutFlux (D a) (hDR₂ a) fu fv du dv t
        ∂radialMeasure (Q a).R) atTop (𝓝 (∑ a, L a)) := by
    apply tendsto_finsetSum
    intro a ha
    exact RegularEndRadialAverageLimit.tendsto_average_of_tendsto
      (Q a).R (cutFlux (D a) (hDR₂ a) fu fv du dv) (L a) (hlim a)
      (hg.1.mono fun n hn ↦ (hn.1 a).2)
  exact tendsto_nhds_unique hsum hg.2

end SteklovLean.RegularEndOrdinaryFluxIdentification

/-- info: 'SteklovLean.RegularEndOrdinaryFluxIdentification.exists_operators_limit_identification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndOrdinaryFluxIdentification.exists_operators_limit_identification
