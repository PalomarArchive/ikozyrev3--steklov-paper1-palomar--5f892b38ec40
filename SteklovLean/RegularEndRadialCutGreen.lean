module

public import SteklovLean.RegularEndRadialFlux

@[expose] public section

/-! # Full weak Green as an average of genuine physical cut fluxes
The existing full harmonic-space area theorem supplies integrability; radial
coarea converts it to the outward flux over the complete original sections.
The genuine old trace operators, weak carrier and original surface are retained.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RegularEndRadialCutGreen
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
/-- Every original completed harmonic pair satisfies the radial physical-cut flux identity.
All operators and weighted cut integrabilities are derived. This is a cutoff average
of the actual outward flux, not its unweighted q/omega limit. -/
theorem exists_operators_cut_identity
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
    let Q := fun a ↦ framedDatum (D a) (hDR₂ a)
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
          (∀ᶠ n in atTop,
            (∀ a,
              (∀ᵐ t ∂radialMeasure (Q a).R, Integrable
                (fun p ↦ logWeight n t.1 * fluxDensity (D a) fu fv du dv p)
                  (cutMeasure (D a) (hDR₂ a) t)) ∧
              Integrable (fun t ↦ logWeight n t.1 * cutFlux (D a) (hDR₂ a) fu fv du dv t)
                (radialMeasure (Q a).R)) ∧
            (∑ a, ∫ t, logWeight n t.1 * cutFlux (D a) (hDR₂ a) fu fv du dv t
              ∂radialMeasure (Q a).R) = boundaryPair) ∧
          Tendsto (fun n ↦ ∑ a, ∫ t, logWeight n t.1 * cutFlux (D a) (hDR₂ a) fu fv du dv t
            ∂radialMeasure (Q a).R) atTop (𝓝 boundaryPair) := by
  intro rho hrho hpos hE g instMetric instContinuous X hDR₂ Q
  obtain ⟨V, N, T, hVN, hT, hTc, hcompat, hrep, hharm⟩ :=
    RegularEndRadialAreaGreen.exists_operators_area_identity
      e μ C F D R₀ hDR hR₀ hboundary hdisj hproper hK hcover δ
  refine ⟨V, N, T, hVN, hT, hTc, hcompat, hrep, ?_⟩
  intro x y hx hy u v hu hv fu fv du dv boundaryPair
  have hold := hharm x y hx hy u v hu hv
  have hs : ∀ᶠ n in atTop,
            (∀ a,
              (∀ᵐ t ∂radialMeasure (Q a).R, Integrable
                (fun p ↦ logWeight n t.1 * fluxDensity (D a) fu fv du dv p)
                  (cutMeasure (D a) (hDR₂ a) t)) ∧
              Integrable (fun t ↦ logWeight n t.1 * cutFlux (D a) (hDR₂ a) fu fv du dv t)
                (radialMeasure (Q a).R)) ∧
            (∑ a, ∫ t, logWeight n t.1 * cutFlux (D a) (hDR₂ a) fu fv du dv t
              ∂radialMeasure (Q a).R) = boundaryPair := by
    filter_upwards [hold.1] with n hn
    have hc (a : J) := cylinderDensity_coarea (D a) (hDR₂ a) n fu fv du dv (hn.1 a)
    refine ⟨fun a ↦ ⟨(hc a).1, (hc a).2.1⟩, ?_⟩
    calc
      _ = ∑ a, ∫ p, cylinderDensity (D a) (hDR₂ a) n fu fv du dv p
          ∂positiveLiteralGraphGeometricAreaMeasure (Q a).hR (Q a).f := by
        apply Finset.sum_congr rfl
        intro a ha
        exact (hc a).2.2.symm
      _ = boundaryPair := hn.2
  exact ⟨hs, tendsto_const_nhds.congr' (hs.mono fun n hn ↦ hn.2.symm)⟩

end SteklovLean.RegularEndRadialCutGreen

/-- info: 'SteklovLean.RegularEndRadialCutGreen.exists_operators_cut_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutGreen.exists_operators_cut_identity
