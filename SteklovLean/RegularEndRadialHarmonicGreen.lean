module

public import SteklovLean.C1HarmonicCutoffIdentity
public import SteklovLean.RegularEndRadialCutoff
public import SteklovLean.RegularEndWeightGrowth
public import SteklovLean.RegularEndRadialLocalization

@[expose] public section

/-! # Full weak harmonic Green for the original radial end cutoffs
The original finite-end geometry constructs the cutoff support, boundary
preservation and weight growth. The actual old operators and every original
compatible harmonic pair satisfy the physical derivative identity for every
index. The resulting radial volume limit is not yet the geometric cut flux.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RegularEndRadialHarmonicGreen
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartCompactBoundaryCompatibility
open AffineHaarWeakTransport ImmersionPullbackMetric FullChartGlobalBoundaryMeasure
open WeakW12Carrier WeakW12Classical WeakCovectorPairing
open RegularEndCompactCore (ExteriorRegularGraphEnd)
open RegularEndCutoffWeight RegularEndWeightGrowth
open RegularEndRadialLocalization (tail radialDensity)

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

include hDR hR₀ in
omit [SecondCountableTopology M] in
/-- Each actual radial cutoff preserves the original physical boundary measure;
there is no cutoff threshold depending on the weak inputs. -/
theorem one_boundary (n : ℕ) :
    RegularEndRadialCutoff.chi D R₀ n =ᵐ[ν] (fun _ ↦ 1) := by
  have h : RegularEndRadialCutoff.chi D R₀ n =ᵐ[(ν).restrict ((I).boundary M)] (fun _ ↦ 1) := by
    apply (ae_restrict_iff' hboundary.measurableSet).mpr
    apply Eventually.of_forall
    intro p hp
    exact (RegularEndRadialCutoff.chi_one_near_boundary D R₀ hDR hR₀ n hp).self_of_nhds
  rwa [(boundaryMeasure_spec e C F hboundary).2.1] at h

set_option maxHeartbeats 800000 in
/-- Finite independent regular ends supply every geometric cutoff hypothesis.
Canonical physical traces are constructed on the original spaces, each
completed input has a compatible representative, and every such harmonic pair
satisfies the identity for all radial cutoffs and its literal volume limit. -/
theorem exists_operators_radial_identity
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
          let rm := Pointwise.riemannianMeasure I μ b
          let fu := (InvariantWeakW22T.raw I μ b u.1).fn
          let fv := (InvariantWeakW22T.raw I μ b v.1).fn
          let du := (InvariantWeakW22T.raw I μ b u.1).gradient
          let dv := (InvariantWeakW22T.raw I μ b v.1).gradient
          let boundaryPair := κ * ((∫ p, (V x : M → ℝ) p * (N y : M → ℝ) p ∂ν) -
            ∫ p, (V y : M → ℝ) p * (N x : M → ℝ) p ∂ν)
          (∀ n : ℕ,
            let χ := RegularEndRadialCutoff.chi D R₀ n
            Integrable (fun p ↦ fu p * pair I p (dv p) (mvfderiv I χ p)) rm ∧
            Integrable (fun p ↦ fv p * pair I p (du p) (mvfderiv I χ p)) rm ∧
            Integrable (fun p ↦ (V x : M → ℝ) p * (N y : M → ℝ) p) (ν) ∧
            Integrable (fun p ↦ (V y : M → ℝ) p * (N x : M → ℝ) p) (ν) ∧
            (∫ p, fu p * pair I p (dv p) (mvfderiv I χ p) -
              fv p * pair I p (du p) (mvfderiv I χ p) ∂rm) = boundaryPair) ∧
          Tendsto (fun n ↦ ∫ p,
            fu p * pair I p (dv p) (mvfderiv I (RegularEndRadialCutoff.chi D R₀ n) p) -
            fv p * pair I p (du p) (mvfderiv I (RegularEndRadialCutoff.chi D R₀ n) p) ∂rm)
            atTop (𝓝 boundaryPair) ∧
          (∀ᶠ n in atTop,
            (∀ a, IntegrableOn (radialDensity (D a) n fu fv du dv) (tail (D a) (R₀ a)) rm) ∧
            (∑ a, ∫ p in tail (D a) (R₀ a), radialDensity (D a) n fu fv du dv p ∂rm) =
              boundaryPair) ∧
          Tendsto (fun n ↦ ∑ a, ∫ p in tail (D a) (R₀ a),
            radialDensity (D a) n fu fv du dv p ∂rm) atTop (𝓝 boundaryPair) := by
  intro rho hrho hpos hE g instMetric instContinuous X
  obtain ⟨V, N, T, hVN, hT, hTc, hcompat, hgreen⟩ :=
    CompactWeakPhysicalGreen.exists_operators_green e μ C F rho δ hE hrho hpos hboundary
  refine ⟨V, N, T, hVN, hT, hTc, hcompat, ?_, ?_⟩
  · intro x
    obtain ⟨u, hu, _⟩ := hgreen x
    exact ⟨u, hu⟩
  · intro x y hx hy u v hu hv rm fu fv du dv boundaryPair
    have he (n : ℕ) := C1HarmonicCutoffIdentity.harmonic_identity
      e μ C F rho δ hE hrho hpos hboundary hproper
      (zero_le_one.trans (one_le_frameGrowthConstant D)) (globalWeight_le_ambient D R₀ hdisj)
      V N hVN x y hx hy u v hu hv
      ((RegularEndRadialCutoff.contMDiff_chi D R₀ hDR hR₀ n).of_le (by norm_num))
      (RegularEndRadialCutoff.hasCompactSupport_chi D R₀ hdisj hDR hR₀ hproper hK hcover n)
      (one_boundary e C F D R₀ hDR hR₀ hboundary n)
    let U := CompatibleWeakToW12.rawToWeak I μ b C F rho δ hE hrho hpos u
    let W := CompatibleWeakToW12.rawToWeak I μ b C F rho δ hE hrho hpos v
    have htail := RegularEndRadialLocalization.eventually_integral_eq_sum_tails
      D R₀ hdisj hDR hR₀ μ b hproper hK hcover δ
    have hs : ∀ᶠ n in atTop,
        (∀ a, IntegrableOn (radialDensity (D a) n fu fv du dv) (tail (D a) (R₀ a)) rm) ∧
        (∑ a, ∫ p in tail (D a) (R₀ a), radialDensity (D a) n fu fv du dv p ∂rm) =
          boundaryPair := by
      filter_upwards [htail] with n hn
      exact ⟨(hn U W).2.1, (hn U W).2.2.symm.trans (he n).2.2.2.2⟩
    exact ⟨he, tendsto_const_nhds.congr (fun n ↦ (he n).2.2.2.2.symm), hs,
      tendsto_const_nhds.congr' (hs.mono fun n hn ↦ hn.2.symm)⟩

end SteklovLean.RegularEndRadialHarmonicGreen

/-- info: 'SteklovLean.RegularEndRadialHarmonicGreen.one_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialHarmonicGreen.one_boundary

/-- info: 'SteklovLean.RegularEndRadialHarmonicGreen.exists_operators_radial_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialHarmonicGreen.exists_operators_radial_identity
