module

public import SteklovLean.RegularEndPhysicalArea
public import SteklovLean.RegularEndRadialHarmonicGreen

@[expose] public section

/-! # The full weak radial Green identity in actual end area coordinates
Each original tail integral is transported through its genuine cylinder chart.
The original arbitrary Haar factor cancels against the same factor in physical
Green. The resulting formula retains the geometric graph area, including 2π.
This is an area identity; cut conormals and asymptotic q/omega are not assumed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RegularEndRadialAreaGreen
open ImmersionCoordinates RegularEndCompactCore RegularEndClosedTail
open RegularEndFramedConstruction RegularEndPhysicalArea RegularEndCoordinateGrowth
open RegularEndCoordinateLiteralIntegrability RegularEndRadialLocalization
open WeakCovectorPairing CutoffInfinity.Witness

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-- Literal radial density in the actual cylinder chart, with the original
weak covectors and radius differential read at the actual surface point. -/
def cylinderDensity (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) (n : ℕ)
    (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (p : positiveExteriorCylinderDomain (framedDatum D hRS).R) : ℝ :=
  let z := cylinderPoint D hRS p
  (deriv (psiB : ℝ → ℝ) ((p.1.1 : ℝ) / ((n : ℝ) + 1)) /
    (((n : ℝ) + 1) * Real.exp (p.1.1 : ℝ))) *
      (fu z * pair I z (dv z) (mvfderiv I (frameRadius D) z) -
        fv z * pair I z (du z) (mvfderiv I (frameRadius D) z))

/-- This cylinder density is the pullback of the previously proved physical radial density. -/
theorem radialDensity_cylinderPoint (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (n : ℕ) (fu fv : M → ℝ)
    (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (p : positiveExteriorCylinderDomain (framedDatum D hRS).R) :
    radialDensity D n fu fv du dv (cylinderPoint D hRS p) =
      cylinderDensity D hRS n fu fv du dv p := by
  unfold radialDensity cylinderDensity
  rw [frameRadius_cylinderPoint, Real.log_exp]

end SteklovLean.RegularEndRadialAreaGreen

namespace SteklovLean.RegularEndRadialAreaGreen
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartCompactBoundaryCompatibility
open AffineHaarWeakTransport ImmersionPullbackMetric FullChartGlobalBoundaryMeasure
open RegularEndCompactCore RegularEndCutoffWeight RegularEndFramedConstruction
open RegularEndPhysicalArea RegularEndCoordinateGrowth RegularEndCoordinateLiteralIntegrability
open RegularEndRadialLocalization

theorem below_twice {a c : ℝ} (h : a < c) (hc : 0 < c) : a < 2 * c := by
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
/-- Every original completed harmonic pair, with any compatible representatives,
satisfies the genuine cylinder area identity and its limit. The old operators
are constructed, all area integrabilities are derived, and the original Haar
factor cancels exactly. No geometric flux or asymptotic identity is an input. -/
theorem exists_operators_area_identity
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
            (∀ a, Integrable (cylinderDensity (D a) (hDR₂ a) n fu fv du dv)
              (positiveLiteralGraphGeometricAreaMeasure (Q a).hR (Q a).f)) ∧
            (∑ a, ∫ p, cylinderDensity (D a) (hDR₂ a) n fu fv du dv p
              ∂positiveLiteralGraphGeometricAreaMeasure (Q a).hR (Q a).f) = boundaryPair) ∧
          Tendsto (fun n ↦ ∑ a, ∫ p, cylinderDensity (D a) (hDR₂ a) n fu fv du dv p
            ∂positiveLiteralGraphGeometricAreaMeasure (Q a).hR (Q a).f) atTop (𝓝 boundaryPair) := by
  intro rho hrho hpos hE g instMetric instContinuous X hDR₂ Q
  obtain ⟨V, N, T, hVN, hT, hTc, hcompat, hrep, hharm⟩ :=
    RegularEndRadialHarmonicGreen.exists_operators_radial_identity
      e μ C F D R₀ hDR hR₀ hboundary hdisj hproper hK hcover δ
  refine ⟨V, N, T, hVN, hT, hTc, hcompat, hrep, ?_⟩
  intro x y hx hy u v hu hv fu fv du dv boundaryPair
  have hold := hharm x y hx hy u v hu hv
  let rm := Pointwise.riemannianMeasure (M := M) I μ b
  have harea (a : J) (n : ℕ) :
      (∫ p in tail (D a) (R₀ a), radialDensity (D a) n fu fv du dv p ∂rm) =
        κ * ∫ p, cylinderDensity (D a) (hDR₂ a) n fu fv du dv p
          ∂positiveLiteralGraphGeometricAreaMeasure (Q a).hR (Q a).f := by
    have h := integral_radiusTail e μ (D a) (hDR₂ a) (radialDensity (D a) n fu fv du dv)
    simpa only [tail, rm, Q, radialDensity_cylinderPoint, smul_eq_mul] using h
  have hk : κ ≠ 0 := ne_of_gt (ENNReal.toReal_pos
    (ne_of_gt (haarFactor_pos μ volume (coordinateFrame e)))
    (haarFactor_ne_top μ volume (coordinateFrame e)))
  have hs : ∀ᶠ n in atTop,
      (∀ a, Integrable (cylinderDensity (D a) (hDR₂ a) n fu fv du dv)
        (positiveLiteralGraphGeometricAreaMeasure (Q a).hR (Q a).f)) ∧
      (∑ a, ∫ p, cylinderDensity (D a) (hDR₂ a) n fu fv du dv p
        ∂positiveLiteralGraphGeometricAreaMeasure (Q a).hR (Q a).f) = boundaryPair := by
    filter_upwards [hold.2.2.1] with n hn
    constructor
    · intro a
      have h := (integrableOn_radiusTail_iff e μ (D a) (hDR₂ a)
        (radialDensity (D a) n fu fv du dv)).mp (hn.1 a)
      simpa only [radialDensity_cylinderPoint] using h
    · apply mul_left_cancel₀ hk
      rw [Finset.mul_sum]
      simp_rw [← harea]
      exact hn.2
  exact ⟨hs, tendsto_const_nhds.congr' (hs.mono fun n hn ↦ hn.2.symm)⟩

end SteklovLean.RegularEndRadialAreaGreen

/-- info: 'SteklovLean.RegularEndRadialAreaGreen.cylinderDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAreaGreen.cylinderDensity

/-- info: 'SteklovLean.RegularEndRadialAreaGreen.radialDensity_cylinderPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAreaGreen.radialDensity_cylinderPoint

/-- info: 'SteklovLean.RegularEndRadialAreaGreen.exists_operators_area_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialAreaGreen.exists_operators_area_identity
