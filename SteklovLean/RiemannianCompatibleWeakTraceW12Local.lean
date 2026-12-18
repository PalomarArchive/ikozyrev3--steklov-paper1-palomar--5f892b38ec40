module

public import SteklovLean.RiemannianCompatibleWeakToW12
public import SteklovLean.HalfSpaceTraceOrderCompatibility
public import SteklovLean.RiemannianFullChartBoundaryTraceOperator
public import SteklovLean.WeakW12LocalTraceClassical

@[expose] public section

/-!
# Equality of intrinsic second-order and weak first-order local traces

Both bounded trace operators read the same localized scalar.  Equality is
first proved on raw intrinsic `W²,²` representatives and then extended to the
whole completion by continuity.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCompatibleWeakTraceW12Local

open BoundaryInteriorAtlas RiemannianFullChartAffineWeakJet
open InvariantWeakW22 RestrictedL2ZeroExtension AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)

local notation "I" => (ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e)
local notation "b" => RiemannianFullChartAffineWeakJet.halfSpaceBasis e
local notation "Raw2" =>
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I)
local notation "X2" => UniformSpace.Completion Raw2

include hK hKT hψ in
/-- A raw intrinsic scalar and the scalar retained after passage through the
completed carrier give the same zero-extended affine coordinate class. -/
theorem coordinateValue_ae (u : Raw2) :
    WeakW12BoundaryCoordinates.coordinateValue e μ (C.centres n) (K := K) ψ z
        (RiemannianCompatibleWeakToW12.rawToWeak
          I μ b C rho δ hE hrho hpos u) =ᵐ[volume]
      RiemannianFullChartBoundaryDensity.coordinateValue
        e μ C rho δ hE hrho hpos n (K := K) ψ z (u : X2) := by
  let v := RiemannianCompatibleWeakToW12.rawToWeak
    I μ b C rho δ hE hrho hpos u
  let V := zeroExtension μ hK.measurableSet
    (WeakW12ChartLocalization.localizedValue
      I μ b (C.centres n) hrho hpos hK hKT ψ hψ v)
  have hV := zeroExtension_coe_ae μ hK.measurableSet _
    (WeakW12ChartLocalization.localizedValue_coe_ae
      I μ b (C.centres n) hrho hpos hK hKT ψ hψ v)
  have hx : (WeakW12Carrier.raw I μ b v).1 =ᵐ[MS.mu0 I μ b rho δ]
      ((show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        RiemannianCompatibleWeakToW12.valueToW02
          I μ b C rho δ hE hrho hpos (u : X2)) : M → ℝ) :=
    (RiemannianCompatibleWeakToW12.valueToW02_coe_ae
      I μ b C rho δ hE hrho hpos u).symm
  have hp := CompactChartL2Transport.comp_symm_ae_eq_of_compactWeighted_ae_eq
    I μ b (C.centres n) hrho hpos (2 * δ) hK hKT (ae_restrict_of_ae hx)
  have hi := (ae_eq_restrict_iff_indicator_ae_eq hK.measurableSet).mp
    (Filter.EventuallyEq.mul (Filter.EventuallyEq.rfl (f := ψ)) hp)
  have ht := transportL2_coe_ae μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e z) V (hV.trans hi)
  have hv := WeakW12BoundaryCoordinates.coordinateValue_ae
    e μ (C.centres n) hrho hpos hK hKT ψ hψ z v
  exact hv.symm.trans ht

/-- On raw intrinsic representatives the second-order local trace equals the
canonical weak first-order trace. -/
theorem coordinateTrace_coe
    (hs : tsupport ψ ∩ interior (range I) ⊆ interior K)
    (hz : z ∈ frontier (range I)) (u : Raw2) :
    RiemannianFullChartBoundaryTraceOperator.coordinateTrace
        e μ C rho δ hE hrho hpos n hK hKT ψ hψ z hs hz (u : X2) =
      WeakW12LocalBoundaryTrace.separatedTrace
        e μ (C.centres n) hrho hpos hK hKT ψ hψ z hs hz
          (RiemannianCompatibleWeakToW12.toWeak
            I μ b C rho δ hE hrho hpos (u : X2)) := by
  rw [RiemannianCompatibleWeakToW12.toWeak_coe]
  rw [WeakW12LocalBoundaryTrace.separatedTrace_mk,
    WeakW12LocalBoundaryTrace.coordinateTrace_eq,
    RiemannianFullChartBoundaryTraceOperator.coordinateTrace_eq]
  exact HalfSpaceTraceOrderCompatibility.trace_eq_of_value_ae
    (RiemannianFullChartBoundaryDensity.coordinateInteriorApprox
      e μ C rho δ hE hrho hpos n hK hKT ψ hψ z (u : X2) hs hz)
    (WeakW12BoundaryCoordinates.coordinateApprox
      e μ (C.centres n) hrho hpos hK hKT ψ hψ z hs hz
        (RiemannianCompatibleWeakToW12.rawToWeak
          I μ b C rho δ hE hrho hpos u))
    (ae_restrict_of_ae
      (coordinateValue_ae e μ C rho δ hE hrho hpos n hK hKT ψ hψ z u).symm)

/-- The intrinsic Green value trace and the canonical weak `W¹,²` trace are
the same bounded linear reading on every completed input. -/
theorem coordinateTrace_eq
    (hs : tsupport ψ ∩ interior (range I) ⊆ interior K)
    (hz : z ∈ frontier (range I)) (x : X2) :
    RiemannianFullChartBoundaryTraceOperator.coordinateTrace
        e μ C rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x =
      WeakW12LocalBoundaryTrace.separatedTrace
        e μ (C.centres n) hrho hpos hK hKT ψ hψ z hs hz
          (RiemannianCompatibleWeakToW12.toWeak
            I μ b C rho δ hE hrho hpos x) := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq
      (RiemannianFullChartBoundaryTraceOperator.coordinateTrace
        e μ C rho δ hE hrho hpos n hK hKT ψ hψ z hs hz).continuous
      ((WeakW12LocalBoundaryTrace.separatedTrace
        e μ (C.centres n) hrho hpos hK hKT ψ hψ z hs hz).comp
          (RiemannianCompatibleWeakToW12.toWeak
            I μ b C rho δ hE hrho hpos)).continuous) ?_
  intro u
  exact coordinateTrace_coe
    e μ C rho δ hE hrho hpos n hK hKT ψ hψ z hs hz u

/-- Consequently the Green packet's retained boundary representative is the
canonical weak trace almost everywhere. -/
theorem coordinateGreen_valueTrace_ae
    (hs : tsupport ψ ∩ interior (range I) ⊆ interior K)
    (hz : z ∈ frontier (range I)) (x : X2) :
    (RiemannianFullChartBoundaryGreen.coordinateGreen
      e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz).valueTrace
      =ᵐ[volume]
    (WeakW12LocalBoundaryTrace.separatedTrace
      e μ (C.centres n) hrho hpos hK hKT ψ hψ z hs hz
        (RiemannianCompatibleWeakToW12.toWeak
          I μ b C rho δ hE hrho hpos x) : ℝ → ℝ) := by
  have h := RiemannianFullChartBoundaryTraceOperator.coordinateTrace_coe_ae
    e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  rw [coordinateTrace_eq
    e μ C rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x] at h
  exact h.symm

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianCompatibleWeakTraceW12Local.coordinateValue_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValue_ae

/-- info: 'SteklovLean.RiemannianCompatibleWeakTraceW12Local.coordinateTrace_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace_coe

/-- info: 'SteklovLean.RiemannianCompatibleWeakTraceW12Local.coordinateTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace_eq

/-- info: 'SteklovLean.RiemannianCompatibleWeakTraceW12Local.coordinateGreen_valueTrace_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateGreen_valueTrace_ae

end SteklovLean.RiemannianCompatibleWeakTraceW12Local
