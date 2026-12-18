module

public import SteklovLean.CompatibleWeakToW12
public import SteklovLean.HalfSpaceTraceOrderCompatibility
public import SteklovLean.FullChartBoundaryTraceOperator
public import SteklovLean.WeakW12LocalTraceClassical

@[expose] public section

/-! # Equality of the original second-order and full weak first-order local traces
Both traces read the same scalar in the same physical chart. The actual weak
inclusion and scalar transport give equality without global second-order density.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.CompatibleWeakTraceW12Local
open ImmersionCoordinates BoundaryInteriorAtlas FullChartAffineWeakJet
open LeviCompatibleWeakW22 InvariantWeakW22 RestrictedL2ZeroExtension AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)

local notation "I" => (ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e)
local notation "b" => halfSpaceBasis e
local notation "Raw2" => CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE
local notation "X2" => UniformSpace.Completion Raw2

include hK hKT hψ in
/-- The original raw scalar and the completion's scalar representative
give the same actual zero-extended affine coordinate class. -/
theorem coordinateValue_ae (u : Raw2) :
    WeakW12BoundaryCoordinates.coordinateValue e μ (C.centres n) (K := K) ψ z
        (CompatibleWeakToW12.rawToWeak I μ b C F rho δ hE hrho hpos u) =ᵐ[volume]
      FullChartBoundaryDensity.coordinateValue e μ C F rho δ hE n (K := K) ψ z (u : X2) := by
  let v := CompatibleWeakToW12.rawToWeak I μ b C F rho δ hE hrho hpos u
  let V := zeroExtension μ hK.measurableSet
    (WeakW12ChartLocalization.localizedValue I μ b (C.centres n) hrho hpos hK hKT ψ hψ v)
  have hV := zeroExtension_coe_ae μ hK.measurableSet _
    (WeakW12ChartLocalization.localizedValue_coe_ae I μ b (C.centres n) hrho hpos hK hKT ψ hψ v)
  have hx : (WeakW12Carrier.raw I μ b v).1 =ᵐ[MS.mu0 I μ b rho δ]
      ((show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE (u : X2)) : M → ℝ) :=
    (CompatibleWeakLaplacian.completedValueToW02_coe_ae I μ b C F rho δ hE u).symm
  have hp := CompactChartL2Transport.comp_symm_ae_eq_of_compactWeighted_ae_eq I μ b
    (C.centres n) hrho hpos (2 * δ) hK hKT (ae_restrict_of_ae hx)
  have hi := (ae_eq_restrict_iff_indicator_ae_eq hK.measurableSet).mp
    (Filter.EventuallyEq.mul (Filter.EventuallyEq.rfl (f := ψ)) hp)
  have ht := transportL2_coe_ae μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e z) V (hV.trans hi)
  have hv := WeakW12BoundaryCoordinates.coordinateValue_ae e μ (C.centres n)
    hrho hpos hK hKT ψ hψ z v
  exact hv.symm.trans ht

/-- The original second-order coordinate value trace equals the full weak
first-order trace after the actual bounded inclusion, on every completed input. -/
theorem coordinateTrace_eq
    (hs : tsupport ψ ∩ interior (range I) ⊆ interior K)
    (hz : z ∈ frontier (range I)) (x : X2) :
    FullChartBoundaryTraceOperator.coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x =
      WeakW12LocalBoundaryTrace.separatedTrace e μ (C.centres n) hrho hpos hK hKT ψ hψ z hs hz
        (CompatibleWeakToW12.toWeak I μ b C F rho δ hE hrho hpos x) := by
  obtain ⟨u, rfl⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE
    hrho hpos (C.fullAtlas I) x
  rw [CompatibleWeakToW12.toWeak_coe, WeakW12LocalBoundaryTrace.separatedTrace_mk,
    WeakW12LocalBoundaryTrace.coordinateTrace_eq, FullChartBoundaryTraceOperator.coordinateTrace_eq]
  exact HalfSpaceTraceOrderCompatibility.trace_eq_of_value_ae
    (FullChartBoundaryDensity.coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z (u : X2) hs hz)
    (WeakW12BoundaryCoordinates.coordinateApprox e μ (C.centres n) hrho hpos hK hKT ψ hψ z hs hz
      (CompatibleWeakToW12.rawToWeak I μ b C F rho δ hE hrho hpos u))
    (ae_restrict_of_ae (coordinateValue_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z u).symm)

end SteklovLean.CompatibleWeakTraceW12Local

/-- info: 'SteklovLean.CompatibleWeakTraceW12Local.coordinateValue_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakTraceW12Local.coordinateValue_ae

/-- info: 'SteklovLean.CompatibleWeakTraceW12Local.coordinateTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakTraceW12Local.coordinateTrace_eq
