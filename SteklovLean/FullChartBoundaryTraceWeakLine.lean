module

public import SteklovLean.FullChartBoundaryJetSystem
public import SteklovLean.BoundaryWeakParameter

@[expose] public section

/-!
# The original patch value and tangential traces form a weak line derivative

The fractional jet already records that its tangential component is the
installed derivative of its H³/² value.  Transporting this identity through
the exact periodization and inverse boundary parameter proves the corresponding
weak derivative statement for the original real-line trace representatives.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryTraceWeakLine

open LeviCompatibleWeakW22 ImmersionCoordinates BoundaryInteriorAtlas
open FullChartFiniteBoundaryCover FullChartCompactBoundaryCompatibility
open FullChartBoundaryJetSystem BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open BoundaryLinePeriodization BoundaryInverseParameter BoundaryWeakParameter
open BoundaryTangentialDerivative WeakDeriv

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
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

variable {P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {scale : ℝ} {hs : 0 < scale}
  (J : Jet e μ C F rho δ hE hrho hpos P scale hs)

private theorem inverse_periodize_ae (v : BoundaryLinePeriodization.LineL2) :
    ∀ᵐ t ∂volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi)),
      (periodize hs v : BoundaryRealL2.CircleL2)
          (angleParameter scale t) = (v : ℝ → ℝ) t := by
  have hp := QuasiMeasurePreserving.ae_eq_comp (angleParameter_quasiMeasurePreserving hs
    (K := Ioo (-scale * Real.pi) (scale * Real.pi)) Ioo_subset_Icc_self)
      (periodize_coe_ae hs v (.rfl))
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with t ht htI
  calc
    _ = ((periodize hs v : BoundaryRealL2.CircleL2) ∘ angleParameter scale) t := rfl
    _ = (((v : ℝ → ℝ) ∘ parameter scale) ∘ angleParameter scale) t := ht
    _ = (v : ℝ → ℝ) (parameter scale (angleParameter scale t)) := rfl
    _ = (v : ℝ → ℝ) t := congrArg (v : ℝ → ℝ)
      (parameter_angleParameter hs (Ioo_subset_Ioc_self htI))

include J

/-- The canonical original value trace has the canonical tangential first
trace as its weak derivative throughout the common nonperiodic window. -/
theorem trace_tangential_weakLine
    (x : Domain e μ C F rho δ hE) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (valueTrace e μ C F rho δ hE hrho hpos P x)
      (firstTrace e μ C F rho δ hE hrho hpos P 1 x) 1
      (Ioo (-scale * Real.pi) (scale * Real.pi)) := by
  have H := b32_tangential_weakLine (J.value x) () hs
  have hj : tangentialDerivative scale (J.value x) = J.first 1 x := by
    have h := DFunLike.congr_fun J.tangential x
    exact h.symm
  have hv0 := inverse_periodize_ae (scale := scale) (hs := hs)
    (valueTrace e μ C F rho δ hE hrho hpos P x)
  have hg0 := inverse_periodize_ae (scale := scale) (hs := hs)
    (firstTrace e μ C F rho δ hE hrho hpos P 1 x)
  have hv : (fun t ↦ (i12 (j32 (J.value x)) ()) (angleParameter scale t)) =ᵐ[
      volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi))]
      valueTrace e μ C F rho δ hE hrho hpos P x := by
    rw [J.value_synthesis x]
    exact hv0
  have hg : (fun t ↦ (i12 (tangentialDerivative scale (J.value x)) ())
      (angleParameter scale t)) =ᵐ[
      volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi))]
      firstTrace e μ C F rho δ hE hrho hpos P 1 x := by
    rw [hj, J.first_synthesis 1 x]
    exact hg0
  exact H.congr_ae_on ((ae_restrict_iff' measurableSet_Ioo).mp hv)
    ((ae_restrict_iff' measurableSet_Ioo).mp hg)

end SteklovLean.FullChartBoundaryTraceWeakLine

/-- info: 'SteklovLean.FullChartBoundaryTraceWeakLine.trace_tangential_weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTraceWeakLine.trace_tangential_weakLine
