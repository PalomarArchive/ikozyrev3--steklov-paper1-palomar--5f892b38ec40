module

public import SteklovLean.FullChartBoundaryDensity
public import SteklovLean.HalfSpaceFractionalTraceLimits

@[expose] public section

/-!
# Fractional trace limits on actual full geometric boundary charts

The common support strip is derived from the compact chart buffer. Genuine
interior smooth density then supplies convergent real Sobolev readings, with
one scale and one bound for the whole compatible geometric completion.
Identification with the existing physical L² traces and gluing remain separate.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartFractionalTraceLimits

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryDensity
open HalfSpaceW22Extension HalfSpaceInwardMollifier HalfSpaceFractionalTraceLimits
open SmoothBoundaryFourierJet BoundaryCircle BoundaryFourierGraphEstimate
open AffineHaarWeakTransport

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
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)

/-- The actual weak source energy is controlled by the norm on the same
compatible completion used by the geometric Laplacian. -/
theorem coordinateSourceEnergy_le
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)) :
    let v := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
    let c := ((haarFactor μ (volume : Measure CoordinatePlane) (coordinateFrame e))⁻¹).toReal ^
      (1 / (2 : ℝ))
    sourceEnergy (coordinateValue e μ C F rho δ hE n (K := K) ψ z x)
      (fun i ↦ v.2.1 i) (fun i j ↦ v.2.2 i j) ≤
        c ^ 2 * (3 * ∑ i, ∑ j, ‖FullChartWeakLocalization.localizedReadingsToHaarL2
          ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C F rho δ hE hrho hpos
            n i j hK hKT ψ hψ‖ ^ 2) * ‖x‖ ^ 2 := by
  let v := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
  exact (sourceEnergy_le_norms v.1 v.2.1 v.2.2
    (coordinateValue_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x)).trans
      (transportedJet_energy_le ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        C F rho δ hE hrho hpos n hK hKT ψ hψ volume (coordinateFrame e) (-coordinateFrame e z) x)

include hrho hpos hK hKT hψ in
/-- One geometrically chosen scale gives actual convergent H³/² and H¹/²
readings for every completed input, with a common global norm bound.
The displayed coefficients are those of the original smooth approximations. -/
theorem exists_common_fractional_limits
    (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    ∃ scale : ℝ, 0 < scale ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
        (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
        let u := smoothSeq (coordinateValue e μ C F rho δ hE n (K := K) ψ z x)
        ∃ (vs : ℕ → ActualBoundarySobolevScale.B32 Unit)
          (ns : ℕ → ActualBoundarySobolevScale.B12 Unit)
          (v : ActualBoundarySobolevScale.B32 Unit) (w : ActualBoundarySobolevScale.B12 Unit),
          (∀ k m, (vs k).1 ((), m) = coeff (u k) scale m 0) ∧
          (∀ k m, (ns k).1 ((), m) = coeff (coordDeriv (u k) 0) scale m 0) ∧
          Tendsto vs atTop (𝓝 v) ∧ Tendsto ns atTop (𝓝 w) ∧
          ‖v‖ ^ 2 ≤ B * ‖x‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨R, hR, hbound⟩ := exists_common_coordinate_strip e μ C F rho δ hE n hK ψ z
  let scale := (R + 2) / Real.pi
  have hfit : R + 1 < scale * Real.pi := by
    dsimp only [scale]
    rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    linarith
  have hscale : 0 < scale := div_pos (by linarith) Real.pi_pos
  let c := ((haarFactor μ (volume : Measure CoordinatePlane) (coordinateFrame e))⁻¹).toReal ^
    (1 / (2 : ℝ))
  let B0 := c ^ 2 * (3 * ∑ i, ∑ j, ‖FullChartWeakLocalization.localizedReadingsToHaarL2
    ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C F rho δ hE hrho hpos
      n i j hK hKT ψ hψ‖ ^ 2)
  have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hC : 0 ≤ graphTraceConstant scale 1 :=
    (graphTraceConstant_pos hscale (by norm_num)).le
  refine ⟨scale, hscale, graphTraceConstant scale 1 * B0, mul_nonneg hC hB0, fun x ↦ ?_⟩
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
  have hs : ∀ k, tsupport (A.seq k) ⊆ {q | |q 1| ≤ R + 1} := (hbound x).2
  refine ⟨valueApprox A hs hfit hscale, normalApprox A hs hfit hscale,
    valueLimit A hs hfit hscale, normalLimit A hs hfit hscale,
    fun k m ↦ valueApprox_apply A hs hfit hscale k ((), m),
    fun k m ↦ normalApprox_apply A hs hfit hscale k ((), m),
    valueApprox_tendsto A hs hfit hscale, normalApprox_tendsto A hs hfit hscale, ?_, ?_⟩
  · have H := (norm_valueLimit_sq_le A hs hfit hscale).trans
      (mul_le_mul_of_nonneg_left
        (coordinateSourceEnergy_le e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x) hC)
    simpa only [B0, c, mul_assoc] using H
  · have H := (norm_normalLimit_sq_le A hs hfit hscale).trans
      (mul_le_mul_of_nonneg_left
        (coordinateSourceEnergy_le e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x) hC)
    simpa only [B0, c, mul_assoc] using H

include hrho hpos in
/-- At every physical boundary point in a full chart, the chart geometry
itself supplies the cutoff, common scale, and bounded fractional limits. -/
theorem exists_boundary_fractional_limits
    (hzT : z ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    ∃ (K : Set E) (ψ : E → ℝ) (_hK : IsCompact K)
      (_hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
      (_hψ : ContDiff ℝ ∞ ψ),
      HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 z] 1 ∧
      tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K ∧
      ∃ scale : ℝ, 0 < scale ∧ ∃ B : ℝ, 0 ≤ B ∧
        ∀ x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
          (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
          let u := smoothSeq (coordinateValue e μ C F rho δ hE n (K := K) ψ z x)
          ∃ (vs : ℕ → ActualBoundarySobolevScale.B32 Unit)
            (ns : ℕ → ActualBoundarySobolevScale.B12 Unit)
            (v : ActualBoundarySobolevScale.B32 Unit) (w : ActualBoundarySobolevScale.B12 Unit),
            (∀ k m, (vs k).1 ((), m) = coeff (u k) scale m 0) ∧
            (∀ k m, (ns k).1 ((), m) = coeff (coordDeriv (u k) 0) scale m 0) ∧
            Tendsto vs atTop (𝓝 v) ∧ Tendsto ns atTop (𝓝 w) ∧
            ‖v‖ ^ 2 ≤ B * ‖x‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨K, ψ, hK, hKT, hψ, hcs, hone, _, hcut⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff ((𝓡∂ 2).transContinuousLinearEquiv e)
      (C.centres n) hzT
  exact ⟨K, ψ, hK, hKT, hψ, hcs, hone, hcut,
    exists_common_fractional_limits e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz⟩

/-- info: 'SteklovLean.FullChartFractionalTraceLimits.coordinateSourceEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateSourceEnergy_le

/-- info: 'SteklovLean.FullChartFractionalTraceLimits.exists_common_fractional_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_common_fractional_limits

/-- info: 'SteklovLean.FullChartFractionalTraceLimits.exists_boundary_fractional_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_fractional_limits

end SteklovLean.FullChartFractionalTraceLimits
