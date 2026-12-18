module

public import SteklovLean.FullChartFractionalTraceLimits
public import SteklovLean.FullChartBoundaryTraceOperator
public import SteklovLean.HalfSpaceFractionalTraceIdentification

@[expose] public section

/-!
# Bounded linear fractional traces on full geometric boundary charts

The actual fractional limits have exactly the Fourier reading of the already
constructed line L² trace operators. Injectivity of coefficient inclusion
therefore proves linearity; the established geometric estimates give
continuity on the same compatible completion as the geometric Laplacian.
Physical boundary transition/gluing and the metric conormal remain separate.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartFractionalTraceOperator

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryDensity
open HalfSpaceW22Extension HalfSpaceInwardMollifier HalfSpaceFractionalTraceLimits
open HalfSpaceFractionalTraceIdentification FullChartBoundaryTraceOperator
open FullChartFractionalTraceLimits BoundaryLineFourierReading BoundaryCircle
open BoundaryFourierGraphEstimate AffineHaarWeakTransport

private theorem exists_bounded_lift
    {X Y Z : Type*} [NormedAddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (J : Y →L[ℝ] Z) (hJ : Injective J) (L : X →L[ℝ] Z) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x : X, ∃ y : Y, J y = L x ∧ ‖y‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    ∃ T : X →L[ℝ] Y, ∀ x, J (T x) = L x ∧ ‖T x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  let v : X → Y := fun x ↦ (h x).choose
  have hv (x : X) : J (v x) = L x := (h x).choose_spec.1
  let T : X →ₗ[ℝ] Y :=
    { toFun := v
      map_add' := fun x y ↦ hJ (by rw [map_add, hv, hv, hv, map_add])
      map_smul' := fun r x ↦ hJ (by simp only [map_smul, hv, RingHom.id_apply]) }
  have hb (x : X) : ‖T x‖ ≤ Real.sqrt B * ‖x‖ := by
    have H := Real.sqrt_le_sqrt (h x).choose_spec.2
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg _)] at H
    exact H
  exact ⟨T.mkContinuous (Real.sqrt B) hb, fun x ↦ (h x).choose_spec⟩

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

/-- Both fractional limits agree with the Fourier readings of the
already constructed geometric line L² trace operators. -/
theorem coordinate_limits_zero_eq
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE))
    (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {R scale : ℝ}
    (hs : ∀ k, tsupport (smoothSeq (coordinateValue e μ C F rho δ hE n (K := K) ψ z x) k) ⊆
      {q | |q 1| ≤ R}) (hfit : R < scale * Real.pi) (hscale : 0 < scale) :
    let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (valueLimit A hs hfit hscale) = lineFourier hscale
        (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) ∧
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (normalLimit A hs hfit hscale) = lineFourier hscale
        (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz 0 x) := by
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
  have hsa : ∀ k, tsupport (A.seq k) ⊆ {q | |q 1| ≤ R} := hs
  constructor
  · have he : valueL2 A =
        coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x := by
      rw [coordinateTrace_eq]
      rfl
    exact (valueLimit_zero_eq A hsa hfit hscale).trans (congrArg (lineFourier hscale) he)
  · have he : normalL2 A =
        coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz 0 x := by
      rw [coordinateFirstTrace_eq]
      rfl
    exact (normalLimit_zero_eq A hsa hfit hscale).trans (congrArg (lineFourier hscale) he)

/-- A specified common support strip and scale give both fractional
operators, so further derivative readings can use the very same scale. -/
theorem fractional_operators_of_strip
    (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {R scale : ℝ}
    (hstrip : ∀ x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
      ∀ k, tsupport (smoothSeq (coordinateValue e μ C F rho δ hE n (K := K) ψ z x) k) ⊆
        {q | |q 1| ≤ R}) (hfit : R < scale * Real.pi) (hscale : 0 < scale) :
    let X := UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ (T : X →L[ℝ] ActualBoundarySobolevScale.B32 Unit)
        (N : X →L[ℝ] ActualBoundarySobolevScale.B12 Unit),
        ∀ x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T x) =
            lineFourier hscale
              (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) ∧
          conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (N x) =
            lineFourier hscale
              (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz 0 x) ∧
          ‖T x‖ ^ 2 ≤ B * ‖x‖ ^ 2 ∧ ‖N x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  let c := ((haarFactor μ (volume : Measure CoordinatePlane) (coordinateFrame e))⁻¹).toReal ^
    (1 / (2 : ℝ))
  let B0 := c ^ 2 * (3 * ∑ i, ∑ j, ‖FullChartWeakLocalization.localizedReadingsToHaarL2
    ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C F rho δ hE hrho hpos
      n i j hK hKT ψ hψ‖ ^ 2)
  let B := graphTraceConstant scale 1 * B0
  have hC : 0 ≤ graphTraceConstant scale 1 :=
    (graphTraceConstant_pos hscale (by norm_num)).le
  have hB : 0 ≤ B := mul_nonneg hC (by dsimp only [B0]; positivity)
  let L := (lineFourier hscale).comp
    (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz)
  let D := (lineFourier hscale).comp
    (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz 0)
  obtain ⟨T, hT⟩ := exists_bounded_lift
    (conjugateSymmetricFiniteHsInclusion (κ := Unit) (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (conjugateSymmetricFiniteHsInclusion_injective _) L B hB (fun x ↦ by
      let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
      have hs : ∀ k, tsupport (A.seq k) ⊆ {q | |q 1| ≤ R} := hstrip x
      refine ⟨valueLimit A hs hfit hscale,
        (coordinate_limits_zero_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
          hcut hz hs hfit hscale).1, ?_⟩
      have H := (norm_valueLimit_sq_le A hs hfit hscale).trans
        (mul_le_mul_of_nonneg_left
          (coordinateSourceEnergy_le e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x) hC)
      change ‖valueLimit A hs hfit hscale‖ ^ 2 ≤ B * ‖x‖ ^ 2
      calc
        _ ≤ graphTraceConstant scale 1 * (B0 * ‖x‖ ^ 2) := H
        _ = B * ‖x‖ ^ 2 := (mul_assoc _ _ _).symm)
  obtain ⟨N, hN⟩ := exists_bounded_lift
    (conjugateSymmetricFiniteHsInclusion (κ := Unit) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (conjugateSymmetricFiniteHsInclusion_injective _) D B hB (fun x ↦ by
      let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
      have hs : ∀ k, tsupport (A.seq k) ⊆ {q | |q 1| ≤ R} := hstrip x
      refine ⟨normalLimit A hs hfit hscale,
        (coordinate_limits_zero_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
          hcut hz hs hfit hscale).2, ?_⟩
      have H := (norm_normalLimit_sq_le A hs hfit hscale).trans
        (mul_le_mul_of_nonneg_left
          (coordinateSourceEnergy_le e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x) hC)
      change ‖normalLimit A hs hfit hscale‖ ^ 2 ≤ B * ‖x‖ ^ 2
      calc
        _ ≤ graphTraceConstant scale 1 * (B0 * ‖x‖ ^ 2) := H
        _ = B * ‖x‖ ^ 2 := (mul_assoc _ _ _).symm)
  exact ⟨B, hB, T, N, fun x ↦ ⟨(hT x).1, (hN x).1, (hT x).2, (hN x).2⟩⟩

/-- The actual fractional limits lift the existing L² operators to
bounded linear H³/² and H¹/² operators on the original geometric completion. -/
theorem exists_common_fractional_operators
    (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    let X := UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    ∃ (scale : ℝ) (hscale : 0 < scale) (B : ℝ), 0 ≤ B ∧
      ∃ (T : X →L[ℝ] ActualBoundarySobolevScale.B32 Unit)
        (N : X →L[ℝ] ActualBoundarySobolevScale.B12 Unit),
        ∀ x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T x) =
            lineFourier hscale
              (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) ∧
          conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (N x) =
            lineFourier hscale
              (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz 0 x) ∧
          ‖T x‖ ^ 2 ≤ B * ‖x‖ ^ 2 ∧ ‖N x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨R, hR, hbound⟩ := exists_common_coordinate_strip e μ C F rho δ hE n hK ψ z
  let scale := (R + 2) / Real.pi
  have hfit : R + 1 < scale * Real.pi := by
    dsimp only [scale]
    rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    linarith
  have hscale : 0 < scale := div_pos (by linarith) Real.pi_pos
  obtain ⟨B, hB, T, N, H⟩ := fractional_operators_of_strip e μ C F rho δ hE hrho hpos
    n hK hKT ψ hψ z hcut hz (fun x ↦ (hbound x).2) hfit hscale
  exact ⟨scale, hscale, B, hB, T, N, H⟩

/-- The full-chart geometry supplies the cutoff and both bounded linear
fractional operators at every actual boundary point in the chart target. -/
theorem exists_boundary_fractional_operators
    (hzT : z ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    let X := UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    ∃ (K : Set E) (ψ : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
      (hψ : ContDiff ℝ ∞ ψ)
      (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K),
      HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 z] 1 ∧
      ∃ (scale : ℝ) (hscale : 0 < scale) (B : ℝ), 0 ≤ B ∧
        ∃ (T : X →L[ℝ] ActualBoundarySobolevScale.B32 Unit)
          (N : X →L[ℝ] ActualBoundarySobolevScale.B12 Unit),
          ∀ x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T x) =
              lineFourier hscale
                (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) ∧
            conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (N x) =
              lineFourier hscale
                (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz 0 x) ∧
            ‖T x‖ ^ 2 ≤ B * ‖x‖ ^ 2 ∧ ‖N x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨K, ψ, hK, hKT, hψ, hcs, hone, _, hcut⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff ((𝓡∂ 2).transContinuousLinearEquiv e)
      (C.centres n) hzT
  exact ⟨K, ψ, hK, hKT, hψ, hcut, hcs, hone,
    exists_common_fractional_operators e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz⟩

/-- info: 'SteklovLean.FullChartFractionalTraceOperator.coordinate_limits_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinate_limits_zero_eq

/-- info: 'SteklovLean.FullChartFractionalTraceOperator.exists_common_fractional_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_common_fractional_operators

/-- info: 'SteklovLean.FullChartFractionalTraceOperator.exists_boundary_fractional_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_fractional_operators

/-- info: 'SteklovLean.FullChartFractionalTraceOperator.fractional_operators_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fractional_operators_of_strip

end SteklovLean.FullChartFractionalTraceOperator
