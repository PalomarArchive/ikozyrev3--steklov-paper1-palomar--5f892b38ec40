module

public import SteklovLean.FullChartFractionalTraceOperator
public import SteklovLean.HalfSpaceTangentialTrace

@[expose] public section

/-!
# A coherent fractional value and first-derivative boundary jet

At one geometrically chosen scale, the actual H³/² value trace and both
H¹/² first-derivative traces are bounded linear maps on the original
compatible completion. All three are identified with their existing line L²
traces. The tangential map is the rescaled derivative of the value map.
Metric conormal coefficients and physical boundary chart gluing remain separate.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartBoundaryJetTrace

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryDensity
open HalfSpaceW22Extension HalfSpaceInwardMollifier HalfSpaceFractionalTraceLimits
open FullChartBoundaryTraceOperator FullChartFractionalTraceOperator
open BoundaryLineFourierReading BoundaryCircle BoundaryTangentialDerivative HalfSpaceTangentialTrace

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

/-- The tangential fractional limit reads the existing geometric L²
trace of actual coordinate derivative 1. -/
theorem coordinate_tangentialLimit_zero_eq
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE))
    (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) {R scale : ℝ}
    (hs : ∀ k, tsupport (smoothSeq (coordinateValue e μ C F rho δ hE n (K := K) ψ z x) k) ⊆
      {q | |q 1| ≤ R}) (hfit : R < scale * Real.pi) (hscale : 0 < scale) :
    let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (tangentialLimit A hs hfit hscale) = lineFourier hscale
        (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz 1 x) := by
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
  have hsa : ∀ k, tsupport (A.seq k) ⊆ {q | |q 1| ≤ R} := hs
  have he : firstL2 A 1 =
      coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz 1 x := by
    rw [coordinateFirstTrace_eq]
    rfl
  exact (tangentialLimit_zero_eq A hsa hfit hscale).trans (congrArg (lineFourier hscale) he)

/-- Any fractional value with the proved L² reading has the same
tangential derivative as the constructed geometric trace. -/
theorem coordinate_tangentialDerivative_trace_eq
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE))
    (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) {R scale : ℝ}
    (hs : ∀ k, tsupport (smoothSeq (coordinateValue e μ C F rho δ hE n (K := K) ψ z x) k) ⊆
      {q | |q 1| ≤ R}) (hfit : R < scale * Real.pi) (hscale : 0 < scale)
    (v : ActualBoundarySobolevScale.B32 Unit)
    (hv : conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) v =
      lineFourier hscale (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x)) :
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (tangentialDerivative scale v) = lineFourier hscale
        (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz 1 x) := by
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
  have hsa : ∀ k, tsupport (A.seq k) ⊆ {q | |q 1| ≤ R} := hs
  have H := (coordinate_limits_zero_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
    hcut hz hs hfit hscale).1
  have he : v = valueLimit A hsa hfit hscale :=
    conjugateSymmetricFiniteHsInclusion_injective (by norm_num : (0 : ℝ) ≤ 3 / 2) (hv.trans H.symm)
  rw [he]
  exact coordinate_tangentialLimit_zero_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
    hcut hz hs hfit hscale

/-- A prescribed support strip and scale produce the coherent fractional
value/gradient jet, allowing metric coefficients to use that same scale. -/
theorem fractional_jet_operators_of_strip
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
        (G : Fin 2 → X →L[ℝ] ActualBoundarySobolevScale.B12 Unit),
        G 1 = (tangentialDerivative scale).comp T ∧
        ∀ x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T x) =
            lineFourier hscale
              (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) ∧
          (∀ i, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (G i x) =
            lineFourier hscale
              (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x)) ∧
          ‖T x‖ ^ 2 + ∑ i : Fin 2, ‖G i x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨B, hB, T, N, H⟩ := fractional_operators_of_strip e μ C F rho δ hE hrho hpos
    n hK hKT ψ hψ z hcut hz hstrip hfit hscale
  let U := (tangentialDerivative scale).comp T
  let G := fun i : Fin 2 ↦ if i = 0 then N else U
  have hU x : conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (U x) =
      lineFourier hscale
        (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz 1 x) :=
    coordinate_tangentialDerivative_trace_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
      hcut hz (hstrip x) hfit hscale (T x) (H x).1
  have hUnorm x : ‖U x‖ ^ 2 ≤ scale⁻¹ ^ 2 * (B * ‖x‖ ^ 2) := by
    calc
      _ ≤ (scale⁻¹ * ‖T x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_tangentialDerivative_le hscale (T x)) 2
      _ = scale⁻¹ ^ 2 * ‖T x‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (H x).2.2.1 (sq_nonneg _)
  refine ⟨(2 + scale⁻¹ ^ 2) * B, mul_nonneg (by positivity) hB,
    T, G, by simp [G, U], fun x ↦ ⟨(H x).1, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact (H x).2.1
    · exact hU x
  · simp only [Fin.sum_univ_two]
    change ‖T x‖ ^ 2 + (‖N x‖ ^ 2 + ‖U x‖ ^ 2) ≤ _
    calc
      _ ≤ B * ‖x‖ ^ 2 + (B * ‖x‖ ^ 2 + scale⁻¹ ^ 2 * (B * ‖x‖ ^ 2)) :=
        add_le_add (H x).2.2.1 (add_le_add (H x).2.2.2 (hUnorm x))
      _ = _ := by ring

/-- Value and both first derivatives form one bounded linear boundary
jet at a single scale, with their genuine L² readings and derivative relation. -/
theorem exists_common_fractional_jet_operators
    (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    let X := UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    ∃ (scale : ℝ) (hscale : 0 < scale) (B : ℝ), 0 ≤ B ∧
      ∃ (T : X →L[ℝ] ActualBoundarySobolevScale.B32 Unit)
        (G : Fin 2 → X →L[ℝ] ActualBoundarySobolevScale.B12 Unit),
        G 1 = (tangentialDerivative scale).comp T ∧
        ∀ x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T x) =
            lineFourier hscale
              (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) ∧
          (∀ i, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (G i x) =
            lineFourier hscale
              (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x)) ∧
          ‖T x‖ ^ 2 + ∑ i : Fin 2, ‖G i x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨R, hR, hbound⟩ := exists_common_coordinate_strip e μ C F rho δ hE n hK ψ z
  let scale := (R + 2) / Real.pi
  have hfit : R + 1 < scale * Real.pi := by
    dsimp only [scale]
    rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    linarith
  have hscale : 0 < scale := div_pos (by linarith) Real.pi_pos
  obtain ⟨B, hB, T, G, hG, H⟩ := fractional_jet_operators_of_strip
    e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz
    (fun x ↦ (hbound x).2) hfit hscale
  exact ⟨scale, hscale, B, hB, T, G, hG, H⟩

/-- At a physical boundary point, full-chart geometry chooses the cutoff
and produces the coherent fractional value/gradient jet on the whole completion. -/
theorem exists_boundary_fractional_jet_operators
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
          (G : Fin 2 → X →L[ℝ] ActualBoundarySobolevScale.B12 Unit),
          G 1 = (tangentialDerivative scale).comp T ∧
          ∀ x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T x) =
              lineFourier hscale
                (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) ∧
            (∀ i, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (G i x) =
              lineFourier hscale
                (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x)) ∧
            ‖T x‖ ^ 2 + ∑ i : Fin 2, ‖G i x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨K, ψ, hK, hKT, hψ, hcs, hone, _, hcut⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff ((𝓡∂ 2).transContinuousLinearEquiv e)
      (C.centres n) hzT
  exact ⟨K, ψ, hK, hKT, hψ, hcut, hcs, hone,
    exists_common_fractional_jet_operators e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz⟩

/-- info: 'SteklovLean.FullChartBoundaryJetTrace.fractional_jet_operators_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fractional_jet_operators_of_strip

/-- info: 'SteklovLean.FullChartBoundaryJetTrace.coordinate_tangentialLimit_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinate_tangentialLimit_zero_eq

/-- info: 'SteklovLean.FullChartBoundaryJetTrace.coordinate_tangentialDerivative_trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinate_tangentialDerivative_trace_eq

/-- info: 'SteklovLean.FullChartBoundaryJetTrace.exists_common_fractional_jet_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_common_fractional_jet_operators

/-- info: 'SteklovLean.FullChartBoundaryJetTrace.exists_boundary_fractional_jet_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_fractional_jet_operators

end SteklovLean.FullChartBoundaryJetTrace
