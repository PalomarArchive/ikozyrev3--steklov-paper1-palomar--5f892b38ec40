module

public import SteklovLean.WeakW12LocalBoundaryTrace
public import SteklovLean.HalfSpaceWeakFirstFractionalTrace
public import SteklovLean.HalfSpaceInwardSupport
public import SteklovLean.BoundaryPositiveRellich

@[expose] public section

/-! # Bounded H¹/² trace on the full geometric weak W¹,² space
The first-only estimate acts on the constructed approximation of every input.
Geometry supplies one support strip and scale; the existing L² trace is preserved.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.WeakW12FractionalBoundaryTrace
open WeakW12Carrier WeakW12BoundaryCoordinates WeakW12LocalBoundaryTrace
open FullChartAffineWeakJet AffineHaarWeakTransport HalfSpaceW22Extension
open SmoothFirstTraceEstimate BoundaryFourierGraphEstimate
open HalfSpaceWeakFirstFractionalTrace BoundaryCircle BoundaryLineFourierReading

private theorem exists_bounded_lift
    {X Y Z : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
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
variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (c : M) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)

private theorem upper_energy_le (v : Lp ℝ 2 (volume : Measure CoordinatePlane))
    {q : CoordinatePlane → ℝ} (hv : (v : CoordinatePlane → ℝ) =ᵐ[volume] q) :
    upperL2Energy q ≤ ‖v‖ ^ 2 := by
  have he : eLpNorm q 2 (volume.restrict upperHalfPlane) ≤ eLpNorm v 2 volume := by
    rw [eLpNorm_congr_ae hv]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  rw [upperL2Energy, Lp.norm_def]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) he) 2

/-- The first-only coordinate energy is controlled by the original weighted norm. -/
theorem coordinateEnergy_le (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    firstSourceEnergy (coordinateValue e μ c (K := K) ψ z u)
      (fun i ↦ coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u) ≤
      (‖coordinateValueClass (δ := δ) e μ c hrho hpos hK hKT ψ hψ z‖ ^ 2 +
        ∑ i : Fin 2, ‖coordinateFirstClass (δ := δ) e μ c hrho hpos hK hKT ψ hψ z i‖ ^ 2) * ‖u‖ ^ 2 := by
  let V := coordinateValueClass (δ := δ) e μ c hrho hpos hK hKT ψ hψ z
  let D := coordinateFirstClass (δ := δ) e μ c hrho hpos hK hKT ψ hψ z
  have hv := upper_energy_le (V u) (coordinateValue_ae e μ c hrho hpos hK hKT ψ hψ z u)
  have hg (i : Fin 2) := upper_energy_le (D i u) (Filter.EventuallyEq.rfl)
  have hb (T : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      Lp ℝ 2 (volume : Measure CoordinatePlane)) :
      ‖T u‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u) 2
  have hnorm : ‖V u‖ ^ 2 + (∑ i : Fin 2, ‖D i u‖ ^ 2) ≤
      (‖V‖ ^ 2 + ∑ i : Fin 2, ‖D i‖ ^ 2) * ‖u‖ ^ 2 := by
    rw [add_mul, Finset.sum_mul]
    exact add_le_add (hb V) (Finset.sum_le_sum (fun i _ ↦ hb (D i)))
  exact (add_le_add hv (Finset.sum_le_sum (fun i _ ↦ hg i))).trans hnorm

variable (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

/-- Geometry fixes one support strip before either input or approximation index. -/
theorem exists_common_strip : ∃ R : ℝ, 0 < R ∧
    ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ, ∀ k,
      tsupport ((coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u).seq k) ⊆
        {q | |q 1| ≤ R} := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  obtain ⟨R, hR, hbound⟩ := HalfSpaceInwardSupport.exists_common_strip (hK.image T.continuous)
  refine ⟨R + 1, by linarith, fun u k ↦ ?_⟩
  apply HalfSpaceInwardSupport.tsupport_smoothSeq_subset_strip
  apply hbound
  apply Subset.trans _ (coordinateValue_tsupport_subset e μ c hK ψ z u)
  apply closure_mono
  intro q hq
  change coordinateValue e μ c (K := K) ψ z u q ≠ 0
  intro he
  apply hq
  by_cases hqu : q ∈ upperHalfPlane
  · simp only [indicator_of_mem hqu, he]
  · exact indicator_of_notMem hqu _

/-- The fractional lift at any scale fitting the common support strip. -/
theorem fractional_operator_of_strip {R scale : ℝ}
    (hstrip : ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ, ∀ k,
      tsupport ((coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u).seq k) ⊆
        {q | |q 1| ≤ R})
    (hfit : R < scale * Real.pi) (hscale : 0 < scale) :
    ∃ T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] ActualBoundarySobolevScale.B12 Unit,
      ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
        conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (T (SeparationQuotient.mk u)) = lineFourier hscale
            (coordinateTrace e μ c hrho hpos hK hKT ψ hψ z hs hz u) := by
  let B0 := ‖coordinateValueClass (δ := δ) e μ c hrho hpos hK hKT ψ hψ z‖ ^ 2 +
    ∑ i : Fin 2, ‖coordinateFirstClass (δ := δ) e μ c hrho hpos hK hKT ψ hψ z i‖ ^ 2
  let B := traceConstant scale 1 * B0
  have hC : 0 ≤ traceConstant scale 1 := traceConstant_nonneg hscale (by norm_num)
  have hB : 0 ≤ B := mul_nonneg hC (by dsimp [B0]; positivity)
  let L := (lineFourier hscale).comp (coordinateTrace (δ := δ) e μ c hrho hpos hK hKT ψ hψ z hs hz)
  obtain ⟨T, hT⟩ := exists_bounded_lift
    (conjugateSymmetricFiniteHsInclusion (κ := Unit) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (conjugateSymmetricFiniteHsInclusion_injective _) L B hB (fun u ↦ by
      let A := coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u
      refine ⟨valueLimit A (hstrip u) hfit hscale, ?_, ?_⟩
      · change _ = lineFourier hscale (coordinateTrace e μ c hrho hpos hK hKT ψ hψ z hs hz u)
        rw [coordinateTrace_eq]
        exact valueLimit_zero_eq A (hstrip u) hfit hscale
      · have H := (norm_valueLimit_sq_le A (hstrip u) hfit hscale).trans
          (mul_le_mul_of_nonneg_left (coordinateEnergy_le e μ c hrho hpos hK hKT ψ hψ z u) hC)
        exact H.trans_eq (mul_assoc _ _ _).symm)
  let Q := SeparationQuotient.liftCLM T (fun _ _ h ↦ (h.map T.continuous).eq)
  exact ⟨Q, fun u ↦ (hT u).1⟩

/-- A bounded H¹/² operator on the entire weak scalar quotient retains the
existing geometric L² reading. No density or second weak derivative is assumed. -/
theorem exists_fractional_operator :
    ∃ (scale : ℝ) (hscale : 0 < scale)
      (T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] ActualBoundarySobolevScale.B12 Unit),
      ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
        conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (T (SeparationQuotient.mk u)) = lineFourier hscale
            (coordinateTrace e μ c hrho hpos hK hKT ψ hψ z hs hz u) := by
  obtain ⟨R, hR, hstrip⟩ := exists_common_strip e μ c hrho hpos hK hKT ψ hψ z hs hz (δ := δ)
  let scale := (R + 1) / Real.pi
  have hfit : R < scale * Real.pi := by
    dsimp [scale]
    rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    linarith
  have hscale : 0 < scale := div_pos (by linarith) Real.pi_pos
  obtain ⟨T, hT⟩ := fractional_operator_of_strip e μ c hrho hpos hK hKT ψ hψ z hs hz hstrip hfit hscale
  exact ⟨scale, hscale, T, hT⟩

/-- Compactness of the actual periodized local trace on the full weak space.
This is the Fourier reading of the existing L² operator, with the same scale
as the fractional construction. Physical reconstruction remains separate. -/
theorem exists_compact_fourier_trace :
    ∃ (scale : ℝ) (hscale : 0 < scale), IsCompactOperator
      ((lineFourier hscale).comp (separatedTrace (δ := δ) e μ c hrho hpos hK hKT ψ hψ z hs hz)) := by
  obtain ⟨scale, hscale, T, hT⟩ := exists_fractional_operator e μ c hrho hpos hK hKT ψ hψ z hs hz (δ := δ)
  refine ⟨scale, hscale, ?_⟩
  have he : (lineFourier hscale).comp (separatedTrace (δ := δ) e μ c hrho hpos hK hKT ψ hψ z hs hz) =
      (conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp T := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
    exact (hT u).symm
  rw [he]
  exact (BoundaryPositiveRellich.isCompact_real_inclusion (by norm_num : (0 : ℝ) < 1 / 2)).comp_clm T

/-- Compactness of the same local Fourier trace at any fitting scale. -/
theorem compact_fourier_trace_of_strip {R scale : ℝ}
    (hstrip : ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ, ∀ k,
      tsupport ((coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u).seq k) ⊆
        {q | |q 1| ≤ R})
    (hfit : R < scale * Real.pi) (hscale : 0 < scale) :
    IsCompactOperator ((lineFourier hscale).comp
      (separatedTrace (δ := δ) e μ c hrho hpos hK hKT ψ hψ z hs hz)) := by
  obtain ⟨T, hT⟩ := fractional_operator_of_strip e μ c hrho hpos hK hKT ψ hψ z hs hz hstrip hfit hscale
  have he : (lineFourier hscale).comp (separatedTrace (δ := δ) e μ c hrho hpos hK hKT ψ hψ z hs hz) =
      (conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp T := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
    exact (hT u).symm
  rw [he]
  exact (BoundaryPositiveRellich.isCompact_real_inclusion (by norm_num : (0 : ℝ) < 1 / 2)).comp_clm T

end SteklovLean.WeakW12FractionalBoundaryTrace

/-- info: 'SteklovLean.WeakW12FractionalBoundaryTrace.coordinateEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FractionalBoundaryTrace.coordinateEnergy_le

/-- info: 'SteklovLean.WeakW12FractionalBoundaryTrace.exists_common_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FractionalBoundaryTrace.exists_common_strip

/-- info: 'SteklovLean.WeakW12FractionalBoundaryTrace.exists_fractional_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FractionalBoundaryTrace.exists_fractional_operator

/-- info: 'SteklovLean.WeakW12FractionalBoundaryTrace.exists_compact_fourier_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FractionalBoundaryTrace.exists_compact_fourier_trace

/-- info: 'SteklovLean.WeakW12FractionalBoundaryTrace.fractional_operator_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FractionalBoundaryTrace.fractional_operator_of_strip

/-- info: 'SteklovLean.WeakW12FractionalBoundaryTrace.compact_fourier_trace_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12FractionalBoundaryTrace.compact_fourier_trace_of_strip
