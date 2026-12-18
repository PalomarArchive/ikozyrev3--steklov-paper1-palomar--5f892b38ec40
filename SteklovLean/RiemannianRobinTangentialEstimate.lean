module

public import SteklovLean.RiemannianRobinRellichEstimate
public import SteklovLean.HalfSpaceGreenTangentialTrace

@[expose] public section

/-! # Tangential weak derivative of the physical Robin trace
The same Green tangential trace differentiates the literal cutoff response.
The triangular normalizer contributes its exact positive boundary factor.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology BigOperators Matrix ENNReal
namespace SteklovLean.RiemannianRobinTangentialEstimate
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianBoundaryFrozenNormalizer RiemannianBoundaryGreenTransport
open RiemannianNormalizedRobinConormal RiemannianRobinRellichEstimate
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e



local notation "μ" => volume.restrict upperHalfPlane

/-- The conormal datum factor is also the exact tangential trace energy
factor: the inverse triangular map sends the tangential axis to its positive
dilation without adding a normal component. -/
theorem integral_normalizedFirstTrace_one_sq (P : Patch I C)
    {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (Q : UpperGreenW22Data f J H) :
    (∫ t, normalizedFirstTrace e C P Q 1 t ^ 2) =
      datumFactor e C P * ∫ t, Q.firstTrace 1 t ^ 2 := by
  simp_rw [normalizedFirstTrace, BoundaryMatrixGreenTransport.normalizedFirstTrace,
    BoundaryMatrixGreenTransport.inverseCoeff_one_zero,
    BoundaryMatrixGreenTransport.inverseCoeff_one_one, zero_mul, zero_add, mul_pow]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_div (g := fun t ↦ Q.firstTrace 1 t ^ 2),
    abs_of_pos (frozenBoundaryFluxMatrix_zero_zero_pos e C P), smul_eq_mul]
  simp only [datumFactor, normalizedTraceScale, div_eq_mul_inv, mul_pow, inv_pow, mul_assoc]

/-- A proved boundary estimate gives a genuine weak line derivative of the
same cutoff response. No derivative of the load, new solution or assumed
H¹ membership is used. -/
theorem exists_weakLine (P : Patch I C) (v : CoordinatePlane → ℝ)
    (J : Fin 2 → CoordinatePlane → ℝ) (u R : ℝ → ℝ)
    (χ a : CoordinatePlane → ℝ) {B : ℝ}
    (hEstimate : BoundaryFirstBound e C P v J u R χ a B) :
    ∃ d : ℝ → ℝ,
      MemLp (fun t ↦ a (boundaryPoint t) * u t) 2 volume ∧ MemLp d 2 volume ∧
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (fun t ↦ a (boundaryPoint t) * u t) d 1 univ ∧
      (∫ t, d t ^ 2) ≤ (datumFactor e C P)⁻¹ * B := by
  obtain ⟨H, Q, _hsf, _hsJ, _hsH, hvalue, _hconormal, _hfirstL, _hsourceL, hb⟩ := hEstimate
  refine ⟨Q.firstTrace 1, Q.valueTrace_memLp.ae_eq hvalue, Q.firstTrace_memLp 1, ?_, ?_⟩
  · exact (HalfSpaceGreenTangentialTrace.weakLine Q).congr_ae_on
      (hvalue.mono fun _ ht _ ↦ ht) (.of_forall fun _ _ ↦ rfl)
  · have hn : 0 ≤ ∫ t, normalizedFirstTrace e C P Q 0 t ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have ht : (∫ t, normalizedFirstTrace e C P Q 1 t ^ 2) ≤ B := by
      linarith only [hb, hn]
    rw [integral_normalizedFirstTrace_one_sq e C P Q] at ht
    have he := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (datumFactor_pos e C P).le)
    simpa only [← mul_assoc, inv_mul_cancel₀ (datumFactor_pos e C P).ne', one_mul] using he

end SteklovLean.RiemannianRobinTangentialEstimate

/-- info: 'SteklovLean.RiemannianRobinTangentialEstimate.integral_normalizedFirstTrace_one_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinTangentialEstimate.integral_normalizedFirstTrace_one_sq

/-- info: 'SteklovLean.RiemannianRobinTangentialEstimate.exists_weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinTangentialEstimate.exists_weakLine
