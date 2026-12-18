module

public import SteklovLean.RiemannianCorrectedHessianLocalL2
public import SteklovLean.FullChartAffineWeakJet
public import SteklovLean.WeakW12LocalTraceClassical

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianCenteredBoundaryHessianL2
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric DirichletEnergySeminorm
open FullChartAffineWeakJet AffineHaarWeakTransport
open InvariantFieldChartLimits ImmersionFluxDerivatives
open WeakW12LocalTraceClassical
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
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
  (c : M) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

open WeakCotangentTransition WeakCorrectedHessianTransition CovariantHessianTransition
open InducedLeviChristoffelTransition

/-- L2 connection-corrected readings on a compact touching the boundary.
Only the already obtained whole-compact L2 data are required. -/
theorem coefficient (μ : Measure CoordinatePlane)
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hKT : K ⊆ (T).symm ⁻¹' (extChartAt I c).target)
    (J : Fin 2 → CoordinatePlane → ℝ) (Q : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 (μ.restrict K))
    (hQ : ∀ i j, MemLp (Q i j) 2 (μ.restrict K)) (i j : Fin 2) :
    MemLp (fun x ↦ correctedChartHessian
      (basisCovector b (fun k ↦ J k x)) (basisBilinear b (fun k l ↦ Q k l x))
      (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c
        ((extChartAt I c).symm ((T).symm x))) (b i) (b j))
      2 (μ.restrict K) := by
  have hc (k : Fin 2) : ContinuousOn (fun x ↦ (b).coord k
      (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c
        ((extChartAt I c).symm ((T).symm x)) (b i) (b j))) K := by
    apply ((b).coord k).toContinuousLinearMap.continuous.comp_continuousOn
    apply (RiemannianChartHessian.continuousOn_coefficients_apply I b c i j).comp
    · exact (continuousOn_extChartAt_symm c).comp (T).symm.continuous.continuousOn hKT
    · intro x hx
      simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hx)
  have hm (k : Fin 2) := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
    (hJ k) hK (hc k)
  have hsum := memLp_finsetSum Finset.univ (fun k _ ↦ hm k)
  convert (hQ i j).sub hsum using 1
  ext x
  simp [correctedChartHessian_apply, basisBilinear_apply_basis, basisCovector_apply, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Finite basis readings control the full model tensor over the centered plane. -/
theorem tensor_of_readings (μ : Measure CoordinatePlane) (b0 : Basis (Fin 2) ℝ E)
    (A : CoordinatePlane → E →L[ℝ] E →L[ℝ] ℝ) (K : Set CoordinatePlane)
    (hA : ∀ i j, MemLp (fun y ↦ A y (b0 i) (b0 j)) 2 (μ.restrict K)) :
    MemLp A 2 (μ.restrict K) := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
  let units : Fin 2 → Fin 2 → E →L[ℝ] E →L[ℝ] ℝ := fun i j ↦ (b0.coord i).toContinuousLinearMap.smulRight
    (b0.coord j).toContinuousLinearMap
  have hm (i j : Fin 2) : MemLp (fun y ↦ A y (b0 i) (b0 j) • units i j) 2 (μ.restrict K) := by
    apply (hA i j).of_le_mul (E := E →L[ℝ] E →L[ℝ] ℝ) (f := fun y ↦ A y (b0 i) (b0 j) • units i j) (c := ‖units i j‖) ((hA i j).aestronglyMeasurable.smul_const (units i j))
    refine Filter.Eventually.of_forall ?_
    intro y
    change ‖A y (b0 i) (b0 j) • units i j‖ ≤ ‖units i j‖ * ‖A y (b0 i) (b0 j)‖
    rw [norm_smul, mul_comm]
  have hsum : MemLp (fun y ↦ ∑ i : Fin 2, ∑ j : Fin 2, A y (b0 i) (b0 j) • units i j)
      2 (μ.restrict K) :=
    memLp_finsetSum Finset.univ (fun i _ ↦
      memLp_finsetSum Finset.univ (fun j _ ↦ hm i j))
  convert hsum using 1
  ext y v w
  have hex : A y = ∑ i : Fin 2, ∑ j : Fin 2, A y (b0 i) (b0 j) • units i j := by
    apply ContinuousLinearMap.coe_injective
    apply b0.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply b0.ext
    intro j
    fin_cases i <;> fin_cases j <;> simp [units]
  exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L v w) hex

/-- The full connection-corrected model tensor is Bochner L2 up to the boundary. -/
theorem tensor (μ : Measure CoordinatePlane)
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hKT : K ⊆ (T).symm ⁻¹' (extChartAt I c).target)
    (J : Fin 2 → CoordinatePlane → ℝ) (Q : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 (μ.restrict K))
    (hQ : ∀ i j, MemLp (Q i j) 2 (μ.restrict K)) :
    MemLp (fun x ↦ correctedChartHessian
      (basisCovector b (fun k ↦ J k x)) (basisBilinear b (fun k l ↦ Q k l x))
      (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c
        ((extChartAt I c).symm ((T).symm x))))
      2 (μ.restrict K) := by
  apply tensor_of_readings μ b
  exact coefficient e c z μ hK hKT J Q hJ hQ

end SteklovLean.RiemannianCenteredBoundaryHessianL2

/-- info: 'SteklovLean.RiemannianCenteredBoundaryHessianL2.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredBoundaryHessianL2.coefficient

/-- info: 'SteklovLean.RiemannianCenteredBoundaryHessianL2.tensor_of_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredBoundaryHessianL2.tensor_of_readings

/-- info: 'SteklovLean.RiemannianCenteredBoundaryHessianL2.tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredBoundaryHessianL2.tensor
