module

public import SteklovLean.FullChartPhysicalSobolevSpace
public import SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy

@[expose] public section

/-! # Finite Poisson approximants for full-chart physical H³/² data

The physical boundary Sobolev space stores a finite family of local `B32 Unit` data.  This module
applies the already proved cutoff Poisson construction to every member of that actual finite
family.  Thus the next chart-push step receives one jointly indexed family of smooth local collar
scalars, with exact truncated boundary readings and a total six-slot error tending to zero.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology BigOperators ENNReal ContDiff Manifold

namespace SteklovLean.FullChartH32PoissonApproximation

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open FiniteCircleSobolevSynthesis ProductCollarFinitePoissonField
open ProductCollarPoissonCutoff ProductCollarPoissonCutoffJet
open ProductCollarH32PoissonApproximation
open ProductCollarFiniteCutoffPhysicalEnergy BoundaryRealL2 CircleFourierL2
open FullChartPhysicalSobolevSpace BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartGlobalBoundaryMeasure ImmersionCoordinates

/-- The actual finite smooth cutoff Poisson scalar attached to one member of the finite local
`H³/²` datum. -/
def localFinitePoissonField {r : ℕ} {a : ℝ} (ha : 0 < a) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) : ℝ × ℝ → ℝ :=
  cutoffPoissonRealPlaneField ha (g i) () N

/-- Every local finite representative is smooth of all orders on the coordinate plane. -/
theorem localFinitePoissonField_contDiff {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (localFinitePoissonField ha g N i) :=
  cutoffPoissonRealPlaneField_contDiff ha (g i) () N

/-- The circle-valued boundary reading of one local finite scalar. -/
def localFinitePoissonBoundaryField {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) : AddCircle (2 * Real.pi) → ℝ :=
  cutoffPoissonRealField ha (g i) () N 0

/-- The real-angle plane formula and the circle boundary formula are pointwise the same. -/
theorem localFinitePoissonField_boundary_reading {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (θ : ℝ) :
    localFinitePoissonField ha g N i (0, θ) =
      localFinitePoissonBoundaryField ha g N i (θ : AddCircle (2 * Real.pi)) := by
  unfold localFinitePoissonField localFinitePoissonBoundaryField
    cutoffPoissonRealPlaneField cutoffPoissonRealField
  unfold finitePoissonRealPlaneField finitePoissonRealField
  rw [finitePoissonPlaneField_eq_circle]

/-- Its boundary Fourier coefficients are exactly the genuine `B32` truncation of the same local
physical datum. -/
theorem fourierCoeff_localFinitePoissonField_boundary {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (m : ℤ) :
    fourierCoeff (fun θ : AddCircle (2 * Real.pi) ↦
      (localFinitePoissonBoundaryField ha g N i θ : ℂ)) m =
        (poissonTrunc (g i) N).1 ((), m) := by
  unfold localFinitePoissonBoundaryField
  rw [fourierCoeff_cutoffPoissonRealField_eq_poissonTrunc ha (g i) () N 0 m]
  unfold cutoffPoissonCoeff
  simp

/-- Every component's genuine boundary truncations converge in `H³/²`. -/
theorem tendsto_local_boundary_truncation {r : ℕ} (g : Data r (3 / 2)) (i : Fin r) :
    Tendsto (fun N ↦ poissonTrunc (g i) N) atTop (𝓝 (g i)) :=
  tendsto_poissonTrunc (g i)

/-- The same concrete finite boundary function, placed in the canonical complex `L²` space used
by the physical boundary construction. -/
def localFinitePoissonBoundaryLp {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) : ComplexCircleL2 :=
  ContinuousMap.toLp 2 CircleMeasure ℂ
    ⟨fun θ ↦ (localFinitePoissonBoundaryField ha g N i θ : ℂ), by
      unfold localFinitePoissonBoundaryField cutoffPoissonRealField
      push_cast
      rw [show (fun θ : AddCircle (2 * Real.pi) =>
          (collarCutoff ha 0 : ℂ) * (finitePoissonRealField (g i) () N 0 θ : ℂ)) =
        fun θ => (collarCutoff ha 0 : ℂ) * finitePoissonField (g i) () N 0 θ by
          funext θ
          rw [ofReal_finitePoissonRealField]]
      exact continuous_const.mul (finitePoissonField_continuous_angular (g i) () N 0)⟩

/-- At the boundary, the complex `L²` class of the actual finite Poisson scalar is exactly the
complexification of the canonical real synthesis of the truncated local `H³/²` datum. -/
theorem localFinitePoissonBoundaryLp_eq_complexify_synthesis {r : ℕ} {a : ℝ}
    (ha : 0 < a) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    localFinitePoissonBoundaryLp ha g N i =
      complexify (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (poissonTrunc (g i) N)) := by
  apply circleFourierEquiv.injective
  ext m
  rw [circleFourierEquiv_apply, circleFourierEquiv_apply]
  rw [show fourierCoeff (localFinitePoissonBoundaryLp ha g N i) m =
      fourierCoeff (fun θ => (localFinitePoissonBoundaryField ha g N i θ : ℂ)) m by
    exact fourierCoeff_toLp _ m]
  rw [fourierCoeff_localFinitePoissonField_boundary ha g N i m]
  rw [circleSynthesis_eq_realField]
  exact (BoundaryCircle.IntrinsicHsFractional.fourierCoeff_realField
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (poissonTrunc (g i) N) ((), m)).symm

/-- The actual finite Poisson boundary fields converge in circle `L²` to the genuine local
physical `H³/²` field. -/
theorem tendsto_localFinitePoissonBoundaryLp {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (i : Fin r) :
    Tendsto (fun N ↦ localFinitePoissonBoundaryLp ha g N i) atTop
      (𝓝 (complexify (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (g i)))) := by
  have h := ((complexify.comp (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2))).continuous.tendsto
    (g i)).comp (tendsto_local_boundary_truncation g i)
  rw [show (fun N ↦ localFinitePoissonBoundaryLp ha g N i) =
      fun N ↦ complexify (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (poissonTrunc (g i) N)) by
    funext N
    exact localFinitePoissonBoundaryLp_eq_complexify_synthesis ha g N i]
  change Tendsto (fun N ↦ complexify
    (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (poissonTrunc (g i) N))) atTop
      (𝓝 (complexify (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (g i)))) at h
  exact h

/-- The sum over all physical boundary patches of the omitted cutoff six-slot energies. -/
def totalLocalCutoffEnergyError {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) : ℝ :=
  ∑ i, ∑' p : Unit × ℤ,
    fullProductCollarH2ModeEnergy a
      (cutoffPoissonCoeff ha (g i - poissonTrunc (g i) N) p.1) p.2

/-- The complete cutoff `H²` error tends to zero simultaneously over the actual finite boundary
cover.  No uniform-in-chart assumption is needed because the family is finite. -/
theorem tendsto_totalLocalCutoffEnergyError {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) :
    Tendsto (totalLocalCutoffEnergyError ha g) atTop (𝓝 0) := by
  unfold totalLocalCutoffEnergyError
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ ↦
      tendsto_fullEnergy_cutoffPoissonTrunc_error ha (g i))

section PhysicalLocalization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P) {scale : ℝ}
  (A : Localization e C F hboundary P Q scale)

/-- For an element of the actual physical `H³/²` boundary space, the finite Poisson boundary
fields converge to its genuine localized physical `L²` reading in every patch. -/
theorem tendsto_physical_localization {a : ℝ} (ha : 0 < a)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)) (i : Fin r) :
    Tendsto (fun N ↦ localFinitePoissonBoundaryLp ha
      (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N i) atTop
      (𝓝 (complexify (A.localize
        (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v) i))) := by
  have hread := congrArg (fun q : Fin r → BoundaryRealL2.CircleL2 ↦ q i)
    (A.synthesis_localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v)
  change circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) =
    A.localize (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v) i at hread
  rw [← hread]
  exact tendsto_localFinitePoissonBoundaryLp ha
    (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) i

end PhysicalLocalization

end SteklovLean.FullChartH32PoissonApproximation

section AxiomCheck

/-- info: 'SteklovLean.FullChartH32PoissonApproximation.fourierCoeff_localFinitePoissonField_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonApproximation.fourierCoeff_localFinitePoissonField_boundary

/-- info: 'SteklovLean.FullChartH32PoissonApproximation.tendsto_totalLocalCutoffEnergyError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonApproximation.tendsto_totalLocalCutoffEnergyError

/-- info: 'SteklovLean.FullChartH32PoissonApproximation.tendsto_physical_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonApproximation.tendsto_physical_localization

end AxiomCheck
