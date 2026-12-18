module

public import SteklovLean.FullChartPhysicalBoundaryRellich
public import SteklovLean.BoundaryH1WeakGraph

@[expose] public section

/-!
# Genuine local weak-derivative characterization of physical boundary H¹

Membership of an arbitrary physical L² field in the full H¹ space is precisely
weak L² differentiability of its genuine smooth finite localizations. The
quadratic norm is the physical L² energy plus the actual local Dirichlet energies.
The localizations read literal weighted physical fields by the existing reading
law. Independence of H¹ under different descriptions remains a separate theorem.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartPhysicalSobolevSpace.Localization

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartGlobalBoundaryMeasure ImmersionCoordinates FiniteCircleSobolevSynthesis
open BoundaryWeakAngularDerivative BoundaryRealL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)}
  {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C F hboundary P Q scale)

/-- Every physical L² field belongs to the complete H¹ range exactly when
all its actual weighted localizations have genuine weak L² derivatives. -/
theorem mem_range_physical_one_iff_weak (v : BoundaryL2 e C F hboundary) :
    v ∈ Set.range (A.physical (by norm_num : (0 : ℝ) ≤ 1)) ↔
      ∀ i, ∃ G : CircleL2, HasWeakAngularDeriv (complexify (A.localize v i)) (complexify G) := by
  rw [A.mem_range_physical]
  constructor
  · intro h i
    exact (BoundaryH1WeakGraph.mem_range_iff_weak (A.localize v i)).mp (h i)
  · intro h i
    exact (BoundaryH1WeakGraph.mem_range_iff_weak (A.localize v i)).mpr (h i)

/-- The actual weak derivative of the i-th smooth physical localization. -/
def localDerivativeOne (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) (i : Fin r) : CircleL2 :=
  BoundaryH1WeakGraph.derivative (A.localData (by norm_num) u i)

private theorem synthesis_one_localData (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) (i : Fin r) :
    circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (A.localData (by norm_num) u i) =
      A.localize (A.physical (by norm_num) u) i :=
  congrArg (fun d : Fin r → CircleL2 ↦ d i) (A.synthesis_localData (by norm_num) u)

/-- The derivative satisfies actual integration by parts for the physical
localization; a supplied coefficient identity is unnecessary. -/
theorem localDerivativeOne_weak (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) (i : Fin r) :
    HasWeakAngularDeriv (complexify (A.localize (A.physical (by norm_num) u) i))
      (complexify (A.localDerivativeOne u i)) := by
  rw [← A.synthesis_one_localData u i]
  exact BoundaryH1WeakGraph.derivative_weak (A.localData (by norm_num) u i)

/-- The full physical H¹ norm is an actual local weak Dirichlet energy,
including the physical field and all localized value/derivative slots. -/
theorem norm_one_sq_eq_weak_energy (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) :
    ‖u‖ ^ 2 = ‖A.physical (by norm_num) u‖ ^ 2 +
      ∑ i, (‖A.localize (A.physical (by norm_num) u) i‖ ^ 2 + ‖A.localDerivativeOne u i‖ ^ 2) := by
  rw [A.norm_sq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [BoundaryH1WeakGraph.norm_sq, A.synthesis_one_localData]
  rfl

/-- In the actual line parameter, these same local fields have the weak
inverse-scale derivative and L² control on each compact subwindow. -/
theorem localDerivativeOne_weakLine (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) (i : Fin r) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (fun t ↦ A.localize (A.physical (by norm_num) u) i
        (BoundaryInverseParameter.angleParameter scale t))
      (fun t ↦ scale⁻¹ * A.localDerivativeOne u i (BoundaryInverseParameter.angleParameter scale t)) 1
      (Ioo (-scale * Real.pi) (scale * Real.pi)) :=
  BoundaryWeakParameter.weakLine_locallyL2_of_weakAngular (A.localDerivativeOne_weak u i) A.positive_scale

end SteklovLean.FullChartPhysicalSobolevSpace.Localization

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.mem_range_physical_one_iff_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.mem_range_physical_one_iff_weak

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.localDerivativeOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.localDerivativeOne

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.localDerivativeOne_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.localDerivativeOne_weak

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.norm_one_sq_eq_weak_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.norm_one_sq_eq_weak_energy

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.localDerivativeOne_weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.localDerivativeOne_weakLine
