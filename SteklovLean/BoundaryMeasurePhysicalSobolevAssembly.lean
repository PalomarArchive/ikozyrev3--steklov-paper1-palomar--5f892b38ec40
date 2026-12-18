module

public import SteklovLean.BoundaryMeasurePlateauReturnReading
public import SteklovLean.BoundaryMeasurePhysicalH1Equivalence
public import SteklovLean.FiniteCircleSobolevDenseInclusion

@[expose] public section

/-!
# Assembly of finite Sobolev data on the physical boundary

Plateau-supported circle data are returned patchwise and summed.  The exact
cross-chart reading identifies all localizations of the sum with the bounded
overlap pullbacks, hence places the result in the physical Sobolev graph.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.BoundaryMeasurePhysicalSobolevAssembly

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartGlobalBoundaryMeasure BoundaryMeasureSobolevSpace
open BoundaryMeasurePhysicalSobolevOverlap FullChartPoissonFiniteTrace
open BoundaryMeasurePlateauReturnReading
open BoundaryRealL2 BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open FiniteCircleSobolevSynthesis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M]
  {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {ν : Measure M}
  {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C ν P Q scale) (R : Plateau Q)

local notation "X" => Lp ℝ 2 ν

/-- Bounded physical sum obtained by plateau-returning every finite circle datum. -/
def physicalAssembly {s : ℝ} (hs : 0 ≤ s)
    (T : Fin r → CircleL2 →L[ℝ] X) : Data r s →L[ℝ] X :=
  ∑ j, (T j).comp ((plateauCircleMultiplier e C P Q R scale j).comp
    ((circleSynthesis hs).comp
      (PiLp.proj 2 (fun _ : Fin r ↦ ConjugateSymmetricFiniteHs Unit s) j)))

include A R in
/-- Every target localization of the physical assembly is the sum of the
literal overlap pullbacks of its source data. -/
theorem localize_physicalAssembly {s : ℝ} (hs : 0 ≤ s)
    (T : Fin r → CircleL2 →L[ℝ] X)
    (hT : ∀ j (w : CircleL2) (q : ℝ → ℝ),
      (w : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘
        BoundaryLinePeriodization.parameter scale →
      (T j w : M → ℝ) =ᵐ[ν]
        (FullChartGlobalBoundaryMeasure.coreBoundary e C (P j)).indicator
          (q ∘ FullChartBoundaryTransition.boundaryCoordinate e (P j).modelPoint
            (C.centres (P j).chartIndex)))
    (d : Data r s) (k : Fin r) :
    (A.localize (physicalAssembly (scale := scale) R hs T d) k :
      AddCircle (2 * Real.pi) → ℝ)
      =ᵐ[CircleMeasure] fun θ ↦ ∑ j,
        circlePullback (P := P) (Q := Q) (P' := P) (Q' := Q)
          (scale := scale) (scale' := scale) R k j (circleSynthesis hs (d j)) θ := by
  have heq : A.localize (physicalAssembly (scale := scale) R hs T d) k =
      ∑ j, A.localize (T j (plateauCircleMultiplier e C P Q R scale j
        (circleSynthesis hs (d j)))) k := by
    simp only [physicalAssembly, sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, map_sum]
    rw [Finset.sum_apply]
  rw [heq]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦
      A.localize (T j (plateauCircleMultiplier e C P Q R scale j
        (circleSynthesis hs (d j)))) k),
    ae_all_iff.mpr (fun j ↦ localize_return_plateau A R j k (T j) (hT j)
      (circleSynthesis hs (d j)))] with θ hsum hpieces
  rw [hsum, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ ↦ hpieces j)

include A R in
/-- The order-one physical assembly always belongs to the physical `H¹` graph. -/
theorem physicalAssembly_one_range
    (T : Fin r → CircleL2 →L[ℝ] X)
    (hT : ∀ j (w : CircleL2) (q : ℝ → ℝ),
      (w : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘
        BoundaryLinePeriodization.parameter scale →
      (T j w : M → ℝ) =ᵐ[ν]
        (FullChartGlobalBoundaryMeasure.coreBoundary e C (P j)).indicator
          (q ∘ FullChartBoundaryTransition.boundaryCoordinate e (P j).modelPoint
            (C.centres (P j).chartIndex))) :
    Set.range (physicalAssembly (scale := scale) R
      (by norm_num : (0 : ℝ) ≤ 1) T) ⊆
      Set.range (A.physical (by norm_num : (0 : ℝ) ≤ 1)) := by
  rintro _ ⟨d, rfl⟩
  rw [A.mem_range_physical]
  intro k
  choose g hg using fun j ↦ exists_one_overlap A A R k j (d j)
  refine ⟨∑ j, g j, ?_⟩
  rw [map_sum]
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j ↦ circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (g j)),
    ae_all_iff.mpr hg,
    localize_physicalAssembly A R (by norm_num : (0 : ℝ) ≤ 1) T hT d k]
      with θ hsum hgj hlocal
  rw [hsum, Finset.sum_apply, hlocal]
  exact Finset.sum_congr rfl (fun j _ ↦ hgj j)

include A R in
/-- The order-three-half physical assembly belongs to the physical `H³/²` graph. -/
theorem physicalAssembly_threeHalf_range
    (T : Fin r → CircleL2 →L[ℝ] X)
    (hT : ∀ j (w : CircleL2) (q : ℝ → ℝ),
      (w : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘
        BoundaryLinePeriodization.parameter scale →
      (T j w : M → ℝ) =ᵐ[ν]
        (FullChartGlobalBoundaryMeasure.coreBoundary e C (P j)).indicator
          (q ∘ FullChartBoundaryTransition.boundaryCoordinate e (P j).modelPoint
            (C.centres (P j).chartIndex))) :
    Set.range (physicalAssembly (scale := scale) R
      (by norm_num : (0 : ℝ) ≤ 3 / 2) T) ⊆
      Set.range (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2)) := by
  obtain ⟨_, T32, _, h32⟩ := exists_fractional_matrices A A R
  rintro _ ⟨d, rfl⟩
  rw [A.mem_range_physical]
  intro k
  refine ⟨∑ j, T32 k j (d j), ?_⟩
  rw [map_sum]
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j ↦ circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (T32 k j (d j))),
    ae_all_iff.mpr (fun j ↦ h32 k j (d j)),
    localize_physicalAssembly A R (by norm_num : (0 : ℝ) ≤ 3 / 2) T hT d k]
      with θ hsum hj hlocal
  rw [hsum, Finset.sum_apply, hlocal]
  exact Finset.sum_congr rfl (fun j _ ↦ hj j)

end SteklovLean.BoundaryMeasurePhysicalSobolevAssembly

section AxiomCheck

/-- info: 'SteklovLean.BoundaryMeasurePhysicalSobolevAssembly.physicalAssembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasurePhysicalSobolevAssembly.physicalAssembly

/-- info: 'SteklovLean.BoundaryMeasurePhysicalSobolevAssembly.localize_physicalAssembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasurePhysicalSobolevAssembly.localize_physicalAssembly

/-- info: 'SteklovLean.BoundaryMeasurePhysicalSobolevAssembly.physicalAssembly_one_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasurePhysicalSobolevAssembly.physicalAssembly_one_range

/-- info: 'SteklovLean.BoundaryMeasurePhysicalSobolevAssembly.physicalAssembly_threeHalf_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasurePhysicalSobolevAssembly.physicalAssembly_threeHalf_range

end AxiomCheck
