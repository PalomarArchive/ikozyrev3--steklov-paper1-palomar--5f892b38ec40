module

public import SteklovLean.BoundaryMeasurePhysicalSobolevAssembly
public import SteklovLean.BoundaryMeasurePlateauSobolevMultiplier
public import SteklovLean.BoundaryMeasurePhysicalSobolevScale

@[expose] public section

/-!
# Density of the physical boundary Sobolev inclusion

The finite circle `H³/² → H¹` density theorem is assembled through the
geometric boundary charts.  Patchwise return maps reconstruct the physical
field, while compatible plateau multipliers make the two assembly orders
commute.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.BoundaryMeasurePhysicalSobolevDensity

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryLineLocalization FullChartGlobalBoundaryMeasure
open BoundaryMeasureSobolevSpace
open FullChartPoissonFiniteTrace BoundaryMeasurePhysicalSobolevAssembly
open BoundaryMeasurePlateauSobolevMultiplier
open BoundaryRealL2 BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open BoundaryLinePeriodization FiniteCircleSobolevSynthesis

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

local notation "BX" => Lp ℝ 2 ν

include A in
/-- The patchwise return identity is independent of the Sobolev order used
to encode the localized datum. -/
theorem globalCircleReturn_localData_ae_of_order
    {s : ℝ} (hs : 0 ≤ s) (i : Fin r)
    (T : CircleL2 →L[ℝ] BX)
    (hT : ∀ (w : CircleL2) (q : ℝ → ℝ),
      (w : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘ parameter scale →
      (T w : M → ℝ) =ᵐ[ν]
        (coreBoundary e C (P i)).indicator
          (q ∘ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)))
    (hν : ∀ᵐ p ∂ν, p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)
    (v : A.Space hs) :
    (T (circleSynthesis hs (A.localData hs v i)) : M → ℝ) =ᵐ[ν]
      fun p ↦ Q.weights i p * (A.physical hs v : M → ℝ) p := by
  let qphys : M → ℝ := A.physical hs v
  let qline : ℝ → ℝ := fun t ↦
    FullChartBoundaryLocalizationSystem.weight e C P Q i t *
      qphys (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t)
  have hcircle :
      (circleSynthesis hs (A.localData hs v i) : AddCircle (2 * Real.pi) → ℝ)
        =ᵐ[CircleMeasure] qline ∘ parameter scale := by
    have hread := A.local_reading hs v qphys .rfl i
    change (circleSynthesis hs (A.localData hs v i) :
        AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ FullChartBoundaryLocalizationSystem.weight e C P Q i
          (parameter scale θ) *
        qphys (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
          (parameter scale θ)) at hread
    exact hread
  have hreturned := hT _ qline hcircle
  filter_upwards [hreturned, hν] with p hreturnedp hpboundaryp
  rw [hreturnedp]
  by_cases hp : p ∈ coreBoundary e C (P i)
  · rw [indicator_of_mem hp]
    dsimp only [qline, qphys, Function.comp_apply]
    have hw := FullChartBoundaryLocalizationSystem.physical_reading_weight
      e C P Q i hpboundaryp
    rw [indicator_of_mem (coreBoundary_subset_source e C (P i) hp),
      Function.comp_apply] at hw
    rw [hw]
    rw [physicalPoint_boundaryCoordinate e (P i).modelPoint
      (C.centres (P i).chartIndex) (P i).modelPoint_mem_frontier
      (coreBoundary_subset_source e C (P i) hp) hpboundaryp]
  · rw [indicator_of_notMem hp]
    have hw : Q.weights i p = 0 := notMem_support.mp fun hsupport ↦ hp
      ⟨Q.support_subset_core i (subset_tsupport _ hsupport), hpboundaryp⟩
    rw [hw, zero_mul]

include A R in
/-- The order-one physical assembly reconstructs every physical `H¹` field
when applied to its actual local data. -/
theorem physicalAssembly_one_localData
    (T : Fin r → CircleL2 →L[ℝ] BX)
    (hT : ∀ j (w : CircleL2) (q : ℝ → ℝ),
      (w : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘ parameter scale →
      (T j w : M → ℝ) =ᵐ[ν]
        (coreBoundary e C (P j)).indicator
          (q ∘ boundaryCoordinate e (P j).modelPoint (C.centres (P j).chartIndex)))
    (hν : ∀ᵐ p ∂ν, p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) :
    physicalAssembly (scale := scale) R (by norm_num : (0 : ℝ) ≤ 1) T
        (A.localData (by norm_num : (0 : ℝ) ≤ 1) u) =
      A.physical (by norm_num : (0 : ℝ) ≤ 1) u := by
  obtain ⟨T1, _, hread1, _, _, hfix⟩ := exists_multipliers A R
  have hplateau (i : Fin r) :
      plateauCircleMultiplier e C P Q R scale i
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1)
            (A.localData (by norm_num : (0 : ℝ) ≤ 1) u i)) =
        circleSynthesis (by norm_num : (0 : ℝ) ≤ 1)
          (A.localData (by norm_num : (0 : ℝ) ≤ 1) u i) := by
    apply Lp.ext
    filter_upwards [plateauCircleMultiplier_coe_ae e C P Q R scale i _,
      hread1 i (A.localData (by norm_num : (0 : ℝ) ≤ 1) u i)] with θ hp hr
    rw [hp]
    change lineWeight e (P i).modelPoint (C.centres (P i).chartIndex)
      (R.cutoff i) (parameter scale θ) * _ = _
    rw [← hr, hfix i u]
  simp only [physicalAssembly, sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, hplateau]
  apply Lp.ext
  have hlocal : ∀ i,
      (T i (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1)
        (A.localData (by norm_num : (0 : ℝ) ≤ 1) u i)) : M → ℝ) =ᵐ[ν]
        fun p ↦ Q.weights i p *
          (A.physical (by norm_num : (0 : ℝ) ≤ 1) u : M → ℝ) p :=
    fun i ↦ globalCircleReturn_localData_ae_of_order A
      (by norm_num : (0 : ℝ) ≤ 1) i (T i) (hT i) hν u
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦
      T i (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1)
        (A.localData (by norm_num : (0 : ℝ) ≤ 1) u i))),
    ae_all_iff.mpr hlocal, hν] with p hsum hread hp
  rw [hsum]
  simp only [Finset.sum_apply, hread, ← Finset.sum_mul, Q.sum_eq_one hp, one_mul]

include A R in
/-- The order-three-half physical assembly also reconstructs every physical
`H³/²` field from its actual local data.  The plateau identity is proved at
the level of the common circle `L²` reading, so it does not require a new
fractional multiplier hypothesis. -/
theorem physicalAssembly_threeHalf_localData
    (T : Fin r → CircleL2 →L[ℝ] BX)
    (hT : ∀ j (w : CircleL2) (q : ℝ → ℝ),
      (w : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘ parameter scale →
      (T j w : M → ℝ) =ᵐ[ν]
        (coreBoundary e C (P j)).indicator
          (q ∘ boundaryCoordinate e (P j).modelPoint (C.centres (P j).chartIndex)))
    (hν : ∀ᵐ p ∂ν, p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)) :
    physicalAssembly (scale := scale) R (by norm_num : (0 : ℝ) ≤ 3 / 2) T
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) u) =
      A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) u := by
  have hplateau (i : Fin r) :
      plateauCircleMultiplier e C P Q R scale i
          (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) u i)) =
        circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) u i) := by
    apply Lp.ext
    let q : M → ℝ := A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) u
    have hread := A.local_reading (by norm_num : (0 : ℝ) ≤ 3 / 2) u q .rfl i
    filter_upwards [plateauCircleMultiplier_coe_ae e C P Q R scale i _, hread]
      with theta hmul hreadtheta
    rw [hmul, hreadtheta]
    change lineWeight e (P i).modelPoint (C.centres (P i).chartIndex)
        (R.cutoff i) (parameter scale theta) *
          (FullChartBoundaryLocalizationSystem.weight e C P Q i
            (parameter scale theta) * q
              (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
                (parameter scale theta))) = _
    rw [← mul_assoc, lineWeight_plateau_mul_weight e C P Q R i]
  simp only [physicalAssembly, sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, hplateau]
  apply Lp.ext
  have hlocal : ∀ i,
      (T i (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) u i)) : M → ℝ) =ᵐ[ν]
        fun p ↦ Q.weights i p *
          (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) u : M → ℝ) p :=
    fun i ↦ globalCircleReturn_localData_ae_of_order A
      (by norm_num : (0 : ℝ) ≤ 3 / 2) i (T i) (hT i) hν u
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦
      T i (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) u i))),
    ae_all_iff.mpr hlocal, hν] with p hsum hread hp
  rw [hsum]
  simp only [Finset.sum_apply, hread, ← Finset.sum_mul, Q.sum_eq_one hp, one_mul]

include A R in
/-- The actual physical inclusion `H³/² → H¹` has dense range.  All maps in
the transfer are constructed from the finite boundary atlas and its plateau
partition. -/
theorem denseRange_inclusion
    (T : Fin r → CircleL2 →L[ℝ] BX)
    (hT : ∀ j (w : CircleL2) (q : ℝ → ℝ),
      (w : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘ parameter scale →
      (T j w : M → ℝ) =ᵐ[ν]
        (coreBoundary e C (P j)).indicator
          (q ∘ boundaryCoordinate e (P j).modelPoint (C.centres (P j).chartIndex)))
    (hν : ∀ᵐ p ∂ν, p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    DenseRange (A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (1 : ℝ) ≤ 3 / 2)) := by
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have h32 : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have hle : (1 : ℝ) ≤ 3 / 2 := by norm_num
  letI : NormedSpace ℝ (A.Space (s := (1 : ℝ)) h1) := inferInstance
  letI : NormedSpace ℝ (A.Space (s := (3 / 2 : ℝ)) h32) := inferInstance
  change DenseRange (A.inclusion h1 h32 hle)
  obtain ⟨assemble1, hassemble1⟩ :=
    @PhysicalBanachSpaceChange.exists_lift_of_range_subset
      (A.Space (s := (1 : ℝ)) h1) (Data r (1 : ℝ)) BX
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (A.physical (s := (1 : ℝ)) h1)
      (physicalAssembly (s := (1 : ℝ)) (scale := scale) R
        h1 T)
      (A.physical_injective (s := (1 : ℝ)) h1)
      (physicalAssembly_one_range A R T hT)
  obtain ⟨assemble32, hassemble32⟩ :=
    @PhysicalBanachSpaceChange.exists_lift_of_range_subset
      (A.Space (s := (3 / 2 : ℝ)) h32) (Data r (3 / 2 : ℝ)) BX
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (A.physical (s := (3 / 2 : ℝ)) h32)
      (physicalAssembly (s := (3 / 2 : ℝ)) (scale := scale) R
        h32 T)
      (A.physical_injective (s := (3 / 2 : ℝ)) h32)
      (physicalAssembly_threeHalf_range A R T hT)
  refine @FiniteCircleSobolevDenseInclusion.denseRange_of_assembly
    (Data r (3 / 2 : ℝ)) (Data r (1 : ℝ))
    (A.Space (s := (3 / 2 : ℝ)) h32) (A.Space (s := (1 : ℝ)) h1)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    (inclusion (s := (1 : ℝ)) (t := (3 / 2 : ℝ)) r hle)
    (A.inclusion h1 h32 hle)
    assemble32 assemble1 (A.localData h1)
    (FiniteCircleSobolevDenseInclusion.dense_inclusion r) ?_ ?_
  · intro u
    apply A.physical_injective h1
    rw [hassemble1]
    exact physicalAssembly_one_localData A R T hT hν u
  · intro d
    apply A.physical_injective h1
    rw [A.physical_inclusion, hassemble32, hassemble1]
    simp only [physicalAssembly, sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact congrArg (plateauCircleMultiplier e C P Q R scale i)
      (congrFun (synthesis_inclusion h1 r h32 hle d) i).symm

end SteklovLean.BoundaryMeasurePhysicalSobolevDensity

section AxiomCheck

/-- info: 'SteklovLean.BoundaryMeasurePhysicalSobolevDensity.globalCircleReturn_localData_ae_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasurePhysicalSobolevDensity.globalCircleReturn_localData_ae_of_order

/-- info: 'SteklovLean.BoundaryMeasurePhysicalSobolevDensity.physicalAssembly_one_localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasurePhysicalSobolevDensity.physicalAssembly_one_localData

/-- info: 'SteklovLean.BoundaryMeasurePhysicalSobolevDensity.physicalAssembly_threeHalf_localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasurePhysicalSobolevDensity.physicalAssembly_threeHalf_localData

/-- info: 'SteklovLean.BoundaryMeasurePhysicalSobolevDensity.denseRange_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasurePhysicalSobolevDensity.denseRange_inclusion

end AxiomCheck
