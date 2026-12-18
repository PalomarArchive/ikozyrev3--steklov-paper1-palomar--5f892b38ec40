module

public import SteklovLean.FullChartBoundaryH1Pullback
public import SteklovLean.FullChartPhysicalSobolevTransferReading
public import SteklovLean.FullChartPhysicalBoundaryH1
public import SteklovLean.PhysicalBanachSpaceChange

@[expose] public section

/-!
# Equivalence of complete physical H¹ descriptions in one countable atlas

Actual weak chart pullbacks reconstruct each target localization of every
physical H¹ field. Equality of the physical ranges and the closed graph theorem
give equivalent complete norms, without an assumed Sobolev transition bound.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartPhysicalSobolevOverlap

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartFiniteBoundaryOverlap FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryOverlapWeights FullChartPhysicalSobolevSpace FullChartGlobalBoundaryMeasure
open ImmersionCoordinates BoundaryLinePeriodization BoundaryInverseParameter BoundaryRealL2
open BoundaryCircle FiniteCircleSobolevSynthesis

private theorem graph_equiv {X G G' Y Y' : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup G'] [InnerProductSpace ℝ G'] [CompleteSpace G']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (L : X →L[ℝ] Y) (L' : X →L[ℝ] Y') (J : G →L[ℝ] Y) (J' : G' →L[ℝ] Y')
    (hp : Injective J)
    (hq : Injective J')
    (hr : range (LocalizedHilbertGraph.physical L J) = range (LocalizedHilbertGraph.physical L' J')) :
    ∃ T : LocalizedHilbertGraph.graph L' J' ≃L[ℝ] LocalizedHilbertGraph.graph L J,
      ∀ u, LocalizedHilbertGraph.physical L J (T u) = LocalizedHilbertGraph.physical L' J' u :=
  PhysicalBanachSpaceChange.exists_equiv_of_range_eq _ _
    (LocalizedHilbertGraph.physical_injective L J hp)
    (LocalizedHilbertGraph.physical_injective L' J' hq) hr

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)}
  {r r' : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P}
  {P' : Fin r' → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q' : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P'} {scale scale' : ℝ}
  (A : Localization e C F hboundary P Q scale)
  (B : Localization e C F hboundary P' Q' scale') (R : Plateau Q')

include A B in
/-- Every H¹ circle datum has an actual H¹ pullback on each geometric overlap. -/
theorem exists_one_overlap (i : Fin r) (j : Fin r')
    (f : ConjugateSymmetricFiniteHs Unit 1) :
    ∃ g : ConjugateSymmetricFiniteHs Unit 1,
      (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) g : AddCircle (2 * Real.pi) → ℝ)
        =ᵐ[CircleMeasure]
      circlePullback (P := P) (Q := Q) (P' := P') (scale := scale) (scale' := scale')
        R i j (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f) := by
  have hKI : parameters e C (P i) (P' j) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi) := by
    intro t ht
    have hm := abs_lt.mp ((overlap_windows A B i j).1 t ht)
    have hpi := mul_pos A.positive_scale Real.pi_pos
    constructor <;> linarith [hm.1, hm.2]
  obtain ⟨g, hg, _⟩ := FullChartBoundaryH1Pullback.exists_pullback e
    (P i).modelPoint (P' j).modelPoint (C.centres (P i).chartIndex) (C.centres (P' j).chartIndex)
    (P i).modelPoint_mem_frontier (P' j).modelPoint_mem_frontier
    (isCompact_parameters e C (P i) (P' j)) (parameters_subset_overlap e C (P i) (P' j))
    B.positive_scale A.positive_scale (overlap_windows A B i j).2 hKI
    (smooth_coefficient e C P Q P' Q' R i j) (support_coefficient e C P Q P' Q' R i j) f
  exact ⟨g, hg⟩

include R in
/-- The same physical H¹ field belongs to every prescribed finite description.
The target data are constructed by summing the actual weak chart pullbacks. -/
theorem one_physical_range_subset :
    range (B.physical (by norm_num : (0 : ℝ) ≤ 1)) ⊆
      range (A.physical (by norm_num : (0 : ℝ) ≤ 1)) := by
  rintro v ⟨u, rfl⟩
  rw [A.mem_range_physical]
  intro i
  choose g hg using fun j ↦ exists_one_overlap A B R i j (B.localData (by norm_num) u j)
  refine ⟨∑ j, g j, ?_⟩
  rw [map_sum]
  have hj (j : Fin r') :
      (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (g j) : AddCircle (2 * Real.pi) → ℝ)
        =ᵐ[CircleMeasure]
      circlePullback (P := P) (Q := Q) (P' := P') (scale := scale) (scale' := scale')
        R i j (B.localize (B.physical (by norm_num) u) j) := by
    have h := hg j
    have he := congrArg (fun f : Fin r' → CircleL2 ↦ f j)
      (B.synthesis_localData (by norm_num : (0 : ℝ) ≤ 1) u)
    change circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (B.localData (by norm_num) u j) =
      B.localize (B.physical (by norm_num) u) j at he
    rw [he] at h
    exact h
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j ↦ circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (g j)), ae_all_iff.mpr hj,
    sum_circlePullback_localize A B R (B.physical (by norm_num : (0 : ℝ) ≤ 1) u) i]
    with θ hsum hθ htarget
  rw [Finset.sum_apply] at hsum
  exact hsum.trans ((Finset.sum_congr rfl (fun j _ ↦ hθ j)).trans htarget)

omit R in
/-- All physical H¹ fields agree for any finite choices within the countable atlas. -/
theorem one_physical_ranges_eq [SecondCountableTopology M] :
    range (A.physical (by norm_num : (0 : ℝ) ≤ 1)) =
      range (B.physical (by norm_num : (0 : ℝ) ≤ 1)) := by
  obtain ⟨RA⟩ := exists_plateau Q
  obtain ⟨RB⟩ := exists_plateau Q'
  exact subset_antisymm (one_physical_range_subset B A RA) (one_physical_range_subset A B RB)

omit R in
/-- The complete physical H¹ descriptions have equivalent norms and unchanged
physical fields, derived from the original geometric inputs. -/
theorem exists_one_equivalence [SecondCountableTopology M] :
    ∃ T : B.Space (by norm_num : (0 : ℝ) ≤ 1) ≃L[ℝ] A.Space (by norm_num : (0 : ℝ) ≤ 1),
      ∀ u, A.physical (by norm_num : (0 : ℝ) ≤ 1) (T u) = B.physical (by norm_num) u := by
  have hr := one_physical_ranges_eq A B
  dsimp only [Localization.physical] at hr
  have T := graph_equiv (X := BoundaryL2 e C F hboundary)
    (G := Data r 1) (G' := Data r' 1) (Y := Fin r → CircleL2) (Y' := Fin r' → CircleL2)
    A.localize B.localize (synthesis (by norm_num : (0 : ℝ) ≤ 1) r)
    (synthesis (by norm_num : (0 : ℝ) ≤ 1) r')
    (synthesis_injective (by norm_num : (0 : ℝ) ≤ 1) r)
    (synthesis_injective (by norm_num : (0 : ℝ) ≤ 1) r')
  apply T
  exact hr

end SteklovLean.FullChartPhysicalSobolevOverlap

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.exists_one_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.exists_one_overlap

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.one_physical_range_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.one_physical_range_subset

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.one_physical_ranges_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.one_physical_ranges_eq

/-- info: 'SteklovLean.FullChartPhysicalSobolevOverlap.exists_one_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevOverlap.exists_one_equivalence
