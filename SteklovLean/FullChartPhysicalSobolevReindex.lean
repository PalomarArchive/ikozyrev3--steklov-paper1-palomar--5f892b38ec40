module

public import SteklovLean.FullChartBoundaryL2Change
public import SteklovLean.FullChartBoundaryCoverEnlargement
public import SteklovLean.FullChartPhysicalSobolevSpace
public import SteklovLean.LocalizedHilbertGraphPhysicalChange

@[expose] public section

/-!
# Isometric reindexing of a complete physical Sobolev description

An enlargement of the original countable atlas retaining the same chart centres
keeps all local physical data. The proved physical L² isometry intertwines actual
localizations, giving isometric equivalence at every nonnegative Sobolev order.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartPhysicalSobolevReindex

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryCoverEnlargement FullChartPhysicalSobolevSpace FullChartGlobalBoundaryMeasure
open FullChartBoundaryLocalizationSystem FullChartBoundaryLineLocalization
open FullChartBoundaryTransition ImmersionCoordinates FiniteCircleSobolevSynthesis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C D : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)}
  {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C F hboundary P Q scale)
  (f : ℕ → ℕ) (hf : ∀ n, D.centres (f n) = C.centres n)

/-- A genuine localization on the enlarged atlas is constructed from the original
windows and weights; its physical intertwining is proved from literal readings. -/
theorem exists_reindexed_localization :
    ∃ B : Localization e D F hboundary (fun i ↦ reindexPatch C D f hf (P i))
      (reindexPartition C D f hf P Q) scale,
      ∀ v, B.localize (boundaryL2Change e C D F hboundary v) = A.localize v := by
  have hmid (i : Fin r) (t : ℝ)
      (ht : t ∈ boundaryCoordinate e (reindexPatch C D f hf (P i)).modelPoint
        (D.centres (reindexPatch C D f hf (P i)).chartIndex) ''
          coreBoundary e D (reindexPatch C D f hf (P i))) : |t| < scale * Real.pi / 2 := by
    apply A.support_margin i t
    rw [modelPoint_reindex] at ht
    simpa only [coreBoundary, reindexPatch, hf] using ht
  obtain ⟨B⟩ := exists_localization e D F hboundary (fun i ↦ reindexPatch C D f hf (P i))
    (reindexPartition C D f hf P Q) scale A.positive_scale hmid
  refine ⟨B, fun v ↦ ?_⟩
  funext i
  apply Lp.ext
  have hB := B.reading i (boundaryL2Change e C D F hboundary v) (v : M → ℝ)
    (EventuallyEq.of_eq (boundaryL2Change_coe e C D F hboundary v))
  have hA := A.reading i v (v : M → ℝ) EventuallyEq.rfl
  simp only [weight, modelPoint_reindex] at hB
  simp only [reindexPartition, reindexPatch, hf] at hB
  exact hB.trans hA.symm

variable {P' : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) D}
  {Q' : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) D P'} {scale' : ℝ}
  (B : Localization e D F hboundary P' Q' scale')
  (hB : ∀ v, B.localize (boundaryL2Change e C D F hboundary v) = A.localize v)
  {s : ℝ} (hs : 0 ≤ s)

/-- Proven physical intertwining gives a full linear isometry at every
nonnegative order, retaining the complete quadratic graph norm. -/
def spaceEquiv : A.Space hs ≃ₗᵢ[ℝ] B.Space hs := by
  let T := LocalizedHilbertGraph.physicalEquiv
    (X := BoundaryL2 e C F hboundary) (X' := BoundaryL2 e D F hboundary) (G := Data r s)
    A.localize B.localize (synthesis hs r)
    (boundaryL2Change e C D F hboundary) hB
  exact T

/-- The full Sobolev isometry retains the actual physical field under atlas change. -/
theorem physical_spaceEquiv (u : A.Space hs) :
    B.physical hs (spaceEquiv A B hB hs u) = boundaryL2Change e C D F hboundary (A.physical hs u) := rfl

/-- Every original local datum is unchanged by the full Sobolev isometry. -/
theorem localData_spaceEquiv (u : A.Space hs) :
    B.localData hs (spaceEquiv A B hB hs u) = A.localData hs u := rfl

end SteklovLean.FullChartPhysicalSobolevReindex

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalSobolevReindex.exists_reindexed_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevReindex.exists_reindexed_localization

/-- info: 'SteklovLean.FullChartPhysicalSobolevReindex.spaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevReindex.spaceEquiv

/-- info: 'SteklovLean.FullChartPhysicalSobolevReindex.physical_spaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevReindex.physical_spaceEquiv

/-- info: 'SteklovLean.FullChartPhysicalSobolevReindex.localData_spaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevReindex.localData_spaceEquiv

end AxiomCheck
