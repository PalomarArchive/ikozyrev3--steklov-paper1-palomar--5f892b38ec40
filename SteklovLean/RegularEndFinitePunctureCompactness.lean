module

public import SteklovLean.RegularEndCappedTail
public import SteklovLean.RegularEndPunctureAtInfinity

@[expose] public section

/-!
# Compact exact core from finitely many regular ends

The local pole normal form makes the half-radius puncture tails uniformly
deep in the physical ends.  Properness and the finite regular-end cover then
put the complement of those tails in one compact enlarged core.  This proves
the compact-truncation premise of the finite-puncture compactification rather
than retaining it as an independent geometric hypothesis.
-/

noncomputable section

open Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndFinitePunctureCompactness

open ImmersionCoordinates
open ExteriorPunctureChart PuncturedInverseRemainder
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureStandingGeometry
open RegularEndArticleCarrier RegularEndCartesianRestriction
open RegularEndClosedTail RegularEndCompactCore RegularEndPhysicalArea
open RegularEndCappedTail
open RegularEndConformalEmbedding RegularEndConjugateAsymptotics
open RegularEndSmoothConformalEnd RegularEndPunctureAtInfinity

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- A simultaneous physical radius beyond which the pole coordinate of one
regular end lies in its half-radius disk. -/
def halfDiskTailRadius (D : ExteriorRegularGraphEnd F) : ℝ :=
  max D.R
      (max (targetRadius D + valueConstant D)
        (2 * targetRadius D +
          2 * valueConstant D * (targetRadius D)⁻¹)) + 1

theorem radius_le_halfDiskTailRadius (D : ExteriorRegularGraphEnd F) :
    D.R ≤ halfDiskTailRadius D := by
  unfold halfDiskTailRadius
  linarith [le_max_left D.R
    (max (targetRadius D + valueConstant D)
      (2 * targetRadius D + 2 * valueConstant D * (targetRadius D)⁻¹))]

theorem physicalThreshold_lt_halfDiskTailRadius
    (D : ExteriorRegularGraphEnd F) :
    targetRadius D + valueConstant D < halfDiskTailRadius D := by
  unfold halfDiskTailRadius
  linarith [le_trans (le_max_left _ _)
    (le_max_right D.R
      (max (targetRadius D + valueConstant D)
        (2 * targetRadius D + 2 * valueConstant D * (targetRadius D)⁻¹)))]

theorem coordinateThreshold_lt_halfDiskTailRadius
    (D : ExteriorRegularGraphEnd F) :
    2 * targetRadius D + 2 * valueConstant D * (targetRadius D)⁻¹ <
      halfDiskTailRadius D := by
  unfold halfDiskTailRadius
  linarith [le_trans (le_max_right _ _)
    (le_max_right D.R
      (max (targetRadius D + valueConstant D)
        (2 * targetRadius D + 2 * valueConstant D * (targetRadius D)⁻¹)))]

/-- Finite regular-end geometry proves compactness of the exact half-radius
truncation used by `StandingEndGeometry`. -/
theorem isCompact_halfRadius_truncatedCore_of_regularEndCover
    {J : Type*} [Fintype J]
    (D : J → ExteriorRegularGraphEnd F)
    (p : J → OpenPartialHomeomorph M ℂ)
    (hproper : IsProperMap F.toFun)
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (D l).endSet = Set.univ)
    (hT : ∀ l, 0 < targetRadius (D l))
    (htarget : ∀ l, (p l).target =
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius (D l))⁻¹})
    (hphysicalTail : ∀ l,
      {q | q ∈ (D l).endSet ∧
        targetRadius (D l) + valueConstant (D l) < frameRadius (D l) q} ⊆
          (p l).source)
    (hbound : ∀ l z, z ∈ (p l).target →
      frameRadius (D l) ((p l).symm z) ≤
        ‖z‖⁻¹ + 2 * valueConstant (D l) * ‖z‖) :
    IsCompact (truncatedCore p
      (fun l ↦ (targetRadius (D l))⁻¹ / 2)) := by
  let S : J → ℝ := fun l ↦ halfDiskTailRadius (D l)
  have hRS : ∀ l, (D l).R ≤ S l := fun l ↦ radius_le_halfDiskTailRadius (D l)
  have htail : ∀ l, restrictedEnd (hRS l) (D l).chart ⊆ (p l).source := by
    intro l q hq
    rw [restrictedEnd_eq_radiusTail (D l) (hRS l)] at hq
    exact hphysicalTail l
      ⟨hq.1, (physicalThreshold_lt_halfDiskTailRadius (D l)).trans hq.2⟩
  have hsmall : ∀ l q, q ∈ restrictedEnd (hRS l) (D l).chart →
      ‖p l q‖ < (targetRadius (D l))⁻¹ / 2 := by
    intro l q hq
    have hq' := hq
    rw [restrictedEnd_eq_radiusTail (D l) (hRS l)] at hq'
    exact norm_pole_lt_half_of_frameRadius_gt (D l) (hT l) (htarget l)
      (hbound l) (coordinateThreshold_lt_halfDiskTailRadius (D l))
      (htail l hq) hq'.2
  have hcompact : IsCompact (enlargedCore D S K) :=
    isCompact_enlargedCore D S hproper hK
  apply IsCompact.of_isClosed_subset hcompact
    (isClosed_truncatedCore p
      (fun l ↦ (targetRadius (D l))⁻¹ / 2))
  intro q hq
  by_contra hqCore
  have hqunion :
      q ∈ enlargedCore D S K ∪ ⋃ l, restrictedEnd (hRS l) (D l).chart := by
    rw [enlargedCore_cover D S hRS hcover]
    exact Set.mem_univ q
  have hqTail : q ∈ ⋃ l, restrictedEnd (hRS l) (D l).chart :=
    hqunion.resolve_left hqCore
  obtain ⟨l, hql⟩ := Set.mem_iUnion.mp hqTail
  exact (not_lt_of_ge (hq l (htail l hql))) (hsmall l q hql)

/-- The reciprocal normal form stored in the article's smooth puncture data
supplies the physical-radius upper bound used by the finite compactness
argument. -/
theorem articleSmoothPuncture_frameRadius_bound
    [IsManifold I ∞ M]
    {G : ArticleRegularGraphEnd F} (A : ArticleSmoothPunctureData G)
    (z : ℂ) (hz : z ∈ A.puncture.target) :
    frameRadius A.D (A.puncture.symm z) ≤
      ‖z‖⁻¹ + 2 * valueConstant A.D * ‖z‖ := by
  rw [frameRadius_eq_norm, ← baseComplex.norm_map,
    A.inverse_normal_form z hz]
  calc
    ‖z⁻¹ + remainder A.e z‖ ≤ ‖z⁻¹‖ + ‖remainder A.e z‖ :=
      norm_add_le _ _
    _ ≤ ‖z‖⁻¹ + 2 * valueConstant A.D * ‖z‖ := by
      rw [norm_inv]
      linarith [A.inverse_remainder_bound z hz]

/-- The global finite regular-end cover proves the compact truncation for the
smooth puncture charts constructed from the article's local hypotheses. -/
theorem isCompact_articleSmoothPuncture_truncatedCore
    {J : Type*} [Fintype J]
    [IsManifold I ∞ M]
    (G : J → ArticleRegularGraphEnd F)
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (hproper : IsProperMap F.toFun)
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (A l).D.endSet = Set.univ) :
    IsCompact (truncatedCore (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹ / 2)) := by
  apply isCompact_halfRadius_truncatedCore_of_regularEndCover
    (fun l ↦ (A l).D) (fun l ↦ (A l).puncture) hproper hK hcover
  · intro l
    have hderiv : (1 : ℝ) ≤ derivativeRadius (A l).D := by
      unfold derivativeRadius
      exact le_trans (le_max_right (2 * (A l).D.R) 1) (le_max_left _ _)
    have hvalue : (0 : ℝ) ≤ valueConstant (A l).D :=
      valueConstant_nonneg (A l).D
    unfold targetRadius
    linarith
  · exact fun l ↦ (A l).puncture_target
  · exact fun l ↦ (A l).puncture_tail
  · intro l z hz
    exact articleSmoothPuncture_frameRadius_bound (A l) z hz

/-- Assemble the full standing end geometry from the global regular-end
cover.  Compactness of the truncation and of the exact-complement core are
conclusions.  The remaining disjointness and boundary-avoidance inputs state
the literal global decomposition of the finitely many ends. -/
def standingEndGeometry_of_articleRegularEndCover
    {J : Type*} [Fintype J]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [IsManifold I ∞ M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (G : J → ArticleRegularGraphEnd F)
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (hproper : IsProperMap F.toFun)
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ l, (A l).D.endSet = Set.univ)
    (hdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (A l).D.endSet (A k).D.endSet)
    (hboundary : ∀ l,
      Disjoint ((𝓡∂ 2).boundary M) (A l).D.endSet) :
    StandingEndGeometry (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹) := by
  let p : J → OpenPartialHomeomorph M ℂ := fun l ↦ (A l).puncture
  let rho : J → ℝ := fun l ↦ (targetRadius (A l).D)⁻¹ / 2
  have htruncated : IsCompact (truncatedCore p rho) := by
    exact isCompact_articleSmoothPuncture_truncatedCore G A hproper hK hcover
  have hcore : IsCompact (punctureCore p) :=
    isCompact_punctureCore_of_isCompact_truncatedCore p rho htruncated
  have hpdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (p l).source (p k).source := by
    intro l k hlk
    exact (hdisjoint hlk).mono
      (A l).puncture_source_subset_end (A k).puncture_source_subset_end
  have hpboundary : (𝓡∂ 2).boundary M ⊆ punctureCore p := by
    intro q hq
    simp only [punctureCore, Set.mem_compl_iff, Set.mem_iUnion]
    rintro ⟨l, hql⟩
    exact Set.disjoint_left.1 (hboundary l) hq
      ((A l).puncture_source_subset_end hql)
  exact standingEndGeometry_of_articleSmoothPunctures G A hpdisjoint
    (punctureCore p) hcore hpboundary (punctureCore_compl p) htruncated

end SteklovLean.RegularEndFinitePunctureCompactness

section AxiomCheck

open SteklovLean.RegularEndFinitePunctureCompactness

/-- info: 'SteklovLean.RegularEndFinitePunctureCompactness.isCompact_halfRadius_truncatedCore_of_regularEndCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_halfRadius_truncatedCore_of_regularEndCover

/-- info: 'SteklovLean.RegularEndFinitePunctureCompactness.isCompact_articleSmoothPuncture_truncatedCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_articleSmoothPuncture_truncatedCore

/-- info: 'SteklovLean.RegularEndFinitePunctureCompactness.standingEndGeometry_of_articleRegularEndCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms standingEndGeometry_of_articleRegularEndCover

end AxiomCheck
