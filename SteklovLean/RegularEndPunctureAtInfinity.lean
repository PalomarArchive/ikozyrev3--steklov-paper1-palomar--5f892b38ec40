module

public import SteklovLean.IntrinsicRegularEndDefinition
public import SteklovLean.RegularEndClosedTail
public import SteklovLean.ExteriorPunctureChart
public import SteklovLean.FinitePunctureHausdorff
public import SteklovLean.FinitePunctureStandingGeometry
public import SteklovLean.RegularEndSmoothConformalEnd

@[expose] public section

/-!
# The pole coordinate of a regular graph end lies at infinity

The reciprocal normal form of the puncture coordinate implies the local
separation condition needed by the finite-puncture compactification.  The
proof uses the already established fact that every sufficiently deep closed
radial tail is closed in the original surface.
-/

noncomputable section

open Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndPunctureAtInfinity

open ImmersionCoordinates
open ExteriorPunctureChart
open FinitePunctureHausdorff
open FinitePunctureStandingGeometry
open IntrinsicRegularEndDefinition
open RegularEndClosedTail
open RegularEndCompactCore
open RegularEndArticleCarrier
open RegularEndConformalEmbedding RegularEndConjugateAsymptotics
open RegularEndSmoothConformalEnd
open PuncturedInverseRemainder

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- A reciprocal puncture coordinate with a linearly bounded inverse
remainder cannot approach zero near any finite point of the original
surface.  This is the one-end `PunctureLiesAtInfinity` condition used by the
intrinsic regular-end definition. -/
theorem punctureLiesAtInfinity_of_inverse_remainder
    (D : ExteriorRegularGraphEnd F)
    (p : OpenPartialHomeomorph M ℂ) (R C : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C)
    (htarget : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < R})
    (hsource : p.source ⊆ D.endSet)
    (remainder : ℂ → ℂ)
    (hreading : ∀ z ∈ p.target,
      baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder z)
    (hremainder : ∀ z ∈ p.target, ‖remainder z‖ ≤ C * ‖z‖) :
    PunctureLiesAtInfinity p R := by
  intro q
  let S : ℝ := max (D.R + 1) (max 2 (frameRadius D q + 1))
  have hDS : D.R < S := by
    dsimp only [S]
    linarith [le_max_left (D.R + 1) (max 2 (frameRadius D q + 1))]
  have h1S : 1 < S := by
    dsimp only [S]
    linarith [le_trans (le_max_left 2 (frameRadius D q + 1))
      (le_max_right (D.R + 1) (max 2 (frameRadius D q + 1)))]
  have hqS : frameRadius D q < S := by
    dsimp only [S]
    linarith [le_trans (le_max_right 2 (frameRadius D q + 1))
      (le_max_right (D.R + 1) (max 2 (frameRadius D q + 1)))]
  let A : ℝ := S + C + 1
  have hA : 0 < A := by dsimp only [A]; linarith
  have htwoA : 1 < 2 * A := by dsimp only [A]; linarith
  let δ : ℝ := min (R / 2) ((2 * A)⁻¹)
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (div_pos hR two_pos) (inv_pos.mpr (mul_pos two_pos hA))
  have hδR : δ < R :=
    (min_le_left (R / 2) ((2 * A)⁻¹)).trans_lt (half_lt_self hR)
  refine ⟨δ, hδ, hδR, (closedTail D S)ᶜ,
    (isClosed_closedTail D hDS h1S).isOpen_compl, ?_, ?_⟩
  · intro hqTail
    exact (not_lt_of_ge hqTail.2) hqS
  · intro q' hq'Open hq'Source
    apply le_of_not_gt
    intro hsmall
    let z : ℂ := p q'
    have hzTarget : z ∈ p.target := p.map_source hq'Source
    have hz0 : z ≠ 0 := by
      rw [htarget] at hzTarget
      exact hzTarget.1
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzsmallA : ‖z‖ < (2 * A)⁻¹ := by
      exact hsmall.trans_le (min_le_right (R / 2) ((2 * A)⁻¹))
    have hzinv : 2 * A < ‖z‖⁻¹ :=
      (lt_inv_comm₀ (mul_pos two_pos hA) hzpos).mpr hzsmallA
    have hzltone : ‖z‖ < 1 :=
      hzsmallA.trans ((inv_lt_one₀ (mul_pos two_pos hA)).mpr htwoA)
    have hremC : ‖remainder z‖ ≤ C := by
      calc
        ‖remainder z‖ ≤ C * ‖z‖ := hremainder z hzTarget
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hzltone.le hC
        _ = C := mul_one C
    have hnormLower : S ≤ ‖z⁻¹ + remainder z‖ := by
      have htriangle : ‖z⁻¹‖ ≤ ‖z⁻¹ + remainder z‖ + ‖remainder z‖ := by
        calc
          ‖z⁻¹‖ = ‖(z⁻¹ + remainder z) - remainder z‖ := by ring_nf
          _ ≤ ‖z⁻¹ + remainder z‖ + ‖remainder z‖ := norm_sub_le _ _
      rw [norm_inv] at htriangle
      dsimp only [A] at hzinv
      linarith
    have hq'Tail : q' ∈ closedTail D S := by
      refine ⟨hsource hq'Source, ?_⟩
      rw [frameRadius_eq_norm]
      rw [← baseComplex.norm_map]
      rw [← show p.symm z = q' by exact p.left_inv hq'Source]
      rw [hreading z hzTarget]
      exact hnormLower
    exact hq'Open hq'Tail

omit [T2Space M] in
/-- Pointwise one-end separation certificates assemble directly into the
finite-family condition used by the puncture filling. -/
theorem puncturesLieAtInfinity_of_family
    {J : Type*} (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (h : ∀ l, PunctureLiesAtInfinity (p l) (R l)) :
    PuncturesLieAtInfinity p R := by
  intro q l
  exact h l q

/-- The smooth puncture chart constructed from an article regular graph end
has its missing centre at infinity.  No extra proper-chart assumption is
needed: the inverse normal form stored by the construction supplies the
quantitative separation. -/
theorem articleSmoothPuncture_liesAtInfinity
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [IsManifold I ∞ M]
    {G : ArticleRegularGraphEnd F} (A : ArticleSmoothPunctureData G) :
    PunctureLiesAtInfinity A.puncture (targetRadius A.D)⁻¹ := by
  have hT : 0 < targetRadius A.D := by
    have hderiv : (1 : ℝ) ≤ derivativeRadius A.D := by
      unfold derivativeRadius
      exact le_trans (le_max_right (2 * A.D.R) 1) (le_max_left _ _)
    have hvalue : (0 : ℝ) ≤ valueConstant A.D := valueConstant_nonneg A.D
    unfold targetRadius
    linarith
  exact punctureLiesAtInfinity_of_inverse_remainder
    A.D A.puncture (targetRadius A.D)⁻¹ (2 * valueConstant A.D)
    (inv_pos.mpr hT) (mul_nonneg (by norm_num) (valueConstant_nonneg A.D))
    A.puncture_target A.puncture_source_subset_end (remainder A.e)
    A.inverse_normal_form A.inverse_remainder_bound

/-- A finite family of the smooth puncture charts constructed from article
regular graph ends satisfies the simultaneous separation condition required
by the compactification. -/
theorem finite_articleSmoothPunctures_lieAtInfinity
    {J : Type*}
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [IsManifold I ∞ M]
    (G : J → ArticleRegularGraphEnd F)
    (A : ∀ l, ArticleSmoothPunctureData (G l)) :
    PuncturesLieAtInfinity (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹) := by
  apply puncturesLieAtInfinity_of_family
  intro l
  exact articleSmoothPuncture_liesAtInfinity (A l)

/-- Assemble the article's standing finite-end geometry without separately
assuming that the punctures lie at infinity.  The reciprocal normal form of
each regular graph end proves that field. -/
def standingEndGeometry_of_inverse_remainders
    {J : Type*} [Fintype J]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (D : J → ExteriorRegularGraphEnd F)
    (p : J → OpenPartialHomeomorph M ℂ) (R C : J → ℝ)
    (hR : ∀ l, 0 < R l) (hC : ∀ l, 0 ≤ C l)
    (htarget : ∀ l, (p l).target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < R l})
    (hsource : ∀ l, (p l).source ⊆ (D l).endSet)
    (remainder : J → ℂ → ℂ)
    (hreading : ∀ l z, z ∈ (p l).target →
      baseComplex (frameBase (D l) ((p l).symm z)) =
        z⁻¹ + remainder l z)
    (hremainder : ∀ l z, z ∈ (p l).target →
      ‖remainder l z‖ ≤ C l * ‖z‖)
    (hdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (p l).source (p k).source)
    (core : Set M) (hcore : IsCompact core)
    (hboundary : (𝓡∂ 2).boundary M ⊆ core)
    (houtside : coreᶜ = ⋃ l, (p l).source)
    (htruncated : IsCompact
      (FinitePunctureCompactness.truncatedCore p (fun l ↦ R l / 2))) :
    StandingEndGeometry p R := by
  refine StandingEndGeometry.ofArticleHypotheses p R hR ?_ hdisjoint
    core hcore hboundary houtside htruncated ?_
  · intro l
    rw [htarget l]
    ext z
    simp only [mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff,
      mem_ofPred_eq]
    tauto
  · apply puncturesLieAtInfinity_of_family p R
    intro l
    exact punctureLiesAtInfinity_of_inverse_remainder
      (D l) (p l) (R l) (C l) (hR l) (hC l) (htarget l)
      (hsource l) (remainder l) (hreading l) (hremainder l)

/-- The smooth end data produced from the article automatically supply the
radius, target-disk and infinity fields of `StandingEndGeometry`.  Thus the
only remaining global inputs are the literal disjoint end decomposition and
the compact-core statements. -/
def standingEndGeometry_of_articleSmoothPunctures
    {J : Type*} [Fintype J]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [IsManifold I ∞ M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (G : J → ArticleRegularGraphEnd F)
    (A : ∀ l, ArticleSmoothPunctureData (G l))
    (hdisjoint : ∀ {l k : J}, l ≠ k →
      Disjoint (A l).puncture.source (A k).puncture.source)
    (core : Set M) (hcore : IsCompact core)
    (hboundary : (𝓡∂ 2).boundary M ⊆ core)
    (houtside : coreᶜ = ⋃ l, (A l).puncture.source)
    (htruncated : IsCompact (FinitePunctureCompactness.truncatedCore
      (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹ / 2))) :
    StandingEndGeometry (fun l ↦ (A l).puncture)
      (fun l ↦ (targetRadius (A l).D)⁻¹) := by
  have hR : ∀ l, 0 < (targetRadius (A l).D)⁻¹ := by
    intro l
    apply inv_pos.mpr
    have hderiv : (1 : ℝ) ≤ derivativeRadius (A l).D := by
      unfold derivativeRadius
      exact le_trans (le_max_right (2 * (A l).D.R) 1) (le_max_left _ _)
    have hvalue : (0 : ℝ) ≤ valueConstant (A l).D :=
      valueConstant_nonneg (A l).D
    unfold targetRadius
    linarith
  refine StandingEndGeometry.ofArticleHypotheses
    (fun l ↦ (A l).puncture) (fun l ↦ (targetRadius (A l).D)⁻¹)
    hR ?_ hdisjoint core hcore hboundary houtside htruncated ?_
  · intro l
    rw [(A l).puncture_target]
    ext z
    simp only [mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff,
      mem_ofPred_eq]
    tauto
  · exact finite_articleSmoothPunctures_lieAtInfinity G A

end SteklovLean.RegularEndPunctureAtInfinity

section AxiomCheck

/-- info: 'SteklovLean.RegularEndPunctureAtInfinity.punctureLiesAtInfinity_of_inverse_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPunctureAtInfinity.punctureLiesAtInfinity_of_inverse_remainder

/-- info: 'SteklovLean.RegularEndPunctureAtInfinity.puncturesLieAtInfinity_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPunctureAtInfinity.puncturesLieAtInfinity_of_family

/-- info: 'SteklovLean.RegularEndPunctureAtInfinity.articleSmoothPuncture_liesAtInfinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPunctureAtInfinity.articleSmoothPuncture_liesAtInfinity

/-- info: 'SteklovLean.RegularEndPunctureAtInfinity.finite_articleSmoothPunctures_lieAtInfinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPunctureAtInfinity.finite_articleSmoothPunctures_lieAtInfinity

/-- info: 'SteklovLean.RegularEndPunctureAtInfinity.standingEndGeometry_of_inverse_remainders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPunctureAtInfinity.standingEndGeometry_of_inverse_remainders

/-- info: 'SteklovLean.RegularEndPunctureAtInfinity.standingEndGeometry_of_articleSmoothPunctures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPunctureAtInfinity.standingEndGeometry_of_articleSmoothPunctures

end AxiomCheck
