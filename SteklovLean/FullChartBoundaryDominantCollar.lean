module

public import SteklovLean.FullChartBoundaryLocalizationSystem
public import SteklovLean.HalfSpaceTangentialGreenMultiplier
public import SteklovLean.HalfSpaceEnergyLift

@[expose] public section

/-!
# Quantitative coordinate collars for dominant boundary weights

The finite physical partition has a dominant weight at every boundary
point.  Its genuine line reading therefore stays uniformly positive on an
open interval, and the normal-constant lift produces a positive-thickness
half-plane collar on which multiplication of a complete second-order jet
can be inverted quantitatively.
-/

noncomputable section

open Manifold Set Function MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartBoundaryDominantCollar

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryLocalizationSystem
open FullChartBoundaryTransition FullChartBoundaryParameter HalfSpaceW22Extension
open HalfSpaceW22SeamClosure HalfSpaceTangentialGreenMultiplier
open HalfSpaceGreenMultiplier
open GenuineWeakW22
open AffineHaarWeakTransport
open ImmersionCoordinates
open FullChartAffineWeakJet
open HalfSpaceEnergyLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The open line neighborhood where a fixed partition weight retains at
least half of the universal dominant lower bound. -/
def dominantLineNeighborhood (i : Fin r) : Set ℝ :=
  {t | (r : ℝ)⁻¹ / 2 < weight e C P Q i t}

/-- The normal-constant positive-thickness collar in the centered coordinate
half-plane. -/
def dominantHalfCollar (i : Fin r) : Set CoordinatePlane :=
  upperHalfPlane ∩
    {x | (r : ℝ)⁻¹ / 2 < tangentialLift (weight e C P Q i) x}

/-- Read a physical point in the same centered coordinate plane used by the
localized Green jet. -/
def centeredPhysicalReading (i : Fin r) (p : M) : CoordinatePlane :=
  affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    (extChartAt I (C.centres (P i).chartIndex) p)

/-- The physical chart-region part whose centered coordinate reading lies in
the genuine dominant half-collar. -/
def physicalDominantCollar (i : Fin r) : Set M :=
  (P i).region ∩ (centeredPhysicalReading e C P i) ⁻¹'
    dominantHalfCollar e C P Q i

theorem centeredPhysicalReading_tangential (i : Fin r) (p : M) :
    centeredPhysicalReading e C P i p 1 =
      boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p := by
  simp [centeredPhysicalReading, boundaryCoordinate, affine_apply, sub_eq_add_neg]

theorem isOpen_dominantLineNeighborhood (i : Fin r) :
    IsOpen (dominantLineNeighborhood e C P Q i) :=
  isOpen_lt continuous_const (smooth_weight e C P Q i).continuous

theorem measurableSet_dominantHalfCollar (i : Fin r) :
    MeasurableSet (dominantHalfCollar e C P Q i) := by
  apply measurableSet_upperHalfPlane.inter
  exact (isOpen_lt continuous_const
    (tangentialLift_contDiff (smooth_weight e C P Q i)).continuous).measurableSet

/-- A physical point in the `i`-th dominant boundary piece maps into the
corresponding open line neighborhood. -/
theorem boundaryCoordinate_mem_dominantLineNeighborhood (i : Fin r) {p : M}
    (hp : p ∈ Q.dominantSet i) :
    boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p ∈
      dominantLineNeighborhood e C P Q i := by
  have hr : r ≠ 0 := by
    intro hr
    subst r
    exact Fin.elim0 i
  have hinv : 0 < (r : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))
  have hs : p ∈ (chartAt (EuclideanHalfSpace 2)
      (C.centres (P i).chartIndex)).source := by
    simpa only [extChartAt_source] using
      (P i).core_subset_source ((Q.dominantSet_subset_core i) hp)
  have hread := physical_reading_weight e C P Q i hp.1
  rw [indicator_of_mem hs, comp_apply] at hread
  change (r : ℝ)⁻¹ / 2 < weight e C P Q i
    (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p)
  rw [hread]
  exact (half_lt_self hinv).trans_le hp.2

/-- The centered boundary reading of every dominant physical point belongs
to the corresponding two-dimensional half-collar. -/
theorem boundaryPoint_mem_dominantHalfCollar (i : Fin r) {p : M}
    (hp : p ∈ Q.dominantSet i) :
    boundaryPoint (boundaryCoordinate e (P i).modelPoint
      (C.centres (P i).chartIndex) p) ∈ dominantHalfCollar e C P Q i := by
  refine ⟨?_, ?_⟩
  · simp [upperHalfPlane, boundaryPoint]
  · change (r : ℝ)⁻¹ / 2 < tangentialLift (weight e C P Q i)
      (boundaryPoint (boundaryCoordinate e (P i).modelPoint
        (C.centres (P i).chartIndex) p))
    rw [tangentialLift_boundary]
    exact boundaryCoordinate_mem_dominantLineNeighborhood e C P Q i hp

/-- At a valid physical boundary point, the centered full-chart reading is
literally the standard boundary point with the genuine line parameter. -/
theorem centeredPhysicalReading_eq_boundaryPoint (i : Fin r) {p : M}
    (hs : p ∈ (chartAt (EuclideanHalfSpace 2)
      (C.centres (P i).chartIndex)).source)
    (hp : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    centeredPhysicalReading e C P i p =
      boundaryPoint (boundaryCoordinate e (P i).modelPoint
        (C.centres (P i).chartIndex) p) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  have hline := linePoint_tangential_coordinate e (P i).modelPoint
    (extChartAt I (C.centres (P i).chartIndex) p)
    (P i).modelPoint_mem_frontier
    (coordinates_mem_model_boundary e (C.centres (P i).chartIndex) hs hp)
  have heq : linePoint e (P i).modelPoint
      (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p) =
      extChartAt I (C.centres (P i).chartIndex) p := by
    simpa only [boundaryCoordinate] using hline
  change T (extChartAt I (C.centres (P i).chartIndex) p) = _
  rw [← heq, linePoint_eq_inverse_affine, Homeomorph.apply_symm_apply]

/-- The physical dominant collars cover their assigned compact boundary
pieces before any compact shrinking is performed. -/
theorem dominantSet_subset_physicalDominantCollar (i : Fin r) :
    Q.dominantSet i ⊆ physicalDominantCollar e C P Q i := by
  intro p hp
  have hr := Q.dominantSet_subset_region i hp
  refine ⟨hr, ?_⟩
  have hs : p ∈ (chartAt (EuclideanHalfSpace 2)
      (C.centres (P i).chartIndex)).source := by
    simpa only [extChartAt_source] using
      (P i).core_subset_source ((P i).region_subset_core hr)
  change centeredPhysicalReading e C P i p ∈ dominantHalfCollar e C P Q i
  rw [centeredPhysicalReading_eq_boundaryPoint e C P i hs hp.1]
  exact boundaryPoint_mem_dominantHalfCollar e C P Q i hp

/-- The physical dominant collar is an honest open subset of the manifold. -/
theorem isOpen_physicalDominantCollar (i : Fin r) :
    IsOpen (physicalDominantCollar e C P Q i) := by
  let S : Set ℝ := Ioi ((r : ℝ)⁻¹ / 2)
  let w : M → ℝ := fun p ↦ weight e C P Q i
    (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p)
  have hsource : (P i).region ⊆
      (extChartAt I (C.centres (P i).chartIndex)).source :=
    (P i).region_subset_core.trans (P i).core_subset_source
  have hcoord : ContinuousOn
      (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) (P i).region := by
    unfold boundaryCoordinate
    exact (((continuous_apply 1).comp (coordinateFrame e).continuous).comp_continuousOn
      ((continuousOn_extChartAt (C.centres (P i).chartIndex)).mono hsource)).sub
        continuousOn_const
  have hw : ContinuousOn w (P i).region :=
    (smooth_weight e C P Q i).continuous.comp_continuousOn hcoord
  have heq : physicalDominantCollar e C P Q i =
      (P i).region ∩ w ⁻¹' S := by
    ext p
    constructor
    · rintro ⟨hp, hupper, hpos⟩
      refine ⟨hp, ?_⟩
      change (r : ℝ)⁻¹ / 2 < weight e C P Q i
        (centeredPhysicalReading e C P i p 1) at hpos
      rw [centeredPhysicalReading_tangential e C P i p] at hpos
      exact hpos
    · rintro ⟨hp, hpos⟩
      refine ⟨hp, ?_, ?_⟩
      · apply center_mem_upper e (P i).modelPoint (P i).modelPoint_mem_frontier
        exact extChartAt_target_subset_range _
          ((extChartAt I (C.centres (P i).chartIndex)).map_source (hsource hp))
      · change (r : ℝ)⁻¹ / 2 < weight e C P Q i
          (centeredPhysicalReading e C P i p 1)
        rw [centeredPhysicalReading_tangential e C P i p]
        exact hpos
  rw [heq]
  exact hw.isOpen_inter_preimage (P i).open_region isOpen_Ioi

/-- Every compact dominant boundary piece has a compact physical
positive-thickness neighborhood whose closure remains inside the same
physical dominant collar. -/
theorem exists_compact_physicalDominantCollar
    [FiniteDimensional ℝ E] [T2Space M]
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (i : Fin r) :
    ∃ D : Set M, IsCompact D ∧ Q.dominantSet i ⊆ D ∧
      D ⊆ physicalDominantCollar e C P Q i := by
  letI : LocallyCompactSpace (EuclideanHalfSpace 2) :=
    ((𝓡∂ 2).transContinuousLinearEquiv e).locallyCompactSpace
  letI : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  have hK := Q.compact_dominantSet hboundary i
  have hU := isOpen_physicalDominantCollar e C P Q i
  have hKU := dominantSet_subset_physicalDominantCollar e C P Q i
  obtain ⟨V, hVo, hKV, hcl⟩ := hK.exists_isOpen_closure_subset
    (hU.mem_nhdsSet.mpr hKU)
  have hclcore : closure V ⊆ (P i).core :=
    hcl.trans (fun _ hp ↦ (P i).region_subset_core hp.1)
  exact ⟨closure V, (P i).compact_core.of_isClosed_subset isClosed_closure hclcore,
    hKV.trans subset_closure, hcl⟩

/-- The collar construction retains the open neighborhood whose compact
closure is used in the boundary estimate.  Keeping both sets is what later
allows a compact core to be split into a boundary part and a remainder in
the manifold interior. -/
theorem exists_open_compact_physicalDominantCollar
    [FiniteDimensional ℝ E] [T2Space M]
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (i : Fin r) :
    ∃ V D : Set M, IsOpen V ∧ Q.dominantSet i ⊆ V ∧ closure V = D ∧
      IsCompact D ∧ D ⊆ physicalDominantCollar e C P Q i := by
  letI : LocallyCompactSpace (EuclideanHalfSpace 2) :=
    ((𝓡∂ 2).transContinuousLinearEquiv e).locallyCompactSpace
  letI : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  have hK := Q.compact_dominantSet hboundary i
  have hU := isOpen_physicalDominantCollar e C P Q i
  have hKU := dominantSet_subset_physicalDominantCollar e C P Q i
  obtain ⟨V, hVo, hKV, hcl⟩ := hK.exists_isOpen_closure_subset
    (hU.mem_nhdsSet.mpr hKU)
  have hclcore : closure V ⊆ (P i).core :=
    hcl.trans (fun _ hp ↦ (P i).region_subset_core hp.1)
  refine ⟨V, closure V, hVo, hKV, rfl,
    (P i).compact_core.of_isClosed_subset isClosed_closure hclcore, hcl⟩

/-- The compact physical dominant collars can be chosen simultaneously and
form a finite cover of the entire physical boundary. -/
theorem exists_finite_compact_physicalDominantCover
    [FiniteDimensional ℝ E] [T2Space M]
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    ∃ D : Fin r → Set M,
      (∀ i, IsCompact (D i)) ∧
      ((((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) ⊆ ⋃ i, D i) ∧
      (∀ i, D i ⊆ physicalDominantCollar e C P Q i) := by
  choose D hDc hKD hDU using fun i ↦
    exists_compact_physicalDominantCollar e C P Q hboundary i
  refine ⟨D, hDc, ?_, hDU⟩
  intro p hp
  obtain ⟨i, hi⟩ := Q.exists_weight_ge_inv_card hp
  exact mem_iUnion.mpr ⟨i, hKD i ⟨hp, hi⟩⟩

/-- A finite boundary cover by open sets together with compact closures
which remain in the corresponding physical dominant collars. -/
theorem exists_finite_open_compact_physicalDominantCover
    [FiniteDimensional ℝ E] [T2Space M]
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    ∃ V D : Fin r → Set M,
      (∀ i, IsOpen (V i)) ∧
      ((((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) ⊆ ⋃ i, V i) ∧
      (∀ i, closure (V i) = D i) ∧
      (∀ i, IsCompact (D i)) ∧
      (∀ i, D i ⊆ physicalDominantCollar e C P Q i) := by
  choose V D hVo hKV hVD hDc hDU using fun i ↦
    exists_open_compact_physicalDominantCollar e C P Q hboundary i
  refine ⟨V, D, hVo, ?_, hVD, hDc, hDU⟩
  intro p hp
  obtain ⟨i, hi⟩ := Q.exists_weight_ge_inv_card hp
  exact mem_iUnion.mpr ⟨i, hKV i ⟨hp, hi⟩⟩

/-- On a dominant half-collar the lifted multiplier is strictly positive. -/
theorem tangentialLift_pos_on_dominantHalfCollar (i : Fin r) {x : CoordinatePlane}
    (hx : x ∈ dominantHalfCollar e C P Q i) :
    0 < tangentialLift (weight e C P Q i) x := by
  have hr : r ≠ 0 := by
    intro hr
    subst r
    exact Fin.elim0 i
  have hc : 0 < (r : ℝ)⁻¹ / 2 :=
    div_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))) (by norm_num)
  exact hc.trans hx.2

/-- The reciprocal multiplier has one uniform pointwise bound on the whole
dominant half-collar. -/
theorem abs_inv_tangentialLift_le (i : Fin r) {x : CoordinatePlane}
    (hx : x ∈ dominantHalfCollar e C P Q i) :
    |(tangentialLift (weight e C P Q i) x)⁻¹| ≤ ((r : ℝ)⁻¹ / 2)⁻¹ := by
  have ha := tangentialLift_pos_on_dominantHalfCollar e C P Q i hx
  have hc : 0 < (r : ℝ)⁻¹ / 2 := by
    have hr : r ≠ 0 := by
      intro hr
      subst r
      exact Fin.elim0 i
    exact div_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))) (by norm_num)
  rw [abs_of_pos (inv_pos.mpr ha)]
  exact (inv_le_inv₀ ha hc).mpr (le_of_lt hx.2)

/-- The actual tangential lift has uniform first- and second-coordinate
derivative bounds, derived from the smooth compact physical partition. -/
theorem exists_tangential_deriv_bounds (i : Fin r) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
      (∀ x k,
        |fderiv ℝ (tangentialLift (weight e C P Q i)) x (coordinateAxis k)| ≤ D₁) ∧
      (∀ x k l,
        |fderiv ℝ (fun y ↦ fderiv ℝ (tangentialLift (weight e C P Q i)) y
          (coordinateAxis k)) x (coordinateAxis l)| ≤ D₂) := by
  obtain ⟨D₁, D₂, hD₁, hD₂, hd₁, hd₂⟩ := exists_deriv_bounds_weight e C P Q i
  refine ⟨D₁, D₂, hD₁, hD₂, ?_, ?_⟩
  · intro x k
    rw [fderiv_tangentialLift (smooth_weight e C P Q i)]
    by_cases hk : k = 1
    · rw [if_pos hk]
      exact hd₁ (x 1)
    · rw [if_neg hk, abs_zero]
      exact hD₁
  · intro x k l
    rw [second_fderiv_tangentialLift (smooth_weight e C P Q i)]
    by_cases hk : k = 1
    · rw [if_pos hk]
      by_cases hl : l = 1
      · rw [if_pos hl]
        exact hd₂ (x 1)
      · rw [if_neg hl, abs_zero]
        exact hD₂
    · rw [if_neg hk, abs_zero]
      exact hD₂

/-- The unlocalized value is pointwise controlled by the localized value on
the dominant half-collar. -/
theorem abs_value_le_on_dominantHalfCollar (i : Fin r)
    (f : CoordinatePlane → ℝ) {x : CoordinatePlane}
    (hx : x ∈ dominantHalfCollar e C P Q i) :
    |f x| ≤ ((r : ℝ)⁻¹ / 2)⁻¹ *
      |mulValue (tangentialLift (weight e C P Q i)) f x| := by
  apply abs_value_le_mulValue
  · exact ne_of_gt (tangentialLift_pos_on_dominantHalfCollar e C P Q i hx)
  · exact abs_inv_tangentialLift_le e C P Q i hx

/-- Each unlocalized first slot is pointwise controlled by the localized
first slot and the lower triangular value term on the same collar. -/
theorem abs_first_le_on_dominantHalfCollar (i : Fin r)
    (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (k : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ dominantHalfCollar e C P Q i) :
    |g k x| ≤ ((r : ℝ)⁻¹ / 2)⁻¹ *
      (|mulFirst (tangentialLift (weight e C P Q i)) f g k x| +
        |fderiv ℝ (tangentialLift (weight e C P Q i)) x (coordinateAxis k)| * |f x|) := by
  apply abs_first_le_mulFirst
  · exact ne_of_gt (tangentialLift_pos_on_dominantHalfCollar e C P Q i hx)
  · exact abs_inv_tangentialLift_le e C P Q i hx

/-- Each unlocalized ordered Hessian slot is pointwise controlled by the
localized second slot and lower triangular value/first terms. -/
theorem abs_second_le_on_dominantHalfCollar (i : Fin r)
    (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (k l : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ dominantHalfCollar e C P Q i) :
    |h k l x| ≤ ((r : ℝ)⁻¹ / 2)⁻¹ *
      (|mulSecond (tangentialLift (weight e C P Q i)) f g h k l x| +
        |fderiv ℝ (tangentialLift (weight e C P Q i)) x (coordinateAxis l)| * |g k x| +
        |fderiv ℝ (tangentialLift (weight e C P Q i)) x (coordinateAxis k)| * |g l x| +
        |fderiv ℝ (fun y ↦ fderiv ℝ (tangentialLift (weight e C P Q i)) y
          (coordinateAxis k)) x (coordinateAxis l)| * |f x|) := by
  apply abs_second_le_mulSecond
  · exact ne_of_gt (tangentialLift_pos_on_dominantHalfCollar e C P Q i hx)
  · exact abs_inv_tangentialLift_le e C P Q i hx

/-- The zeroth-order inverse estimate already integrates on the genuine
dominant collar.  This is the first `L²` reconstruction component. -/
theorem weakLpTerm_value_le_on_dominantHalfCollar (i : Fin r)
    (f : CoordinatePlane → ℝ)
    (hfmeas : AEStronglyMeasurable f (volume.restrict (dominantHalfCollar e C P Q i)))
    (hm : MemLp (mulValue (tangentialLift (weight e C P Q i)) f) 2
      (volume.restrict (dominantHalfCollar e C P Q i))) :
    weakLpTerm f (volume.restrict (dominantHalfCollar e C P Q i)) ≤
      ((r : ℝ)⁻¹ / 2)⁻¹ *
        weakLpTerm (mulValue (tangentialLift (weight e C P Q i)) f)
          (volume.restrict (dominantHalfCollar e C P Q i)) := by
  let B := ((r : ℝ)⁻¹ / 2)⁻¹
  have hr : r ≠ 0 := by
    intro hr
    subst r
    exact Fin.elim0 i
  have hB : 0 < B := inv_pos.mpr
    (div_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))) (by norm_num))
  have hmB : MemLp
      (B • mulValue (tangentialLift (weight e C P Q i)) f) 2
      (volume.restrict (dominantHalfCollar e C P Q i)) := hm.const_smul B
  have hmono : eLpNorm f 2 (volume.restrict (dominantHalfCollar e C P Q i)) ≤
      eLpNorm (B • mulValue (tangentialLift (weight e C P Q i)) f) 2
        (volume.restrict (dominantHalfCollar e C P Q i)) := by
    apply eLpNorm_mono_ae hfmeas
    filter_upwards [ae_restrict_mem (measurableSet_dominantHalfCollar e C P Q i)] with x hx
    change ‖f x‖ ≤ ‖B * mulValue (tangentialLift (weight e C P Q i)) f x‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hB]
    exact abs_value_le_on_dominantHalfCollar e C P Q i f hx
  have hreal := ENNReal.toReal_mono hmB.eLpNorm_ne_top hmono
  change weakLpTerm f _ ≤ weakLpTerm
    (B • mulValue (tangentialLift (weight e C P Q i)) f) _ at hreal
  rw [weakLpTerm_smul, abs_of_pos hB] at hreal
  exact hreal

/-- A supplied uniform first-derivative bound integrates the triangular
first-slot recovery formula on the genuine dominant collar. -/
theorem weakLpTerm_first_le_on_dominantHalfCollar (i : Fin r)
    (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ) (k : Fin 2)
    {D₁ : ℝ} (hD₁ : 0 ≤ D₁)
    (hderiv : ∀ x ∈ dominantHalfCollar e C P Q i,
      |fderiv ℝ (tangentialLift (weight e C P Q i)) x (coordinateAxis k)| ≤ D₁)
    (hf : MemLp f 2 (volume.restrict (dominantHalfCollar e C P Q i)))
    (hgmeas : AEStronglyMeasurable (g k) (volume.restrict (dominantHalfCollar e C P Q i)))
    (hm : MemLp (mulFirst (tangentialLift (weight e C P Q i)) f g k) 2
      (volume.restrict (dominantHalfCollar e C P Q i))) :
    weakLpTerm (g k) (volume.restrict (dominantHalfCollar e C P Q i)) ≤
      ((r : ℝ)⁻¹ / 2)⁻¹ *
        (weakLpTerm (mulFirst (tangentialLift (weight e C P Q i)) f g k)
            (volume.restrict (dominantHalfCollar e C P Q i)) +
          D₁ * weakLpTerm f (volume.restrict (dominantHalfCollar e C P Q i))) := by
  let B := ((r : ℝ)⁻¹ / 2)⁻¹
  let m := mulFirst (tangentialLift (weight e C P Q i)) f g k
  let q : CoordinatePlane → ℝ := fun x ↦ ‖m x‖
  let v : CoordinatePlane → ℝ := fun x ↦ ‖f x‖
  let ν := volume.restrict (dominantHalfCollar e C P Q i)
  have hr : r ≠ 0 := by
    intro hr
    subst r
    exact Fin.elim0 i
  have hB : 0 < B := inv_pos.mpr
    (div_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))) (by norm_num))
  have hq : MemLp q 2 ν := hm.norm
  have hv : MemLp v 2 ν := hf.norm
  have htarget : MemLp (B • (q + D₁ • v)) 2 ν :=
    (hq.add (hv.const_smul D₁)).const_smul B
  have hmono : eLpNorm (g k) 2 ν ≤ eLpNorm (B • (q + D₁ • v)) 2 ν := by
    apply eLpNorm_mono_ae hgmeas
    filter_upwards [ae_restrict_mem (measurableSet_dominantHalfCollar e C P Q i)] with x hx
    have htri := abs_first_le_on_dominantHalfCollar e C P Q i f g k hx
    have hcoef := hderiv x hx
    change ‖g k x‖ ≤ ‖B * (q x + D₁ * v x)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hB.le (add_nonneg (norm_nonneg _) (mul_nonneg hD₁ (norm_nonneg _))))]
    change |g k x| ≤ B * (|m x| + D₁ * |f x|)
    apply htri.trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    dsimp only [m]
    exact add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
  have hreal := ENNReal.toReal_mono htarget.eLpNorm_ne_top hmono
  change weakLpTerm (g k) ν ≤ weakLpTerm (B • (q + D₁ • v)) ν at hreal
  rw [weakLpTerm_smul, abs_of_pos hB] at hreal
  apply hreal.trans
  apply mul_le_mul_of_nonneg_left _ hB.le
  have hadd := weakLpTerm_add_le hq (hv.const_smul D₁)
  rw [weakLpTerm_smul, abs_of_nonneg hD₁] at hadd
  simpa only [q, v, m, ν, weakLpTerm, eLpNorm_norm _ hm.aestronglyMeasurable,
    eLpNorm_norm _ hf.aestronglyMeasurable] using hadd

/-- Uniform first- and second-derivative bounds integrate the triangular
ordered Hessian recovery formula on the dominant collar. -/
theorem weakLpTerm_second_le_on_dominantHalfCollar (i : Fin r)
    (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (k l : Fin 2)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hdk : ∀ x ∈ dominantHalfCollar e C P Q i,
      |fderiv ℝ (tangentialLift (weight e C P Q i)) x (coordinateAxis k)| ≤ D₁)
    (hdl : ∀ x ∈ dominantHalfCollar e C P Q i,
      |fderiv ℝ (tangentialLift (weight e C P Q i)) x (coordinateAxis l)| ≤ D₁)
    (hd₂ : ∀ x ∈ dominantHalfCollar e C P Q i,
      |fderiv ℝ (fun y ↦ fderiv ℝ (tangentialLift (weight e C P Q i)) y
        (coordinateAxis k)) x (coordinateAxis l)| ≤ D₂)
    (hf : MemLp f 2 (volume.restrict (dominantHalfCollar e C P Q i)))
    (hgk : MemLp (g k) 2 (volume.restrict (dominantHalfCollar e C P Q i)))
    (hgl : MemLp (g l) 2 (volume.restrict (dominantHalfCollar e C P Q i)))
    (hhmeas : AEStronglyMeasurable (h k l) (volume.restrict (dominantHalfCollar e C P Q i)))
    (hm : MemLp (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) 2
      (volume.restrict (dominantHalfCollar e C P Q i))) :
    weakLpTerm (h k l) (volume.restrict (dominantHalfCollar e C P Q i)) ≤
      ((r : ℝ)⁻¹ / 2)⁻¹ *
        (weakLpTerm (mulSecond (tangentialLift (weight e C P Q i)) f g h k l)
            (volume.restrict (dominantHalfCollar e C P Q i)) +
          D₁ * weakLpTerm (g k) (volume.restrict (dominantHalfCollar e C P Q i)) +
          D₁ * weakLpTerm (g l) (volume.restrict (dominantHalfCollar e C P Q i)) +
          D₂ * weakLpTerm f (volume.restrict (dominantHalfCollar e C P Q i))) := by
  let B := ((r : ℝ)⁻¹ / 2)⁻¹
  let m := mulSecond (tangentialLift (weight e C P Q i)) f g h k l
  let q : CoordinatePlane → ℝ := fun x ↦ ‖m x‖
  let vk : CoordinatePlane → ℝ := fun x ↦ ‖g k x‖
  let vl : CoordinatePlane → ℝ := fun x ↦ ‖g l x‖
  let v : CoordinatePlane → ℝ := fun x ↦ ‖f x‖
  let ν := volume.restrict (dominantHalfCollar e C P Q i)
  have hr : r ≠ 0 := by
    intro hr
    subst r
    exact Fin.elim0 i
  have hB : 0 < B := inv_pos.mpr
    (div_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))) (by norm_num))
  have hq : MemLp q 2 ν := hm.norm
  have hvk : MemLp vk 2 ν := hgk.norm
  have hvl : MemLp vl 2 ν := hgl.norm
  have hv : MemLp v 2 ν := hf.norm
  have hs : MemLp (q + D₁ • vk + D₁ • vl + D₂ • v) 2 ν :=
    ((hq.add (hvk.const_smul D₁)).add (hvl.const_smul D₁)).add (hv.const_smul D₂)
  have htarget : MemLp (B • (q + D₁ • vk + D₁ • vl + D₂ • v)) 2 ν :=
    hs.const_smul B
  have hmono : eLpNorm (h k l) 2 ν ≤
      eLpNorm (B • (q + D₁ • vk + D₁ • vl + D₂ • v)) 2 ν := by
    apply eLpNorm_mono_ae hhmeas
    filter_upwards [ae_restrict_mem (measurableSet_dominantHalfCollar e C P Q i)] with x hx
    have htri := abs_second_le_on_dominantHalfCollar e C P Q i f g h k l hx
    have hck := hdk x hx
    have hcl := hdl x hx
    have hc₂ := hd₂ x hx
    change ‖h k l x‖ ≤ ‖B * (q x + D₁ * vk x + D₁ * vl x + D₂ * v x)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hB.le (by positivity))]
    change |h k l x| ≤ B * (|m x| + D₁ * |g k x| + D₁ * |g l x| + D₂ * |f x|)
    apply htri.trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    dsimp only [m]
    exact add_le_add
      (add_le_add
        (add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_right hcl (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right hck (abs_nonneg _)))
      (mul_le_mul_of_nonneg_right hc₂ (abs_nonneg _))
  have hreal := ENNReal.toReal_mono htarget.eLpNorm_ne_top hmono
  change weakLpTerm (h k l) ν ≤
    weakLpTerm (B • (q + D₁ • vk + D₁ • vl + D₂ • v)) ν at hreal
  rw [weakLpTerm_smul, abs_of_pos hB] at hreal
  apply hreal.trans
  apply mul_le_mul_of_nonneg_left _ hB.le
  have hsum₁ := weakLpTerm_add_le hq (hvk.const_smul D₁)
  have hsum₂ := weakLpTerm_add_le (hq.add (hvk.const_smul D₁)) (hvl.const_smul D₁)
  have hsum₃ := weakLpTerm_add_le
    ((hq.add (hvk.const_smul D₁)).add (hvl.const_smul D₁)) (hv.const_smul D₂)
  rw [weakLpTerm_smul, abs_of_nonneg hD₁] at hsum₁ hsum₂
  rw [weakLpTerm_smul, abs_of_nonneg hD₂] at hsum₃
  have hsum₂' := hsum₂.trans (add_le_add hsum₁ (le_refl _))
  have hsum₃' := hsum₃.trans (add_le_add hsum₂' (le_refl _))
  simpa only [q, vk, vl, v, m, ν, weakLpTerm, eLpNorm_norm _ hm.aestronglyMeasurable,
    eLpNorm_norm _ hgk.aestronglyMeasurable, eLpNorm_norm _ hgl.aestronglyMeasurable,
    eLpNorm_norm _ hf.aestronglyMeasurable] using hsum₃'

set_option maxHeartbeats 800000 in
/-- The complete-jet reconstruction constant depends only on the finite
partition geometry and the chosen collar, uniformly over every admissible
seven-slot jet. -/
theorem exists_uniform_completeJet_le_localized_on_dominantHalfCollar (i : Fin r) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
        (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ),
      MemLp f 2 (volume.restrict (dominantHalfCollar e C P Q i)) →
      (∀ k, MemLp (g k) 2
        (volume.restrict (dominantHalfCollar e C P Q i))) →
      (∀ k l, AEStronglyMeasurable (h k l)
        (volume.restrict (dominantHalfCollar e C P Q i))) →
      MemLp (mulValue (tangentialLift (weight e C P Q i)) f) 2
        (volume.restrict (dominantHalfCollar e C P Q i)) →
      (∀ k, MemLp (mulFirst (tangentialLift (weight e C P Q i)) f g k) 2
        (volume.restrict (dominantHalfCollar e C P Q i))) →
      (∀ k l, MemLp
        (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) 2
        (volume.restrict (dominantHalfCollar e C P Q i))) →
      weakLpTerm f (volume.restrict (dominantHalfCollar e C P Q i)) +
          (∑ k, weakLpTerm (g k) (volume.restrict (dominantHalfCollar e C P Q i))) +
          (∑ k, ∑ l, weakLpTerm (h k l)
            (volume.restrict (dominantHalfCollar e C P Q i))) ≤
        A *
          (weakLpTerm (mulValue (tangentialLift (weight e C P Q i)) f)
              (volume.restrict (dominantHalfCollar e C P Q i)) +
            (∑ k, weakLpTerm
              (mulFirst (tangentialLift (weight e C P Q i)) f g k)
              (volume.restrict (dominantHalfCollar e C P Q i))) +
            (∑ k, ∑ l, weakLpTerm
              (mulSecond (tangentialLift (weight e C P Q i)) f g h k l)
              (volume.restrict (dominantHalfCollar e C P Q i)))) := by
  obtain ⟨D₁, D₂, hD₁, hD₂, hd₁, hd₂⟩ :=
    exists_tangential_deriv_bounds e C P Q i
  let B := ((r : ℝ)⁻¹ / 2)⁻¹
  have hr : r ≠ 0 := by
    intro hr
    subst r
    exact Fin.elim0 i
  have hB : 0 < B := inv_pos.mpr
    (div_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))) (by norm_num))
  let cV := B + 2 * B ^ 2 * D₁ + 8 * B ^ 3 * D₁ ^ 2 + 4 * B ^ 2 * D₂
  let cG := B + 4 * B ^ 2 * D₁
  let cH := B
  let A := cV + cG + cH
  have hcV : 0 ≤ cV := by dsimp only [cV]; positivity
  have hcG : 0 ≤ cG := by dsimp only [cG]; positivity
  have hcH : 0 ≤ cH := hB.le
  refine ⟨A, add_nonneg (add_nonneg hcV hcG) hcH, ?_⟩
  intro f g h hf hgmem hhmeas hmv hmg hmh
  let ν := volume.restrict (dominantHalfCollar e C P Q i)
  let V := weakLpTerm f ν
  let MV := weakLpTerm (mulValue (tangentialLift (weight e C P Q i)) f) ν
  let G := ∑ k, weakLpTerm (g k) ν
  let MG := ∑ k, weakLpTerm
    (mulFirst (tangentialLift (weight e C P Q i)) f g k) ν
  let H := ∑ k, ∑ l, weakLpTerm (h k l) ν
  let MH := ∑ k, ∑ l, weakLpTerm
    (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) ν
  have hv : V ≤ B * MV := by
    simpa only [V, MV, B, ν] using
      weakLpTerm_value_le_on_dominantHalfCollar e C P Q i f hf.aestronglyMeasurable hmv
  have hgrec (k : Fin 2) : weakLpTerm (g k) ν ≤
      B * (weakLpTerm
          (mulFirst (tangentialLift (weight e C P Q i)) f g k) ν + D₁ * V) := by
    apply weakLpTerm_first_le_on_dominantHalfCollar e C P Q i f g k hD₁
      (fun x hx ↦ hd₁ x k) hf (hgmem k).aestronglyMeasurable (hmg k)
  have hgSum : G ≤ B * (MG + 2 * D₁ * V) := by
    have h0 := hgrec 0
    have h1 := hgrec 1
    simp only [G, MG, Fin.sum_univ_two]
    nlinarith
  have hh (k l : Fin 2) : weakLpTerm (h k l) ν ≤
      B * (weakLpTerm
          (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) ν +
        D₁ * weakLpTerm (g k) ν + D₁ * weakLpTerm (g l) ν + D₂ * V) := by
    apply weakLpTerm_second_le_on_dominantHalfCollar e C P Q i f g h k l hD₁ hD₂
      (fun x hx ↦ hd₁ x k) (fun x hx ↦ hd₁ x l)
      (fun x hx ↦ hd₂ x k l) hf (hgmem k) (hgmem l) (hhmeas k l) (hmh k l)
  have hhSum : H ≤ B * (MH + 4 * D₁ * G + 4 * D₂ * V) := by
    have h00 := hh 0 0
    have h01 := hh 0 1
    have h10 := hh 1 0
    have h11 := hh 1 1
    simp only [H, MH, G, Fin.sum_univ_two]
    nlinarith
  have hMV : 0 ≤ MV := weakLpTerm_nonneg _ _
  have hMG : 0 ≤ MG := by
    simp only [MG, Fin.sum_univ_two]
    exact add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _)
  have hMH : 0 ≤ MH := by
    simp only [MH, Fin.sum_univ_two]
    exact add_nonneg
      (add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _))
      (add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _))
  have hGclosed : G ≤ B * MG + 2 * B ^ 2 * D₁ * MV := by
    have hs : (2 * B * D₁) * V ≤ (2 * B * D₁) * (B * MV) :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg (by norm_num) hB.le) hD₁)
    nlinarith [hgSum]
  have hHclosed : H ≤ B * MH + 4 * B ^ 2 * D₁ * MG +
      (8 * B ^ 3 * D₁ ^ 2 + 4 * B ^ 2 * D₂) * MV := by
    have hsG : (4 * B * D₁) * G ≤
        (4 * B * D₁) * (B * MG + 2 * B ^ 2 * D₁ * MV) :=
      mul_le_mul_of_nonneg_left hGclosed
        (mul_nonneg (mul_nonneg (by norm_num) hB.le) hD₁)
    have hsV : (4 * B * D₂) * V ≤ (4 * B * D₂) * (B * MV) :=
      mul_le_mul_of_nonneg_left hv
        (mul_nonneg (mul_nonneg (by norm_num) hB.le) hD₂)
    nlinarith [hhSum]
  change V + G + H ≤ A * (MV + MG + MH)
  nlinarith [hv, hGclosed, hHclosed,
    mul_nonneg hcV hMV, mul_nonneg hcG hMG, mul_nonneg hcH hMH,
    mul_nonneg (add_nonneg hcG hcH) hMV,
    mul_nonneg hcH hMG]

set_option maxHeartbeats 800000 in
/-- The seven triangular inverse estimates combine into one quantitative
reconstruction of the complete unlocalized jet from its genuinely
partition-localized jet on a dominant collar.  All constants, including
the first two multiplier-derivative bounds, are constructed internally. -/
theorem exists_completeJet_le_localized_on_dominantHalfCollar (i : Fin r)
    (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hf : MemLp f 2 (volume.restrict (dominantHalfCollar e C P Q i)))
    (hgmem : ∀ k, MemLp (g k) 2
      (volume.restrict (dominantHalfCollar e C P Q i)))
    (hhmeas : ∀ k l, AEStronglyMeasurable (h k l)
      (volume.restrict (dominantHalfCollar e C P Q i)))
    (hmv : MemLp (mulValue (tangentialLift (weight e C P Q i)) f) 2
      (volume.restrict (dominantHalfCollar e C P Q i)))
    (hmg : ∀ k, MemLp (mulFirst (tangentialLift (weight e C P Q i)) f g k) 2
      (volume.restrict (dominantHalfCollar e C P Q i)))
    (hmh : ∀ k l, MemLp
      (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) 2
      (volume.restrict (dominantHalfCollar e C P Q i))) :
    ∃ A : ℝ, 0 ≤ A ∧
      weakLpTerm f (volume.restrict (dominantHalfCollar e C P Q i)) +
          (∑ k, weakLpTerm (g k) (volume.restrict (dominantHalfCollar e C P Q i))) +
          (∑ k, ∑ l, weakLpTerm (h k l)
            (volume.restrict (dominantHalfCollar e C P Q i))) ≤
        A *
          (weakLpTerm (mulValue (tangentialLift (weight e C P Q i)) f)
              (volume.restrict (dominantHalfCollar e C P Q i)) +
            (∑ k, weakLpTerm
              (mulFirst (tangentialLift (weight e C P Q i)) f g k)
              (volume.restrict (dominantHalfCollar e C P Q i))) +
            (∑ k, ∑ l, weakLpTerm
              (mulSecond (tangentialLift (weight e C P Q i)) f g h k l)
              (volume.restrict (dominantHalfCollar e C P Q i)))) := by
  let ν := volume.restrict (dominantHalfCollar e C P Q i)
  let B := ((r : ℝ)⁻¹ / 2)⁻¹
  let V := weakLpTerm f ν
  let MV := weakLpTerm (mulValue (tangentialLift (weight e C P Q i)) f) ν
  let G := ∑ k, weakLpTerm (g k) ν
  let MG := ∑ k, weakLpTerm
    (mulFirst (tangentialLift (weight e C P Q i)) f g k) ν
  let H := ∑ k, ∑ l, weakLpTerm (h k l) ν
  let MH := ∑ k, ∑ l, weakLpTerm
    (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) ν
  obtain ⟨D₁, D₂, hD₁, hD₂, hd₁, hd₂⟩ :=
    exists_tangential_deriv_bounds e C P Q i
  have hr : r ≠ 0 := by
    intro hr
    subst r
    exact Fin.elim0 i
  have hB : 0 < B := inv_pos.mpr
    (div_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))) (by norm_num))
  have hv : V ≤ B * MV := by
    simpa only [V, MV, B, ν] using
      weakLpTerm_value_le_on_dominantHalfCollar e C P Q i f hf.aestronglyMeasurable hmv
  have hgrec (k : Fin 2) : weakLpTerm (g k) ν ≤
      B * (weakLpTerm
          (mulFirst (tangentialLift (weight e C P Q i)) f g k) ν + D₁ * V) := by
    apply weakLpTerm_first_le_on_dominantHalfCollar e C P Q i f g k hD₁
      (fun x hx ↦ hd₁ x k) hf (hgmem k).aestronglyMeasurable (hmg k)
  have hgSum : G ≤ B * (MG + 2 * D₁ * V) := by
    have h0 := hgrec 0
    have h1 := hgrec 1
    simp only [G, MG, Fin.sum_univ_two]
    nlinarith
  have hh (k l : Fin 2) : weakLpTerm (h k l) ν ≤
      B * (weakLpTerm
          (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) ν +
        D₁ * weakLpTerm (g k) ν + D₁ * weakLpTerm (g l) ν + D₂ * V) := by
    apply weakLpTerm_second_le_on_dominantHalfCollar e C P Q i f g h k l hD₁ hD₂
      (fun x hx ↦ hd₁ x k) (fun x hx ↦ hd₁ x l)
      (fun x hx ↦ hd₂ x k l) hf (hgmem k) (hgmem l) (hhmeas k l) (hmh k l)
  have hhSum : H ≤ B * (MH + 4 * D₁ * G + 4 * D₂ * V) := by
    have h00 := hh 0 0
    have h01 := hh 0 1
    have h10 := hh 1 0
    have h11 := hh 1 1
    simp only [H, MH, G, Fin.sum_univ_two]
    nlinarith
  have hMV : 0 ≤ MV := by
    exact weakLpTerm_nonneg _ _
  have hMG : 0 ≤ MG := by
    simp only [MG, Fin.sum_univ_two]
    exact add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _)
  have hMH : 0 ≤ MH := by
    simp only [MH, Fin.sum_univ_two]
    exact add_nonneg
      (add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _))
      (add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _))
  let cV := B + 2 * B ^ 2 * D₁ + 8 * B ^ 3 * D₁ ^ 2 + 4 * B ^ 2 * D₂
  let cG := B + 4 * B ^ 2 * D₁
  let cH := B
  let A := cV + cG + cH
  have hcV : 0 ≤ cV := by dsimp only [cV]; positivity
  have hcG : 0 ≤ cG := by dsimp only [cG]; positivity
  have hcH : 0 ≤ cH := hB.le
  have hGclosed : G ≤ B * MG + 2 * B ^ 2 * D₁ * MV := by
    have hs : (2 * B * D₁) * V ≤ (2 * B * D₁) * (B * MV) :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg (by norm_num) hB.le) hD₁)
    nlinarith [hgSum]
  have hHclosed : H ≤ B * MH + 4 * B ^ 2 * D₁ * MG +
      (8 * B ^ 3 * D₁ ^ 2 + 4 * B ^ 2 * D₂) * MV := by
    have hsG : (4 * B * D₁) * G ≤
        (4 * B * D₁) * (B * MG + 2 * B ^ 2 * D₁ * MV) :=
      mul_le_mul_of_nonneg_left hGclosed
        (mul_nonneg (mul_nonneg (by norm_num) hB.le) hD₁)
    have hsV : (4 * B * D₂) * V ≤ (4 * B * D₂) * (B * MV) :=
      mul_le_mul_of_nonneg_left hv
        (mul_nonneg (mul_nonneg (by norm_num) hB.le) hD₂)
    nlinarith [hhSum]
  refine ⟨A, add_nonneg (add_nonneg hcV hcG) hcH, ?_⟩
  change V + G + H ≤ A * (MV + MG + MH)
  nlinarith [hv, hGclosed, hHclosed,
    mul_nonneg hcV hMV, mul_nonneg hcG hMG, mul_nonneg hcH hMH,
    mul_nonneg (add_nonneg hcG hcH) hMV,
    mul_nonneg hcH hMG]

end SteklovLean.FullChartBoundaryDominantCollar

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.dominantLineNeighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.dominantLineNeighborhood

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.centeredPhysicalReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.centeredPhysicalReading

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.physicalDominantCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.physicalDominantCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.centeredPhysicalReading_tangential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.centeredPhysicalReading_tangential

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.isOpen_dominantLineNeighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.isOpen_dominantLineNeighborhood

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.measurableSet_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.measurableSet_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.boundaryCoordinate_mem_dominantLineNeighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.boundaryCoordinate_mem_dominantLineNeighborhood

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.boundaryPoint_mem_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.boundaryPoint_mem_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.centeredPhysicalReading_eq_boundaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.centeredPhysicalReading_eq_boundaryPoint

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.dominantSet_subset_physicalDominantCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.dominantSet_subset_physicalDominantCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.isOpen_physicalDominantCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.isOpen_physicalDominantCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.exists_compact_physicalDominantCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.exists_compact_physicalDominantCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.exists_open_compact_physicalDominantCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.exists_open_compact_physicalDominantCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.exists_finite_compact_physicalDominantCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.exists_finite_compact_physicalDominantCover

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.exists_finite_open_compact_physicalDominantCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.exists_finite_open_compact_physicalDominantCover

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.tangentialLift_pos_on_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.tangentialLift_pos_on_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.abs_inv_tangentialLift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.abs_inv_tangentialLift_le

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.exists_tangential_deriv_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.exists_tangential_deriv_bounds

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.abs_value_le_on_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.abs_value_le_on_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.abs_first_le_on_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.abs_first_le_on_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.abs_second_le_on_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.abs_second_le_on_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.weakLpTerm_value_le_on_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.weakLpTerm_value_le_on_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.weakLpTerm_first_le_on_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.weakLpTerm_first_le_on_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.weakLpTerm_second_le_on_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.weakLpTerm_second_le_on_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.exists_completeJet_le_localized_on_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.exists_completeJet_le_localized_on_dominantHalfCollar


/-- info: 'SteklovLean.FullChartBoundaryDominantCollar.exists_uniform_completeJet_le_localized_on_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantCollar.exists_uniform_completeJet_le_localized_on_dominantHalfCollar

end AxiomCheck
