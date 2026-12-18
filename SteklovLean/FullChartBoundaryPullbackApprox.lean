module

public import SteklovLean.HalfSpaceWithinApprox
public import SteklovLean.FullChartBoundaryTransition
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Approximation after the actual full boundary chart change

The centered two-dimensional transition is smooth within the closed model
half-plane. A compact cutoff supported in the actual overlap makes its
pullback of a smooth field C² within that half-plane. The resulting interior
approximation and literal boundary limits are constructed, rather than
included in the input.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryPullbackApprox

open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open AffineHaarWeakTransport HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWithinGreen HalfSpaceInwardMollifier HalfSpaceBoundaryLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)

private theorem contDiff_center :
    ContDiff ℝ ∞ (affine (coordinateFrame e) (-coordinateFrame e z)) :=
  (coordinateFrame e).contDiff.add contDiff_const

private theorem contDiff_uncenter :
    ContDiff ℝ ∞ (affine (coordinateFrame e) (-coordinateFrame e z)).symm := by
  change ContDiff ℝ ∞ (fun x ↦ (affine (coordinateFrame e) (-coordinateFrame e z)).symm x)
  simp only [affine_symm_apply]
  exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The inverse affine coordinates map the closed half-plane into the
actual model range, including its physical boundary. -/
theorem uncenter_mem_range
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    (affine (coordinateFrame e) (-coordinateFrame e z)).symm x ∈
      range ((𝓡∂ 2).transContinuousLinearEquiv e) := by
  have hz0 : coordinateFrame e z 0 = 0 := coordinate_zero_of_model_boundary e z hz
  rw [ModelWithCorners.transContinuousLinearEquiv_range]
  refine ⟨e.symm ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x), ?_, by simp⟩
  rw [range_modelWithCornersEuclideanHalfSpace]
  change 0 ≤ coordinateFrame e ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x) 0
  rw [affine_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  change 0 ≤ x 0 - -(coordinateFrame e z 0)
  simpa only [hz0, neg_zero, sub_zero] using (show 0 ≤ x 0 from hx)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (w : E) (c d : M)

/-- The genuine full chart overlap in the first centered half-plane coordinates. -/
def planeOverlap : Set CoordinatePlane :=
  (affine (coordinateFrame e) (-coordinateFrame e z)).symm ⁻¹'
    ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm.trans
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d)).source

/-- The full two-dimensional change between the actual centered charts. -/
def planeTransition (x : CoordinatePlane) : CoordinatePlane :=
  affine (coordinateFrame e) (-coordinateFrame e w)
    (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d
      ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm
        ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x)))

/-- The full transition has the required one-sided regularity at every point
of the genuine overlap. -/
theorem contDiffWithinAt_planeTransition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {x : CoordinatePlane} (hx : x ∈ planeOverlap e z c d) :
    ContDiffWithinAt ℝ ∞ (planeTransition e z w c d) upperHalfPlane x := by
  have ht := contDiffWithinAt_ext_coord_change
    (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) (n := ∞) d c hx
  have hm := ht.comp x (contDiff_uncenter e z).contDiffAt.contDiffWithinAt
    (fun y hy ↦ uncenter_mem_range e z hz hy)
  exact (contDiff_center e w).contDiffAt.comp_contDiffWithinAt x hm

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The full and one-dimensional overlaps have exactly the same boundary points. -/
theorem boundary_mem_planeOverlap_iff (t : ℝ) :
    boundaryPoint t ∈ planeOverlap e z c d ↔ t ∈ overlap e z c d := by
  simp only [planeOverlap, mem_preimage, ← linePoint_eq_inverse_affine,
    PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff,
    extChartAt_source]
  rfl

/-- Restricting the full chart change to the boundary gives the already
constructed physical parameter change. -/
theorem planeTransition_boundary
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    planeTransition e z w c d (boundaryPoint t) =
      boundaryPoint (transition e z w c d t) := by
  have hy := coordinates_mem_model_boundary e d ht.2
    (physicalPoint_isBoundaryPoint e z c hz ht.1)
  have hy0 : coordinateFrame e
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d (physicalPoint e z c t)) 0 = 0 :=
    coordinate_zero_of_model_boundary e _ hy
  have hw0 : coordinateFrame e w 0 = 0 := coordinate_zero_of_model_boundary e w hw
  unfold planeTransition
  rw [← linePoint_eq_inverse_affine, affine_apply]
  ext i
  fin_cases i
  · change coordinateFrame e
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d (physicalPoint e z c t)) 0 +
        -(coordinateFrame e w 0) = 0
    rw [hy0, hw0]
    ring
  · rfl

/-- A cutoff-localized pullback by the actual full chart transition. -/
def localizedPullback (χ f : CoordinatePlane → ℝ) (x : CoordinatePlane) : ℝ :=
  χ x * f (planeTransition e z w c d x)

theorem contDiffOn_localizedPullback
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {χ f : CoordinatePlane → ℝ} (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d) :
    ContDiffOn ℝ 2 (localizedPullback e z w c d χ f) upperHalfPlane := by
  intro x hx
  by_cases hs : x ∈ tsupport χ
  · exact hχ.contDiffAt.contDiffWithinAt.mul
      (hf.contDiffAt.comp_contDiffWithinAt x
        ((contDiffWithinAt_planeTransition e z w c d hz (hχU ⟨hs, hx⟩)).of_le (by norm_num)))
  · have he : χ =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hs
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    simp only [localizedPullback, hy, zero_mul]

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
theorem hasCompactSupport_localizedPullback {χ : CoordinatePlane → ℝ}
    (hχc : HasCompactSupport χ) (f : CoordinatePlane → ℝ) :
    HasCompactSupport (localizedPullback e z w c d χ f) := hχc.mul_right

/-- The actual localized chart pullback admits a constructed smooth interior
approximation, without an approximation or weak-derivative premise. -/
def interiorApprox_localizedPullback
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {χ f : CoordinatePlane → ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hf : ContDiff ℝ 2 f)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d) :
    InteriorApprox (localizedPullback e z w c d χ f)
      (withinPartial (localizedPullback e z w c d χ f))
      (fun i ↦ withinPartial (withinPartial (localizedPullback e z w c d χ f) i)) :=
  HalfSpaceWithinApprox.interiorApprox
    (contDiffOn_localizedPullback e z w c d hz hχ hf hχU)
    (hasCompactSupport_localizedPullback e z w c d hχc f)

/-- The actual chain and product rules for the first within derivative of
the localized pullback, including the derivative of the cutoff. -/
theorem withinPartial_localizedPullback
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {χ f : CoordinatePlane → ℝ} (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f)
    (i : Fin 2) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane)
    (hxU : x ∈ planeOverlap e z c d) :
    withinPartial (localizedPullback e z w c d χ f) i x =
      fderiv ℝ χ x (coordinateAxis i) * f (planeTransition e z w c d x) +
        χ x * fderiv ℝ f (planeTransition e z w c d x)
          (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis i)) := by
  have hτ := ((contDiffWithinAt_planeTransition e z w c d hz hxU).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hcomp := ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasFDerivWithinAt x hτ
  have hprod := (((hχ.differentiable (by norm_num)).differentiableAt.hasFDerivAt.hasFDerivWithinAt).mul
    hcomp).fderivWithin (uniqueDiffOn_upper x hx)
  change fderivWithin ℝ (localizedPullback e z w c d χ f) upperHalfPlane x = _ at hprod
  simp only [withinPartial, hprod, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  ring

/-- Literal pulled-back boundary value in the already established physical parameter. -/
def boundaryValue (χ f : CoordinatePlane → ℝ) (t : ℝ) : ℝ :=
  χ (boundaryPoint t) * f (boundaryPoint (transition e z w c d t))

/-- Literal first boundary reading with the full chart differential and cutoff term. -/
def boundaryFirst (χ f : CoordinatePlane → ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  fderiv ℝ χ (boundaryPoint t) (coordinateAxis i) *
      f (boundaryPoint (transition e z w c d t)) +
    χ (boundaryPoint t) * fderiv ℝ f (boundaryPoint (transition e z w c d t))
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint t)
        (coordinateAxis i))

theorem localizedPullback_boundary
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {χ : CoordinatePlane → ℝ} (f : CoordinatePlane → ℝ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d) (t : ℝ) :
    localizedPullback e z w c d χ f (boundaryPoint t) = boundaryValue e z w c d χ f t := by
  by_cases hs : boundaryPoint t ∈ tsupport χ
  · have hu : t ∈ overlap e z c d := (boundary_mem_planeOverlap_iff e z c d t).mp
      (hχU ⟨hs, by simp [upperHalfPlane, boundaryPoint]⟩)
    simp only [localizedPullback, boundaryValue, planeTransition_boundary e z w c d hz hw hu]
  · simp only [localizedPullback, boundaryValue, image_eq_zero_of_notMem_tsupport hs, zero_mul]

theorem withinPartial_localizedPullback_boundary
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {χ f : CoordinatePlane → ℝ} (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d) (i : Fin 2) (t : ℝ) :
    withinPartial (localizedPullback e z w c d χ f) i (boundaryPoint t) =
      boundaryFirst e z w c d χ f i t := by
  have hx : boundaryPoint t ∈ upperHalfPlane := by simp [upperHalfPlane, boundaryPoint]
  by_cases hs : boundaryPoint t ∈ tsupport χ
  · have hu := hχU ⟨hs, hx⟩
    rw [withinPartial_localizedPullback e z w c d hz hχ hf i hx hu,
      planeTransition_boundary e z w c d hz hw ((boundary_mem_planeOverlap_iff e z c d t).mp hu)]
    rfl
  · have he : localizedPullback e z w c d χ f =ᶠ[𝓝 (boundaryPoint t)] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
      simp only [localizedPullback, hy, Pi.zero_apply, zero_mul]
    simp only [withinPartial, he.fderivWithin_eq_of_nhds, fderivWithin_const_apply, zero_apply,
      boundaryFirst, fderiv_of_notMem_tsupport ℝ hs, image_eq_zero_of_notMem_tsupport hs,
      zero_mul, add_zero]

/-- The actual value trace of the constructed chart pullback is its literal
physical boundary composition. -/
theorem valueTrace_localizedPullback
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {χ f : CoordinatePlane → ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hf : ContDiff ℝ 2 f)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d) :
    valueTrace (interiorApprox_localizedPullback e z w c d hz hχ hχc hf hχU) =ᵐ[volume]
      boundaryValue e z w c d χ f := by
  exact (HalfSpaceWithinApprox.valueTrace_interiorApprox
    (contDiffOn_localizedPullback e z w c d hz hχ hf hχU)
    (hasCompactSupport_localizedPullback e z w c d hχc f)).trans
      (.of_forall (localizedPullback_boundary e z w c d hz hw f hχU))

/-- Both actual first traces satisfy the literal covector chain rule for
the physical chart pullback, including the cutoff contribution. -/
theorem firstTrace_localizedPullback
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {χ f : CoordinatePlane → ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hf : ContDiff ℝ 2 f)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d) (i : Fin 2) :
    firstTrace (interiorApprox_localizedPullback e z w c d hz hχ hχc hf hχU) i =ᵐ[volume]
      boundaryFirst e z w c d χ f i := by
  exact (HalfSpaceWithinApprox.firstTrace_interiorApprox
    (contDiffOn_localizedPullback e z w c d hz hχ hf hχU)
    (hasCompactSupport_localizedPullback e z w c d hχc f) i).trans
      (.of_forall (withinPartial_localizedPullback_boundary e z w c d hz hw hχ hf hχU i))

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The genuine overlap supplies one ambient smooth compact cutoff, equal
to one near the physical boundary point, before selecting any input function. -/
theorem exists_overlap_cutoff
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    ∃ χ : CoordinatePlane → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      χ =ᶠ[𝓝 (boundaryPoint t)] 1 ∧
      tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d := by
  let V : Set CoordinatePlane :=
    (affine (coordinateFrame e) (-coordinateFrame e z)).symm ⁻¹'
      ((𝓡∂ 2).transContinuousLinearEquiv e).symm ⁻¹'
        ((chartAt (EuclideanHalfSpace 2) c).symm.trans
          (chartAt (EuclideanHalfSpace 2) d)).source
  have hV : IsOpen V :=
    ((((chartAt (EuclideanHalfSpace 2) c).symm.trans
      (chartAt (EuclideanHalfSpace 2) d)).open_source.preimage
        ((𝓡∂ 2).transContinuousLinearEquiv e).continuous_symm).preimage
          (affine (coordinateFrame e) (-coordinateFrame e z)).symm.continuous)
  have ht0 := (boundary_mem_planeOverlap_iff e z c d t).mpr ht
  change (affine (coordinateFrame e) (-coordinateFrame e z)).symm (boundaryPoint t) ∈
    ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm.trans
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d)).source at ht0
  rw [ext_coord_change_source_eq d c] at ht0
  obtain ⟨K, hK, hSK, hKV⟩ := exists_compact_between (isCompact_singleton (x := boundaryPoint t))
    hV (singleton_subset_iff.mpr ht0.1)
  obtain ⟨χ, hχone, hχzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, CoordinatePlane) (n := ⊤)
      (isClosed_singleton (x := boundaryPoint t)) hSK
  have hχK : tsupport (χ : CoordinatePlane → ℝ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hnot
    exact hx (hχzero x hnot)
  refine ⟨χ, χ.contMDiff.contDiff,
    hK.of_isClosed_subset (isClosed_tsupport _) hχK, ?_, ?_⟩
  · simpa only [nhdsSet_singleton, Filter.EventuallyEq, Pi.one_apply] using hχone
  · intro x hx
    change (affine (coordinateFrame e) (-coordinateFrame e z)).symm x ∈
      ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm.trans
        (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d)).source
    rw [ext_coord_change_source_eq d c]
    exact ⟨hKV (hχK hx.1), uncenter_mem_range e z hz hx.2⟩

/-- Geometry chooses one cutoff at the actual overlap point. Every C² input
then has a constructed interior approximation whose three actual boundary
limits are the physical value and covector pullbacks. -/
theorem exists_boundary_pullback_approx
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    ∃ χ : CoordinatePlane → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      χ =ᶠ[𝓝 (boundaryPoint t)] 1 ∧
      tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d ∧
      ∀ f : CoordinatePlane → ℝ, ContDiff ℝ 2 f →
        ∃ A : InteriorApprox (localizedPullback e z w c d χ f)
          (withinPartial (localizedPullback e z w c d χ f))
          (fun i ↦ withinPartial (withinPartial (localizedPullback e z w c d χ f) i)),
          valueTrace A =ᵐ[volume] boundaryValue e z w c d χ f ∧
            ∀ i, firstTrace A i =ᵐ[volume] boundaryFirst e z w c d χ f i := by
  obtain ⟨χ, hχ, hχc, hχone, hχU⟩ := exists_overlap_cutoff e z c d hz ht
  refine ⟨χ, hχ, hχc, hχone, hχU, ?_⟩
  intro f hf
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  exact ⟨interiorApprox_localizedPullback e z w c d hz hχ2 hχc hf hχU,
    valueTrace_localizedPullback e z w c d hz hw hχ2 hχc hf hχU,
    fun i ↦ firstTrace_localizedPullback e z w c d hz hw hχ2 hχc hf hχU i⟩

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.uncenter_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uncenter_mem_range

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.planeOverlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms planeOverlap

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.planeTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms planeTransition

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.contDiffWithinAt_planeTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffWithinAt_planeTransition

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.boundary_mem_planeOverlap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_mem_planeOverlap_iff

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.planeTransition_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms planeTransition_boundary

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.localizedPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localizedPullback

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.contDiffOn_localizedPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_localizedPullback

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.hasCompactSupport_localizedPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasCompactSupport_localizedPullback

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.interiorApprox_localizedPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interiorApprox_localizedPullback

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.withinPartial_localizedPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withinPartial_localizedPullback

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.boundaryValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundaryValue

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.boundaryFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundaryFirst

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.localizedPullback_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localizedPullback_boundary

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.withinPartial_localizedPullback_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withinPartial_localizedPullback_boundary

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.valueTrace_localizedPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace_localizedPullback

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.firstTrace_localizedPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace_localizedPullback

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.exists_overlap_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_overlap_cutoff

/-- info: 'SteklovLean.FullChartBoundaryPullbackApprox.exists_boundary_pullback_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_pullback_approx

end SteklovLean.FullChartBoundaryPullbackApprox
