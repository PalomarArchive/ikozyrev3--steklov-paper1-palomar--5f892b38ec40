module

public import SteklovLean.HalfSpaceTraceLocality

@[expose] public section

/-!
# Normal Green identity with regularity only on the closed half-plane

Boundary chart transitions are smooth within the model range. These results
identify literal boundary values using that one-sided regularity, without
requiring an ambient smooth extension across the physical boundary.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal Topology ContDiff

namespace SteklovLean.HalfSpaceWithinGreen

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits

/-- Compact support and continuity on a closed set suffice for every restricted
`Lᵖ` membership; continuity outside the set is unnecessary. -/
theorem memLp_restrict_of_continuousOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {s : Set X}
    {f : X → ℝ} (hs : IsClosed s) (hf : ContinuousOn f s)
    (hfc : HasCompactSupport f) (p : ℝ≥0∞) : MemLp f p (μ.restrict s) := by
  have hK : IsCompact (tsupport f ∩ s) := hfc.inter_right hs
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (hf.mono inter_subset_right)).isBounded.exists_norm_le
  apply hfc.memLp_of_bound (hf.aestronglyMeasurable hs.measurableSet) (max C 0)
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  by_cases hxf : x ∈ tsupport f
  · exact (hC _ (mem_image_of_mem f ⟨hxf, hx⟩)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hxf, norm_zero]
    exact le_max_right _ _

theorem isClosed_upper : IsClosed upperHalfPlane :=
  isClosed_le continuous_const (continuous_apply 0)

theorem upper_mem_nhds {x : CoordinatePlane} (hx : 0 < x 0) :
    upperHalfPlane ∈ 𝓝 x := by
  have ho : IsOpen {y : CoordinatePlane | (0 : ℝ) < y 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h := ho.mem_nhds hx
  exact mem_of_superset h (fun y hy ↦ show 0 ≤ y 0 from le_of_lt hy)

theorem uniqueDiffOn_upper : UniqueDiffOn ℝ upperHalfPlane := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    change 0 ≤ a * x 0 + b * y 0
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  · exact ⟨coordinateAxis 0, mem_interior_iff_mem_nhds.mpr
      (upper_mem_nhds (by simp [coordinateAxis]))⟩

/-- Coordinate derivative taken within the actual closed half-plane. -/
def withinPartial (f : CoordinatePlane → ℝ) (i : Fin 2) (x : CoordinatePlane) : ℝ :=
  fderivWithin ℝ f upperHalfPlane x (coordinateAxis i)

theorem continuousOn_withinPartial {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 1 f upperHalfPlane) (i : Fin 2) :
    ContinuousOn (withinPartial f i) upperHalfPlane :=
  (hf.continuousOn_fderivWithin uniqueDiffOn_upper le_rfl).clm_apply continuousOn_const

theorem hasCompactSupport_withinPartial {f : CoordinatePlane → ℝ}
    (hfc : HasCompactSupport f) (i : Fin 2) : HasCompactSupport (withinPartial f i) := by
  refine HasCompactSupport.intro hfc ?_
  intro x hx
  have he : f =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  simp [withinPartial, he.fderivWithin_eq_of_nhds]

/-- A within derivative cannot create support outside the support of the original scalar. -/
theorem tsupport_withinPartial_subset (f : CoordinatePlane → ℝ) (i : Fin 2) :
    tsupport (withinPartial f i) ⊆ tsupport f := by
  intro x hx
  by_contra hxf
  have he : f =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hxf
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp he
  have hz : withinPartial f i =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    have hey : f =ᶠ[𝓝 y] fun _ ↦ 0 := Filter.mem_of_superset (hUopen.mem_nhds hy) hU
    simp [withinPartial, hey.fderivWithin_eq_of_nhds]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx

theorem memLp_withinPartial {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 1 f upperHalfPlane) (hfc : HasCompactSupport f)
    (i : Fin 2) (p : ℝ≥0∞) : MemLp (withinPartial f i) p (volume.restrict upperHalfPlane) :=
  memLp_restrict_of_continuousOn isClosed_upper (continuousOn_withinPartial hf i)
    (hasCompactSupport_withinPartial hfc i) p

/-- The normal slice has the within derivative as an ordinary derivative
at each strictly interior point. -/
theorem hasDerivAt_normal_slice {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 1 f upperHalfPlane) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ f (cle.symm (r, t)))
      (withinPartial f 0 (cle.symm (s, t))) s := by
  have hx : cle.symm (s, t) ∈ upperHalfPlane := by
    change 0 ≤ (cle.symm (s, t)) 0
    simpa using hs.le
  have hd := ((hf.differentiableOn one_ne_zero _ hx).hasFDerivWithinAt.hasFDerivAt
    (upper_mem_nhds (by simpa using hs))).comp s
      (hasDerivAt_lineSlice_fst s t).hasFDerivAt
  simpa only [withinPartial, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hd.hasDerivAt

/-- The normal fundamental theorem uses continuity from inside at the boundary. -/
theorem inner_normal {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 1 f upperHalfPlane) (hfc : HasCompactSupport f) (t : ℝ) :
    ∫ s in Ici (0 : ℝ), withinPartial f 0 (cle.symm (s, t)) = -f (boundaryPoint t) := by
  have hm : MapsTo (fun s : ℝ ↦ cle.symm (s, t)) (Ici 0) upperHalfPlane := by
    intro s hs
    change 0 ≤ (cle.symm (s, t)) 0
    simpa using hs
  have hc : ContinuousOn (fun s : ℝ ↦ f (cle.symm (s, t))) (Ici 0) :=
    hf.continuousOn.comp (by fun_prop) hm
  have hd : ContinuousOn (fun s : ℝ ↦ withinPartial f 0 (cle.symm (s, t))) (Ici 0) :=
    (continuousOn_withinPartial hf 0).comp (by fun_prop) hm
  have hi : IntegrableOn (fun s : ℝ ↦ withinPartial f 0 (cle.symm (s, t))) (Ici 0) :=
    memLp_one_iff_integrable.mp (memLp_restrict_of_continuousOn isClosed_Ici hd
      (hasCompactSupport_slice_fst (hasCompactSupport_withinPartial hfc 0) t) 1)
  have hlim : Tendsto (fun s : ℝ ↦ f (cle.symm (s, t))) atTop (𝓝 0) := by
    have hcs := hasCompactSupport_slice_fst hfc t
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hcs
    exact (hcs.filter_mono _root_.atTop_le_cocompact).tendsto
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto (hc 0 self_mem_Ici)
      (fun s hs ↦ hasDerivAt_normal_slice hf hs t) (hi.mono_set Ioi_subset_Ici_self) hlim,
    zero_sub, cle_symm_zero_snd]

/-- The product-coordinate transfer for any integrand on the half-plane. -/
theorem integral_upper_eq_prod (q : CoordinatePlane → ℝ) :
    ∫ x, q x ∂(volume.restrict upperHalfPlane) =
      ∫ y in Ici (0 : ℝ) ×ˢ (univ : Set ℝ), q (cle.symm y) ∂(volume.prod volume) := by
  have H := measurePreserving_cle.setIntegral_image_emb measurableEmbedding_cle
    (fun p ↦ q (cle.symm p)) upperHalfPlane
  rw [image_upperHalfPlane] at H
  simp only [ContinuousLinearEquiv.symm_apply_apply] at H
  rw [← H, Measure.volume_eq_prod]

/-- Gauss' formula in the normal direction for `C¹` regularity on the closed
half-plane. No derivative or continuity on the lower half-plane is required. -/
theorem integral_normal {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 1 f upperHalfPlane) (hfc : HasCompactSupport f) :
    ∫ x, withinPartial f 0 x ∂(volume.restrict upperHalfPlane) =
      -∫ t, f (boundaryPoint t) := by
  have hi : IntegrableOn (withinPartial f 0) upperHalfPlane :=
    memLp_one_iff_integrable.mp (memLp_withinPartial hf hfc 0 1)
  have hp : IntegrableOn (fun p : ℝ × ℝ ↦ withinPartial f 0 (cle.symm p))
      (Ici 0 ×ˢ univ) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← image_upperHalfPlane]
    apply (measurePreserving_cle.integrableOn_image measurableEmbedding_cle).mpr
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hi
  have hF : Integrable (uncurry (fun s t : ℝ ↦ withinPartial f 0 (cle.symm (s, t))))
      ((volume.restrict (Ici 0)).prod (volume.restrict univ)) := by
    rw [Measure.prod_restrict]
    exact hp
  rw [integral_upper_eq_prod, setIntegral_prod _ hp, integral_integral_swap hF]
  simp only [setIntegral_univ, inner_normal hf hfc, integral_neg]

/-- Literal restriction to the boundary is continuous under within regularity. -/
theorem continuous_boundary {f : CoordinatePlane → ℝ}
    (hf : ContinuousOn f upperHalfPlane) : Continuous (fun t ↦ f (boundaryPoint t)) := by
  have hm : MapsTo (fun t : ℝ ↦ cle.symm (0, t)) univ upperHalfPlane := by
    intro t ht
    change 0 ≤ (cle.symm (0, t)) 0
    simp
  have hc : ContinuousOn (fun t : ℝ ↦ f (cle.symm (0, t))) univ :=
    hf.comp (by fun_prop) hm
  simpa only [cle_symm_zero_snd] using continuousOn_univ.mp hc

theorem memLp_boundary {f : CoordinatePlane → ℝ}
    (hf : ContinuousOn f upperHalfPlane) (hfc : HasCompactSupport f) (p : ℝ≥0∞) :
    MemLp (fun t ↦ f (boundaryPoint t)) p volume := by
  apply (continuous_boundary hf).memLp_of_hasCompactSupport
  simpa only [cle_symm_zero_snd] using hasCompactSupport_slice_snd hfc 0

/-- Normal integration by parts for data smooth only within the half-plane
and an ordinary compact smooth test. -/
theorem green_normal {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 1 f upperHalfPlane) (hfc : HasCompactSupport f)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, f x * fderiv ℝ φ x (coordinateAxis 0) ∂(volume.restrict upperHalfPlane) =
      -boundaryPairing (fun t ↦ f (boundaryPoint t)) φ -
        ∫ x, withinPartial f 0 x * φ x ∂(volume.restrict upperHalfPlane) := by
  have hφ1 : ContDiffOn ℝ 1 φ upperHalfPlane := (hφ.of_le (by norm_num)).contDiffOn
  have H := integral_normal (hf.mul hφ1) hφc.mul_left
  have he : ∀ x ∈ upperHalfPlane,
      withinPartial (fun y ↦ f y * φ y) 0 x =
        f x * fderiv ℝ φ x (coordinateAxis 0) + withinPartial f 0 x * φ x := by
    intro x hx
    have hd := ((hf.differentiableOn one_ne_zero x hx).hasFDerivWithinAt.mul
      ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)).fderivWithin
        (uniqueDiffOn_upper x hx)
    change fderivWithin ℝ (fun y ↦ f y * φ y) upperHalfPlane x = _ at hd
    simp only [withinPartial, hd, add_apply, smul_apply, smul_eq_mul]
    ring
  have h1 : Integrable (fun x ↦ f x * fderiv ℝ φ x (coordinateAxis 0))
      (volume.restrict upperHalfPlane) :=
    memLp_one_iff_integrable.mp (memLp_restrict_of_continuousOn isClosed_upper
      (hf.continuousOn.mul
        (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis 0)).continuous.continuousOn)
      hfc.mul_right 1)
  have h2 : Integrable (fun x ↦ withinPartial f 0 x * φ x)
      (volume.restrict upperHalfPlane) :=
    memLp_one_iff_integrable.mp (memLp_restrict_of_continuousOn isClosed_upper
      ((continuousOn_withinPartial hf 0).mul hφ.continuous.continuousOn)
      (hasCompactSupport_withinPartial hfc 0).mul_right 1)
  have hi := integral_congr_ae (μ := volume.restrict upperHalfPlane)
    ((ae_restrict_mem measurableSet_upperHalfPlane).mono fun x hx ↦ he x hx)
  rw [integral_add h1 h2] at hi
  rw [hi] at H
  change (∫ x, f x * fderiv ℝ φ x (coordinateAxis 0) ∂(volume.restrict upperHalfPlane)) =
    -(∫ t, f (boundaryPoint t) * φ (boundaryPoint t)) -
      ∫ x, withinPartial f 0 x * φ x ∂(volume.restrict upperHalfPlane)
  linarith only [H]

/-- For a representative smooth up to the boundary, the actual value trace
equals its literal restriction. Only interior value and derivative readings
are compared; no boundary compatibility is an assumption. -/
theorem valueTrace_eq_boundary {f F : CoordinatePlane → ℝ}
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) (hF : ContDiffOn ℝ 1 F upperHalfPlane)
    (hFc : HasCompactSupport F)
    (hv : f =ᵐ[volume.restrict upperHalfPlane] F)
    (hd : g 0 =ᵐ[volume.restrict upperHalfPlane] withinPartial F 0) :
    valueTrace A =ᵐ[volume] fun t ↦ F (boundaryPoint t) := by
  have H := HalfSpaceTraceLocality.trace_ae_eq_on_of_green
    (exists_valueTrace A).choose_spec.1 (memLp_boundary hF.continuousOn hFc 2)
    (fun φ hφ hφc ↦ by
      have HG := (toUpperGreenW22Data A).firstGreen 0 φ hφ hφc
      simp only [ite_true] at HG
      exact HG)
    (fun φ hφ hφc ↦ green_normal hF hFc hφ hφc) isOpen_univ
    (hv.mono fun x hx _ ↦ hx) (hd.mono fun x hx _ ↦ hx)
  exact H.mono fun t ht ↦ ht (mem_univ _)

/-- The same identification applies to each actual first trace, using the
corresponding first and second interior readings. -/
theorem firstTrace_eq_boundary {f G : CoordinatePlane → ℝ}
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) (i : Fin 2) (hG : ContDiffOn ℝ 1 G upperHalfPlane)
    (hGc : HasCompactSupport G)
    (hv : g i =ᵐ[volume.restrict upperHalfPlane] G)
    (hd : h i 0 =ᵐ[volume.restrict upperHalfPlane] withinPartial G 0) :
    firstTrace A i =ᵐ[volume] fun t ↦ G (boundaryPoint t) := by
  have H := HalfSpaceTraceLocality.trace_ae_eq_on_of_green
    (exists_firstTrace A i).choose_spec.1 (memLp_boundary hG.continuousOn hGc 2)
    (fun φ hφ hφc ↦ by
      have HG := (toUpperGreenW22Data A).secondGreen i 0 φ hφ hφc
      simp only [ite_true] at HG
      exact HG)
    (fun φ hφ hφc ↦ green_normal hG hGc hφ hφc) isOpen_univ
    (hv.mono fun x hx _ ↦ hx) (hd.mono fun x hx _ ↦ hx)
  exact H.mono fun t ht ↦ ht (mem_univ _)

/-- info: 'SteklovLean.HalfSpaceWithinGreen.memLp_restrict_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms memLp_restrict_of_continuousOn

/-- info: 'SteklovLean.HalfSpaceWithinGreen.isClosed_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isClosed_upper

/-- info: 'SteklovLean.HalfSpaceWithinGreen.upper_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_mem_nhds

/-- info: 'SteklovLean.HalfSpaceWithinGreen.uniqueDiffOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniqueDiffOn_upper

/-- info: 'SteklovLean.HalfSpaceWithinGreen.withinPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withinPartial

/-- info: 'SteklovLean.HalfSpaceWithinGreen.continuousOn_withinPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_withinPartial

/-- info: 'SteklovLean.HalfSpaceWithinGreen.hasCompactSupport_withinPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasCompactSupport_withinPartial

/-- info: 'SteklovLean.HalfSpaceWithinGreen.tsupport_withinPartial_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tsupport_withinPartial_subset

/-- info: 'SteklovLean.HalfSpaceWithinGreen.memLp_withinPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms memLp_withinPartial

/-- info: 'SteklovLean.HalfSpaceWithinGreen.hasDerivAt_normal_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_normal_slice

/-- info: 'SteklovLean.HalfSpaceWithinGreen.inner_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inner_normal

/-- info: 'SteklovLean.HalfSpaceWithinGreen.integral_upper_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_upper_eq_prod

/-- info: 'SteklovLean.HalfSpaceWithinGreen.integral_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_normal

/-- info: 'SteklovLean.HalfSpaceWithinGreen.continuous_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_boundary

/-- info: 'SteklovLean.HalfSpaceWithinGreen.memLp_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms memLp_boundary

/-- info: 'SteklovLean.HalfSpaceWithinGreen.green_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms green_normal

/-- info: 'SteklovLean.HalfSpaceWithinGreen.valueTrace_eq_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace_eq_boundary

/-- info: 'SteklovLean.HalfSpaceWithinGreen.firstTrace_eq_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace_eq_boundary

end SteklovLean.HalfSpaceWithinGreen
