module

public import SteklovLean.FullChartPlaneTransitionL2

@[expose] public section

/-!
# Derivatives of localized physical chart pullbacks

The actual product, covector and ordered Hessian chain rules are finite
sums of scalar pullbacks with coefficients determined by the cutoff and
the real chart transition. Compact geometry controls these coefficients.
The same original interior approximation therefore converges in the value,
both first derivatives and all four ordered second within derivatives.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartPlanePullbackJet

open FullChartBoundaryPullbackApprox FullChartPlaneTransitionBounds FullChartPlaneTransitionL2
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen HalfSpaceInwardMollifier

private theorem linear_apply_coordinates (L : CoordinatePlane →L[ℝ] ℝ) (v : CoordinatePlane) :
    L v = ∑ k, v k * L (coordinateAxis k) := by
  have hv : v = ∑ k, v k • coordinateAxis k := by
    ext i
    simp [coordinateAxis_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem tendsto_toLp_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f : α → ℝ} (hs : ∀ n, MemLp (s n) 2 μ) (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 (hf.toLp f)) ↔
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

private theorem add_convergence {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : ℕ → α → ℝ} {f g : α → ℝ}
    (hs : ∀ n, MemLp (s n) 2 μ) (ht : ∀ n, MemLp (t n) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h1 : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ (eLpNorm (fun x ↦ t n x - g x) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ (s n x + t n x) - (f x + g x)) 2 μ).toReal)
      atTop (𝓝 0) := by
  apply (tendsto_toLp_iff (fun n ↦ (hs n).add (ht n)) (hf.add hg)).mp
  simpa only [← MemLp.toLp_add] using ((tendsto_toLp_iff hs hf).mpr h1).add
    ((tendsto_toLp_iff ht hg).mpr h2)

private theorem norm_eq_restrict {K : Set CoordinatePlane} (hK : MeasurableSet K)
    (hKU : K ⊆ upperHalfPlane) {q : CoordinatePlane → ℝ}
    (hq : ∀ x ∈ upperHalfPlane, x ∉ K → q x = 0) :
    eLpNorm q 2 (volume.restrict upperHalfPlane) = eLpNorm q 2 (volume.restrict K) := by
  have he : q =ᵐ[volume.restrict upperHalfPlane] K.indicator q := by
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    by_cases hxK : x ∈ K
    · exact (indicator_of_mem hxK q).symm
    · simp only [hq x hx hxK, indicator_of_notMem hxK]
  rw [eLpNorm_congr_ae he, eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet,
    Measure.restrict_restrict hK, inter_eq_left.mpr hKU]

private theorem memLp_of_zero_outside {K : Set CoordinatePlane} (hK : MeasurableSet K)
    (hKU : K ⊆ upperHalfPlane) {q : CoordinatePlane → ℝ}
    (hq : ∀ x ∈ upperHalfPlane, x ∉ K → q x = 0) (hm : MemLp q 2 (volume.restrict K)) :
    MemLp q 2 (volume.restrict upperHalfPlane) := by
  have hi : MemLp (K.indicator q) 2 (volume.restrict upperHalfPlane) := by
    apply (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr
    rwa [Measure.restrict_restrict hK, inter_eq_left.mpr hKU]
  apply hi.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  by_cases hxK : x ∈ K
  · exact indicator_of_mem hxK q
  · simp only [indicator_of_notMem hxK, hq x hx hxK]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)

/-- The covector law, including the derivative of the spatial cutoff. -/
def firstPullback (χ f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (i : Fin 2) (x : CoordinatePlane) : ℝ :=
  fderiv ℝ χ x (coordinateAxis i) * f (planeTransition e z w c d x) +
    ∑ k, (χ x * (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x
      (coordinateAxis i)) k) * g k (planeTransition e z w c d x)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
theorem firstPullback_eq_zero {χ : CoordinatePlane → ℝ} (f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2) {x : CoordinatePlane} (hx : x ∉ tsupport χ) :
    firstPullback e z w c d χ f g i x = 0 := by
  simp [firstPullback, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]

/-- The genuine within derivative equals the finite covector expression
at every point of the closed half-plane, including outside the overlap. -/
theorem withinPartial_eq_firstPullback
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {χ f : CoordinatePlane → ℝ} (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    (i : Fin 2) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    withinPartial (localizedPullback e z w c d χ f) i x =
      firstPullback e z w c d χ f (fun k y ↦ fderiv ℝ f y (coordinateAxis k)) i x := by
  by_cases hs : x ∈ tsupport χ
  · rw [withinPartial_localizedPullback e z w c d hz hχ hf i hx (hχU ⟨hs, hx⟩)]
    rw [linear_apply_coordinates (fderiv ℝ f (planeTransition e z w c d x))]
    simp only [firstPullback, Finset.mul_sum, mul_assoc]
  · have he : localizedPullback e z w c d χ f =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
      simp only [localizedPullback, hy, Pi.zero_apply, zero_mul]
    rw [firstPullback_eq_zero e z w c d f _ i hs]
    simp only [withinPartial, he.fderivWithin_eq_of_nhds, fderivWithin_const_apply, zero_apply]

variable (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {K : Set CoordinatePlane} (hK : IsCompact K) (hKU : K ⊆ planeOverlap e z c d)

include hz hw hK hKU in
private theorem weighted_memLp (ψ : CoordinatePlane → ℝ) (hψ : ContinuousOn ψ K)
    {q : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    MemLp (fun x ↦ ψ x * q (planeTransition e z w c d x)) 2 (volume.restrict K) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hψ
  have hm : MemLp ψ ⊤ (volume.restrict K) := memLp_top_of_bound
    (hψ.aestronglyMeasurable hK.measurableSet) B
      ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hB x hx)
  exact hm.fun_mul (r := 2) (memLp_pullback e z w c d hz hw hK hKU hq)

include hz hKU in
private theorem continuousOn_coefficient {χ : CoordinatePlane → ℝ} (hχ : Continuous χ)
    (i k : Fin 2) : ContinuousOn (fun x ↦ χ x *
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis i)) k) K :=
  hχ.continuousOn.mul ((continuous_apply k).comp_continuousOn
    (((continuousOn_firstDerivative e z w c d hz).mono hKU).clm_apply continuousOn_const))

include hz hw hK hKU in
private theorem first_memLp_compact {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) {g : Fin 2 → CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict upperHalfPlane)) (i : Fin 2) :
    MemLp (firstPullback e z w c d χ f g i) 2 (volume.restrict K) := by
  have hχi : Continuous (fun x ↦ fderiv ℝ χ x (coordinateAxis i)) :=
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h0 := weighted_memLp e z w c d hz hw hK hKU _ hχi.continuousOn hf
  have hg' := fun k ↦ weighted_memLp e z w c d hz hw hK hKU _
    (continuousOn_coefficient e z w c d hz hKU hχ.continuous i k) (hg k)
  convert h0.add ((hg' 0).add (hg' 1)) using 1
  ext x
  simp only [firstPullback, Fin.sum_univ_two, Pi.add_apply]

include hz hw in
/-- The transformed first slots are actual L² functions on the entire
upper half-plane. Compactness supplies every coefficient bound. -/
theorem firstPullback_memLp {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict upperHalfPlane)) (i : Fin 2) :
    MemLp (firstPullback e z w c d χ f g i) 2 (volume.restrict upperHalfPlane) := by
  have hK : IsCompact (tsupport χ ∩ upperHalfPlane) := hχc.inter_right isClosed_upper
  apply memLp_of_zero_outside hK.measurableSet inter_subset_right
    (fun x hx hs ↦ firstPullback_eq_zero e z w c d f g i (fun hxt ↦ hs ⟨hxt, hx⟩))
  exact first_memLp_compact e z w c d hz hw hK hχU hχ hf hg i

include hz hw in
/-- Convergence of the source value and both first components forces
convergence of both true transformed covector expressions in L². -/
theorem firstPullback_tendsto {χ : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {s : ℕ → CoordinatePlane → ℝ} {r : ℕ → Fin 2 → CoordinatePlane → ℝ}
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    (hs : ∀ n, MemLp (s n) 2 (volume.restrict upperHalfPlane))
    (hr : ∀ n k, MemLp (r n k) 2 (volume.restrict upperHalfPlane))
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict upperHalfPlane))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : ∀ k, Tendsto (fun n ↦ (eLpNorm (fun x ↦ r n k x - g k x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) (i : Fin 2) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ firstPullback e z w c d χ (s n) (r n) i x -
      firstPullback e z w c d χ f g i x) 2 (volume.restrict upperHalfPlane)).toReal)
      atTop (𝓝 0) := by
  let K : Set CoordinatePlane := tsupport χ ∩ upperHalfPlane
  have hK : IsCompact K := hχc.inter_right isClosed_upper
  have hc0 : ContinuousOn (fun x ↦ fderiv ℝ χ x (coordinateAxis i)) K :=
    ((hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn
  have hc := fun k ↦ continuousOn_coefficient e z w c d hz hχU hχ.continuous i k
  have h0 := weighted_pullback_tendsto e z w c d hz hw hK hχU _ hc0 hs hf hv
  have h1 := fun k ↦ weighted_pullback_tendsto e z w c d hz hw hK hχU _ (hc k)
    (fun n ↦ hr n k) (hg k) (hd k)
  have hm0 := fun n ↦ weighted_memLp e z w c d hz hw hK hχU _ hc0 (hs n)
  have hm := fun n k ↦ weighted_memLp e z w c d hz hw hK hχU _ (hc k) (hr n k)
  have hf0 := weighted_memLp e z w c d hz hw hK hχU _ hc0 hf
  have hfg := fun k ↦ weighted_memLp e z w c d hz hw hK hχU _ (hc k) (hg k)
  have H := add_convergence hm0 (fun n ↦ (hm n 0).add (hm n 1)) hf0 ((hfg 0).add (hfg 1)) h0
    (add_convergence (fun n ↦ hm n 0) (fun n ↦ hm n 1) (hfg 0) (hfg 1) (h1 0) (h1 1))
  have H' : Tendsto (fun n ↦ (eLpNorm (fun x ↦ firstPullback e z w c d χ (s n) (r n) i x -
      firstPullback e z w c d χ f g i x) 2 (volume.restrict K)).toReal) atTop (𝓝 0) := by
    simpa only [firstPullback, Fin.sum_univ_two, Pi.add_apply] using H
  refine H'.congr fun n ↦ congrArg ENNReal.toReal ?_
  symm
  apply norm_eq_restrict hK.measurableSet inter_subset_right
  intro x hx hs
  have hxt : x ∉ tsupport χ := fun hxt ↦ hs ⟨hxt, hx⟩
  rw [firstPullback_eq_zero e z w c d (s n) (r n) i hxt,
    firstPullback_eq_zero e z w c d f g i hxt, sub_self]

include hz hw in
/-- The very same genuine interior approximation now converges in each
first within derivative after the localized physical chart change. -/
theorem interiorApprox_first_tendsto {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) (i : Fin 2) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial
      (localizedPullback e z w c d χ (A.seq n)) i x - firstPullback e z w c d χ f g i x) 2
        (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  have hs := fun n ↦ memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
    (A.seq_contDiff n).continuous.continuousOn (A.seq_hasCompactSupport n) 2
  have hr := fun n k ↦ memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
    (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis k)).continuous.continuousOn
    ((A.seq_hasCompactSupport n).fderiv_apply ℝ (coordinateAxis k)) 2
  have H := firstPullback_tendsto e z w c d hz hw hχ hχc hχU hs hr A.value_memLp
    A.first_memLp A.tendsto_value A.tendsto_first i
  refine H.congr fun n ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  rw [withinPartial_eq_firstPullback e z w c d hz hχ ((A.seq_contDiff n).of_le (by norm_num)) hχU i hx]


/-- Ordered second-coordinate law. It includes the Hessian of the cutoff,
the two mixed cutoff terms, and the second derivative of the true chart change. -/
def secondPullback (χ f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (i j : Fin 2) (x : CoordinatePlane) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ χ y (coordinateAxis i)) x (coordinateAxis j) *
    f (planeTransition e z w c d x) +
  (∑ k, (fderiv ℝ χ x (coordinateAxis i) *
        (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis j)) k +
      fderiv ℝ χ x (coordinateAxis j) *
        (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis i)) k +
      χ x * (fderivWithin ℝ
        (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane) upperHalfPlane x
          (coordinateAxis j) (coordinateAxis i)) k) * g k (planeTransition e z w c d x)) +
  ∑ k, ∑ l, (χ x *
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis i)) k *
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis j)) l) *
        h k l (planeTransition e z w c d x)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
theorem secondPullback_eq_zero {χ : CoordinatePlane → ℝ} (f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ) (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (i j : Fin 2) {x : CoordinatePlane} (hx : x ∉ tsupport χ) :
    secondPullback e z w c d χ f g h i j x = 0 := by
  have hx' : x ∉ tsupport (fun y ↦ fderiv ℝ χ y (coordinateAxis i)) :=
    fun H ↦ hx (tsupport_fderiv_apply_subset ℝ (coordinateAxis i) H)
  simp [secondPullback, fderiv_of_notMem_tsupport ℝ hx, fderiv_of_notMem_tsupport ℝ hx',
    image_eq_zero_of_notMem_tsupport hx]

include hz in
private theorem withinPartial_firstPullback_smooth
    {χ f : CoordinatePlane → ℝ} (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f)
    (i j : Fin 2) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane)
    (hxU : x ∈ planeOverlap e z c d) :
    withinPartial (firstPullback e z w c d χ f (fun k y ↦ fderiv ℝ f y (coordinateAxis k)) i) j x =
      secondPullback e z w c d χ f (fun k y ↦ fderiv ℝ f y (coordinateAxis k))
        (fun k l y ↦ fderiv ℝ (fun a ↦ fderiv ℝ f a (coordinateAxis k)) y (coordinateAxis l)) i j x := by
  have hτc := contDiffWithinAt_planeTransition e z w c d hz hxU
  have hτ := (hτc.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hD : ContDiffWithinAt ℝ 1
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane) upperHalfPlane x :=
    hτc.fderivWithin_right uniqueDiffOn_upper (by norm_num) hx
  have hDi := (hD.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.clm_apply
    (hasFDerivWithinAt_const (coordinateAxis i) x upperHalfPlane)
  have hJ := fun k ↦ (hasFDerivAt_apply k _).comp_hasFDerivWithinAt x hDi
  have hχd : HasFDerivWithinAt χ (fderiv ℝ χ x) upperHalfPlane x :=
    ((hχ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).hasFDerivWithinAt
  have hχi : ContDiff ℝ 1 (fun y ↦ fderiv ℝ χ y (coordinateAxis i)) :=
    (hχ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hfi := fun k ↦ (show ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y (coordinateAxis k)) from
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const)
  have hfc := ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasFDerivWithinAt x hτ
  have hgc := fun k ↦ (((hfi k).differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasFDerivWithinAt x hτ
  have hp := (((hχi.differentiable one_ne_zero).differentiableAt.hasFDerivAt.hasFDerivWithinAt).mul hfc).add
    (HasFDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ (hχd.mul (hJ k)).mul (hgc k))
  have H := congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis j))
    (hp.fderivWithin (uniqueDiffOn_upper x hx))
  change withinPartial (firstPullback e z w c d χ f (fun k y ↦ fderiv ℝ f y (coordinateAxis k)) i) j x = _ at H
  rw [H]
  simp only [secondPullback, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.proj_apply,
    zero_apply, Pi.mul_apply, Function.comp_apply, map_zero, smul_eq_mul, zero_add,
    Fin.sum_univ_two]
  rw [linear_apply_coordinates (fderiv ℝ f (planeTransition e z w c d x))
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis j)),
    linear_apply_coordinates (fderiv ℝ (fun a ↦ fderiv ℝ f a (coordinateAxis 0))
      (planeTransition e z w c d x))
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis j)),
    linear_apply_coordinates (fderiv ℝ (fun a ↦ fderiv ℝ f a (coordinateAxis 1))
      (planeTransition e z w c d x))
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis j))]
  simp only [Fin.sum_univ_two]
  ring

include hz in
/-- Both ordered within derivatives satisfy the full physical Hessian law
on the closed half-plane, without an ambient chart extension hypothesis. -/
theorem withinSecond_eq_secondPullback
    {χ f : CoordinatePlane → ℝ} (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    (i j : Fin 2) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    withinPartial (withinPartial (localizedPullback e z w c d χ f) i) j x =
      secondPullback e z w c d χ f (fun k y ↦ fderiv ℝ f y (coordinateAxis k))
        (fun k l y ↦ fderiv ℝ (fun a ↦ fderiv ℝ f a (coordinateAxis k)) y (coordinateAxis l)) i j x := by
  by_cases hs : x ∈ tsupport χ
  · have he : EqOn (withinPartial (localizedPullback e z w c d χ f) i)
        (firstPullback e z w c d χ f (fun k y ↦ fderiv ℝ f y (coordinateAxis k)) i) upperHalfPlane :=
      fun y hy ↦ withinPartial_eq_firstPullback e z w c d hz hχ hf hχU i hy
    change (fderivWithin ℝ _ upperHalfPlane x) (coordinateAxis j) = _
    rw [fderivWithin_congr' he hx]
    exact withinPartial_firstPullback_smooth e z w c d hz hχ hf i j hx (hχU ⟨hs, hx⟩)
  · have he : withinPartial (localizedPullback e z w c d χ f) i =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have hn := (isClosed_tsupport χ).isOpen_compl.mem_nhds hs
      filter_upwards [hn] with y hy
      have hzero : localizedPullback e z w c d χ f =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with a ha
        simp only [localizedPullback, ha, Pi.zero_apply, zero_mul]
      simp only [withinPartial, hzero.fderivWithin_eq_of_nhds, fderivWithin_const_apply, zero_apply]
    rw [secondPullback_eq_zero e z w c d f _ _ i j hs]
    simp only [withinPartial, he.fderivWithin_eq_of_nhds, fderivWithin_const_apply, zero_apply]


private theorem two_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Fin 2 → α → ℝ} (hf : ∀ k, MemLp (f k) 2 μ) : MemLp (fun x ↦ ∑ k, f k x) 2 μ := by
  exact memLp_finsetSum Finset.univ (fun k _ ↦ hf k)

private theorem two_convergence {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → Fin 2 → α → ℝ} {f : Fin 2 → α → ℝ}
    (hs : ∀ n k, MemLp (s n k) 2 μ) (hf : ∀ k, MemLp (f k) 2 μ)
    (h : ∀ k, Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n k x - f k x) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ (∑ k, s n k x) - ∑ k, f k x) 2 μ).toReal)
      atTop (𝓝 0) := by
  simpa only [Fin.sum_univ_two] using add_convergence (fun n ↦ hs n 0) (fun n ↦ hs n 1)
    (hf 0) (hf 1) (h 0) (h 1)

private def secondValueCoefficient (χ : CoordinatePlane → ℝ) (i j : Fin 2) (x : CoordinatePlane) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ χ y (coordinateAxis i)) x (coordinateAxis j)

private def secondFirstCoefficient (χ : CoordinatePlane → ℝ) (i j k : Fin 2) (x : CoordinatePlane) : ℝ :=
  fderiv ℝ χ x (coordinateAxis i) *
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis j)) k +
    fderiv ℝ χ x (coordinateAxis j) *
      (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis i)) k +
    χ x * (fderivWithin ℝ (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane) upperHalfPlane x
      (coordinateAxis j) (coordinateAxis i)) k

private def secondSecondCoefficient (χ : CoordinatePlane → ℝ) (i j k l : Fin 2) (x : CoordinatePlane) : ℝ :=
  χ x * (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis i)) k *
    (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x (coordinateAxis j)) l

include hz hKU in
private theorem continuous_second_coefficients {χ : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (i j : Fin 2) :
    ContinuousOn (secondValueCoefficient χ i j) K ∧
      (∀ k, ContinuousOn (secondFirstCoefficient e z w c d χ i j k) K) ∧
      ∀ k l, ContinuousOn (secondSecondCoefficient e z w c d χ i j k l) K := by
  have hχi : ContDiff ℝ 1 (fun y ↦ fderiv ℝ χ y (coordinateAxis i)) :=
    (hχ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hc := fun k ↦ ((hχ.continuous_fderiv (by norm_num)).clm_apply
    (continuous_const (y := coordinateAxis k))).continuousOn (s := K)
  have hJ := fun a k ↦ (continuous_apply k).comp_continuousOn
    (((continuousOn_firstDerivative e z w c d hz).mono hKU).clm_apply
      (continuousOn_const (c := coordinateAxis a)))
  have hS := fun k ↦ (continuous_apply k).comp_continuousOn
    ((((continuousOn_secondDerivative e z w c d hz).mono hKU).clm_apply
      (continuousOn_const (c := coordinateAxis j))).clm_apply
        (continuousOn_const (c := coordinateAxis i)))
  exact ⟨((hχi.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn,
    fun k ↦ ((hc i).mul (hJ j k)).add ((hc j).mul (hJ i k)) |>.add (hχ.continuous.continuousOn.mul (hS k)),
    fun k l ↦ (hχ.continuous.continuousOn.mul (hJ i k)).mul (hJ j l)⟩

include hz hw hK hKU in
private theorem second_memLp_compact {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict upperHalfPlane))
    (hh : ∀ k l, MemLp (h k l) 2 (volume.restrict upperHalfPlane)) (i j : Fin 2) :
    MemLp (secondPullback e z w c d χ f g h i j) 2 (volume.restrict K) := by
  obtain ⟨hc0, hc1, hc2⟩ := continuous_second_coefficients e z w c d hz hKU hχ i j
  have h0 := weighted_memLp e z w c d hz hw hK hKU _ hc0 hf
  have h1 := two_memLp fun k ↦ weighted_memLp e z w c d hz hw hK hKU _ (hc1 k) (hg k)
  have h2 := two_memLp fun k ↦ two_memLp fun l ↦
    weighted_memLp e z w c d hz hw hK hKU _ (hc2 k l) (hh k l)
  exact (h0.add h1).add h2

include hz hw in
/-- All four ordered second pullback slots belong to the same upper
half-plane L² space as the source approximation. -/
theorem secondPullback_memLp {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict upperHalfPlane))
    (hh : ∀ k l, MemLp (h k l) 2 (volume.restrict upperHalfPlane)) (i j : Fin 2) :
    MemLp (secondPullback e z w c d χ f g h i j) 2 (volume.restrict upperHalfPlane) := by
  have hK : IsCompact (tsupport χ ∩ upperHalfPlane) := hχc.inter_right isClosed_upper
  apply memLp_of_zero_outside hK.measurableSet inter_subset_right
    (fun x hx hs ↦ secondPullback_eq_zero e z w c d f g h i j (fun hxt ↦ hs ⟨hxt, hx⟩))
  exact second_memLp_compact e z w c d hz hw hK hχU hχ hf hg hh i j

include hz hw in
/-- L² convergence of the seven source components gives convergence of
all four genuine ordered second pullback expressions. -/
theorem secondPullback_tendsto {χ : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {s : ℕ → CoordinatePlane → ℝ} {r : ℕ → Fin 2 → CoordinatePlane → ℝ}
    {q : ℕ → Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (hs : ∀ n, MemLp (s n) 2 (volume.restrict upperHalfPlane))
    (hr : ∀ n k, MemLp (r n k) 2 (volume.restrict upperHalfPlane))
    (hq : ∀ n k l, MemLp (q n k l) 2 (volume.restrict upperHalfPlane))
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict upperHalfPlane))
    (hh : ∀ k l, MemLp (h k l) 2 (volume.restrict upperHalfPlane))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : ∀ k, Tendsto (fun n ↦ (eLpNorm (fun x ↦ r n k x - g k x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hdd : ∀ k l, Tendsto (fun n ↦ (eLpNorm (fun x ↦ q n k l x - h k l x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) (i j : Fin 2) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ secondPullback e z w c d χ (s n) (r n) (q n) i j x -
      secondPullback e z w c d χ f g h i j x) 2 (volume.restrict upperHalfPlane)).toReal)
        atTop (𝓝 0) := by
  let K : Set CoordinatePlane := tsupport χ ∩ upperHalfPlane
  have hK : IsCompact K := hχc.inter_right isClosed_upper
  obtain ⟨hc0, hc1, hc2⟩ := continuous_second_coefficients e z w c d hz hχU hχ i j
  have hm0 := fun n ↦ weighted_memLp e z w c d hz hw hK hχU _ hc0 (hs n)
  have hm1 := fun n k ↦ weighted_memLp e z w c d hz hw hK hχU _ (hc1 k) (hr n k)
  have hm2 := fun n k l ↦ weighted_memLp e z w c d hz hw hK hχU _ (hc2 k l) (hq n k l)
  have hf0 := weighted_memLp e z w c d hz hw hK hχU _ hc0 hf
  have hf1 := fun k ↦ weighted_memLp e z w c d hz hw hK hχU _ (hc1 k) (hg k)
  have hf2 := fun k l ↦ weighted_memLp e z w c d hz hw hK hχU _ (hc2 k l) (hh k l)
  have H0 := weighted_pullback_tendsto e z w c d hz hw hK hχU _ hc0 hs hf hv
  have H1 := two_convergence hm1 hf1 fun k ↦ weighted_pullback_tendsto e z w c d hz hw hK hχU _
    (hc1 k) (fun n ↦ hr n k) (hg k) (hd k)
  have H2 := two_convergence (fun n k ↦ two_memLp (hm2 n k)) (fun k ↦ two_memLp (hf2 k))
    fun k ↦ two_convergence (fun n l ↦ hm2 n k l) (hf2 k) fun l ↦
      weighted_pullback_tendsto e z w c d hz hw hK hχU _ (hc2 k l)
        (fun n ↦ hq n k l) (hh k l) (hdd k l)
  have H := add_convergence (fun n ↦ (hm0 n).add (two_memLp (hm1 n)))
    (fun n ↦ two_memLp fun k ↦ two_memLp (hm2 n k)) (hf0.add (two_memLp hf1))
    (two_memLp fun k ↦ two_memLp (hf2 k))
    (add_convergence hm0 (fun n ↦ two_memLp (hm1 n)) hf0 (two_memLp hf1) H0 H1) H2
  change Tendsto (fun n ↦ (eLpNorm (fun x ↦ secondPullback e z w c d χ (s n) (r n) (q n) i j x -
    secondPullback e z w c d χ f g h i j x) 2 (volume.restrict K)).toReal) atTop (𝓝 0) at H
  refine H.congr fun n ↦ congrArg ENNReal.toReal ?_
  symm
  apply norm_eq_restrict hK.measurableSet inter_subset_right
  intro x hx hs
  have hxt : x ∉ tsupport χ := fun hxt ↦ hs ⟨hxt, hx⟩
  rw [secondPullback_eq_zero e z w c d (s n) (r n) (q n) i j hxt,
    secondPullback_eq_zero e z w c d f g h i j hxt, sub_self]

include hz hw in
/-- The same actual smooth interior approximation converges in every
ordered second within derivative after localization and physical chart change. -/
theorem interiorApprox_second_tendsto {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) (i j : Fin 2) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial
      (withinPartial (localizedPullback e z w c d χ (A.seq n)) i) j x -
        secondPullback e z w c d χ f g h i j x) 2 (volume.restrict upperHalfPlane)).toReal)
          atTop (𝓝 0) := by
  have hs := fun n ↦ memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
    (A.seq_contDiff n).continuous.continuousOn (A.seq_hasCompactSupport n) 2
  have hr := fun n k ↦ memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
    (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis k)).continuous.continuousOn
    ((A.seq_hasCompactSupport n).fderiv_apply ℝ (coordinateAxis k)) 2
  have hq := fun n k l ↦ memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
    (EuclideanClosable.contDiff_fderiv_apply
      (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis k))
        (coordinateAxis l)).continuous.continuousOn
    (((A.seq_hasCompactSupport n).fderiv_apply ℝ (coordinateAxis k)).fderiv_apply ℝ (coordinateAxis l)) 2
  have H := secondPullback_tendsto e z w c d hz hw hχ hχc hχU hs hr hq A.value_memLp A.first_memLp
    A.second_memLp A.tendsto_value A.tendsto_first A.tendsto_second i j
  refine H.congr fun n ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  rw [withinSecond_eq_secondPullback e z w c d hz hχ ((A.seq_contDiff n).of_le (by norm_num)) hχU i j hx]


include hz hw in
/-- At any physical boundary overlap point, geometry chooses one cutoff
before the weak input and its approximation. The literal pullbacks are C²
within the half-plane and converge there in all seven interior components. -/
theorem exists_boundary_pullback_convergence {t : ℝ}
    (ht : t ∈ FullChartBoundaryTransition.overlap e z c d) :
    ∃ χ : CoordinatePlane → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      χ =ᶠ[𝓝 (boundaryPoint t)] 1 ∧
      tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d ∧
      ∀ (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
        (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (A : InteriorApprox f g h),
        (∀ n, ContDiffOn ℝ 2 (localizedPullback e z w c d χ (A.seq n)) upperHalfPlane) ∧
        (∀ n, HasCompactSupport (localizedPullback e z w c d χ (A.seq n))) ∧
        Tendsto (fun n ↦ (eLpNorm (fun x ↦ localizedPullback e z w c d χ (A.seq n) x -
          localizedPullback e z w c d χ f x) 2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) ∧
        (∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial
          (localizedPullback e z w c d χ (A.seq n)) i x - firstPullback e z w c d χ f g i x) 2
            (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) ∧
        ∀ i j, Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial
          (withinPartial (localizedPullback e z w c d χ (A.seq n)) i) j x -
            secondPullback e z w c d χ f g h i j x) 2 (volume.restrict upperHalfPlane)).toReal)
              atTop (𝓝 0) := by
  obtain ⟨χ, hχ, hχc, hχone, hχU⟩ := exists_overlap_cutoff e z c d hz ht
  refine ⟨χ, hχ, hχc, hχone, hχU, ?_⟩
  intro f g h A
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  refine ⟨fun n ↦ contDiffOn_localizedPullback e z w c d hz hχ2
      ((A.seq_contDiff n).of_le (by norm_num)) hχU,
    fun n ↦ hasCompactSupport_localizedPullback e z w c d hχc (A.seq n), ?_,
    interiorApprox_first_tendsto e z w c d hz hw hχ2 hχc hχU A,
    interiorApprox_second_tendsto e z w c d hz hw hχ2 hχc hχU A⟩
  exact localizedPullback_tendsto e z w c d hz hw hχ.continuous hχc hχU
    (fun n ↦ memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
      (A.seq_contDiff n).continuous.continuousOn (A.seq_hasCompactSupport n) 2)
    A.value_memLp A.tendsto_value

/-- info: 'SteklovLean.FullChartPlanePullbackJet.firstPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstPullback

/-- info: 'SteklovLean.FullChartPlanePullbackJet.firstPullback_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstPullback_eq_zero

/-- info: 'SteklovLean.FullChartPlanePullbackJet.withinPartial_eq_firstPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withinPartial_eq_firstPullback

/-- info: 'SteklovLean.FullChartPlanePullbackJet.firstPullback_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstPullback_memLp

/-- info: 'SteklovLean.FullChartPlanePullbackJet.firstPullback_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstPullback_tendsto

/-- info: 'SteklovLean.FullChartPlanePullbackJet.interiorApprox_first_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interiorApprox_first_tendsto

/-- info: 'SteklovLean.FullChartPlanePullbackJet.secondPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms secondPullback

/-- info: 'SteklovLean.FullChartPlanePullbackJet.secondPullback_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms secondPullback_eq_zero

/-- info: 'SteklovLean.FullChartPlanePullbackJet.withinSecond_eq_secondPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withinSecond_eq_secondPullback

/-- info: 'SteklovLean.FullChartPlanePullbackJet.secondPullback_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms secondPullback_memLp

/-- info: 'SteklovLean.FullChartPlanePullbackJet.secondPullback_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms secondPullback_tendsto

/-- info: 'SteklovLean.FullChartPlanePullbackJet.interiorApprox_second_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interiorApprox_second_tendsto

/-- info: 'SteklovLean.FullChartPlanePullbackJet.exists_boundary_pullback_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_pullback_convergence

end SteklovLean.FullChartPlanePullbackJet
