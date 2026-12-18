module

public import SteklovLean.FullChartBoundaryTransitionLimits
public import SteklovLean.FullChartPlanePullbackWeak

@[expose] public section

/-!
# Actual boundary readings of the transformed weak jet

The bounded physical parameter pullback carries the original smooth
boundary limits to the literal scalar and covector expressions. Uniqueness
of L² limits identifies these with the actual transformed weak traces.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryPullbackTrace

open FullChartBoundaryTransition FullChartBoundaryTransitionLimits FullChartBoundaryPullbackApprox
open FullChartPlaneTransitionBounds FullChartPlanePullbackWeak HalfSpaceW22Extension
open HalfSpaceW22SeamClosure HalfSpaceWithinGreen HalfSpaceInwardMollifier HalfSpaceBoundaryLimits

private theorem tendsto_toLp_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f : α → ℝ} (hs : ∀ n, MemLp (s n) 2 μ) (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 (hf.toLp f)) ↔
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

private theorem ae_eq_of_limits {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f g : α → ℝ} (hs : ∀ n, MemLp (s n) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h1 : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - g x) 2 μ).toReal) atTop (𝓝 0)) :
    f =ᵐ[μ] g :=
  (MemLp.toLp_eq_toLp_iff hf hg).mp (tendsto_nhds_unique
    ((tendsto_toLp_iff hs hf).mpr h1) ((tendsto_toLp_iff hs hg).mpr h2))

private theorem restrict_convergence {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f : α → ℝ} (hs : ∀ n, MemLp (s n) 2 μ) (hf : MemLp f 2 μ)
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0)) (K : Set α) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 (μ.restrict K)).toReal) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ h
  intro n
  exact ENNReal.toReal_mono ((hs n).sub hf).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)

private theorem add_convergence {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : ℕ → α → ℝ} {f g : α → ℝ}
    (hs : ∀ n, MemLp (s n) 2 μ) (ht : ∀ n, MemLp (t n) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h1 : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ (eLpNorm (fun x ↦ t n x - g x) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x + t n x - (f x + g x)) 2 μ).toReal) atTop (𝓝 0) := by
  apply (tendsto_toLp_iff (fun n ↦ (hs n).add (ht n)) (hf.add hg)).mp
  simpa only [← MemLp.toLp_add] using ((tendsto_toLp_iff hs hf).mpr h1).add
    ((tendsto_toLp_iff ht hg).mpr h2)

private theorem linear_apply_coordinates (L : CoordinatePlane →L[ℝ] ℝ) (v : CoordinatePlane) :
    L v = ∑ k, v k * L (coordinateAxis k) := by
  have hv : v = ∑ k, v k • coordinateAxis k := by
    ext i
    simp [coordinateAxis_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)

/-- The literal scalar boundary pullback by the physical parameter change. -/
def valueReading (χ : CoordinatePlane → ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  χ (boundaryPoint t) * b (transition e z w c d t)

/-- The boundary covector law uses the full two-dimensional chart
Jacobian and includes the derivative of the spatial cutoff. -/
def firstReading (χ : CoordinatePlane → ℝ) (b : ℝ → ℝ) (a : Fin 2 → ℝ → ℝ)
    (i : Fin 2) (t : ℝ) : ℝ :=
  fderiv ℝ χ (boundaryPoint t) (coordinateAxis i) * b (transition e z w c d t) +
    ∑ k, (χ (boundaryPoint t) * (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane
      (boundaryPoint t) (coordinateAxis i)) k) * a k (transition e z w c d t)

variable (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ overlap e z c d)

include hz hw in
private theorem valueReading_smooth {χ : CoordinatePlane → ℝ} (f : CoordinatePlane → ℝ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d) (t : ℝ) :
    localizedPullback e z w c d χ f (boundaryPoint t) =
      valueReading e z w c d χ (fun s ↦ f (boundaryPoint s)) t :=
  localizedPullback_boundary e z w c d hz hw f hχU t

include hz hw in
private theorem firstReading_smooth {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d) (i : Fin 2) (t : ℝ) :
    withinPartial (localizedPullback e z w c d χ f) i (boundaryPoint t) =
      firstReading e z w c d χ (fun s ↦ f (boundaryPoint s))
        (fun k s ↦ fderiv ℝ f (boundaryPoint s) (coordinateAxis k)) i t := by
  rw [withinPartial_localizedPullback_boundary e z w c d hz hw hχ hf hχU i t]
  unfold boundaryFirst
  rw [linear_apply_coordinates (fderiv ℝ f (boundaryPoint (transition e z w c d t)))
    (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint t) (coordinateAxis i))]
  simp only [firstReading, Finset.mul_sum, mul_assoc]

include hz hKU in
private theorem continuous_first_coefficients {χ : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (i : Fin 2) :
    ContinuousOn (fun t ↦ fderiv ℝ χ (boundaryPoint t) (coordinateAxis i)) K ∧
      ∀ k, ContinuousOn (fun t ↦ χ (boundaryPoint t) *
        (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint t) (coordinateAxis i)) k) K := by
  have hb := HalfSpaceWeakTraceOperator.continuous_boundaryPoint
  have hD := (continuousOn_firstDerivative e z w c d hz).comp hb.continuousOn
    (fun t ht ↦ (boundary_mem_planeOverlap_iff e z c d t).mpr (hKU ht))
  exact ⟨((hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp hb |>.continuousOn,
    fun k ↦ (hχ.continuous.comp hb).continuousOn.mul
      ((continuous_apply k).comp_continuousOn (hD.clm_apply continuousOn_const))⟩

include hz hw hK hKU in
/-- The transformed value trace is exactly the physical pullback of the
original value trace on each compact boundary overlap. -/
theorem valueTrace_pullback_ae_on {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) :
    valueTrace (pullbackInteriorApprox e z w c d hz hw hχ hχc hχU A) =ᵐ[volume.restrict K]
      valueReading e z w c d χ (valueTrace A) := by
  let B := pullbackInteriorApprox e z w c d hz hw hχ hχc hχU A
  have hP := fun n ↦ contDiffOn_localizedPullback e z w c d hz hχ
    ((A.seq_contDiff n).of_le (by norm_num)) hχU
  have hs := fun n ↦ memLp_boundary (hP n).continuousOn
    (hasCompactSupport_localizedPullback e z w c d hχc (A.seq n)) 2
  have hb := (exists_valueTrace B).choose_spec.1
  have hc := (continuous_boundary hχ.continuous.continuousOn).continuousOn (s := K)
  have hsrc := fun n ↦ memLp_boundary (A.seq_contDiff n).continuous.continuousOn (A.seq_hasCompactSupport n) 2
  have ha := (exists_valueTrace A).choose_spec.1
  have hm := weighted_pullback_memLp e z w c d hz hw hK hKU _ hc ha
  have H := weighted_pullback_tendsto e z w c d hz hw hK hKU _ hc hsrc ha
    (exists_valueTrace A).choose_spec.2
  apply ae_eq_of_limits (fun n ↦ (hs n).restrict K) (hb.restrict K) hm
    (restrict_convergence hs hb (pullback_valueTrace_limit e z w c d hz hw hχ hχc hχU A) K)
  refine H.congr fun n ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  exact .of_forall fun t ↦ congrArg (fun u ↦ u - valueReading e z w c d χ (valueTrace A) t)
    (valueReading_smooth e z w c d hz hw (A.seq n) hχU t).symm

include hz hw hK hKU in
/-- Both first traces satisfy the actual covector pullback law, derived
from the source boundary limits and the real compact parameter pullback. -/
theorem firstTrace_pullback_ae_on {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) (i : Fin 2) :
    firstTrace (pullbackInteriorApprox e z w c d hz hw hχ hχc hχU A) i =ᵐ[volume.restrict K]
      firstReading e z w c d χ (valueTrace A) (firstTrace A) i := by
  let B := pullbackInteriorApprox e z w c d hz hw hχ hχc hχU A
  obtain ⟨hc0, hc1⟩ := continuous_first_coefficients e z w c d hz hKU hχ i
  have hs := fun n ↦ memLp_boundary (A.seq_contDiff n).continuous.continuousOn (A.seq_hasCompactSupport n) 2
  have hr := fun n k ↦ memLp_boundary
    (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis k)).continuous.continuousOn
    ((A.seq_hasCompactSupport n).fderiv_apply ℝ (coordinateAxis k)) 2
  have hb := (exists_valueTrace A).choose_spec.1
  have ha := fun k ↦ (exists_firstTrace A k).choose_spec.1
  have hm0 := fun n ↦ weighted_pullback_memLp e z w c d hz hw hK hKU _ hc0 (hs n)
  have hm1 := fun n k ↦ weighted_pullback_memLp e z w c d hz hw hK hKU _ (hc1 k) (hr n k)
  have hf0 := weighted_pullback_memLp e z w c d hz hw hK hKU _ hc0 hb
  have hf1 := fun k ↦ weighted_pullback_memLp e z w c d hz hw hK hKU _ (hc1 k) (ha k)
  have H0 := weighted_pullback_tendsto e z w c d hz hw hK hKU _ hc0 hs hb (exists_valueTrace A).choose_spec.2
  have H1 := fun k ↦ weighted_pullback_tendsto e z w c d hz hw hK hKU _ (hc1 k) (fun n ↦ hr n k)
    (ha k) (exists_firstTrace A k).choose_spec.2
  have H := add_convergence hm0 (fun n ↦ (hm1 n 0).add (hm1 n 1)) hf0 ((hf1 0).add (hf1 1)) H0
    (add_convergence (fun n ↦ hm1 n 0) (fun n ↦ hm1 n 1) (hf1 0) (hf1 1) (H1 0) (H1 1))
  have hm : MemLp (firstReading e z w c d χ (valueTrace A) (firstTrace A) i) 2 (volume.restrict K) := by
    convert hf0.add ((hf1 0).add (hf1 1)) using 1
    ext t
    simp only [firstReading, Fin.sum_univ_two, Pi.add_apply, valueTrace, firstTrace]
  have H' : Tendsto (fun n ↦ (eLpNorm (fun t ↦ firstReading e z w c d χ
      (fun s ↦ A.seq n (boundaryPoint s))
      (fun k s ↦ fderiv ℝ (A.seq n) (boundaryPoint s) (coordinateAxis k)) i t -
      firstReading e z w c d χ (valueTrace A) (firstTrace A) i t) 2 (volume.restrict K)).toReal)
        atTop (𝓝 0) := by
    simpa only [firstReading, Fin.sum_univ_two, Pi.add_apply, valueTrace, firstTrace] using H
  have hP := fun n ↦ contDiffOn_localizedPullback e z w c d hz hχ
    ((A.seq_contDiff n).of_le (by norm_num)) hχU
  have hPb := fun n ↦ memLp_boundary (continuousOn_withinPartial ((hP n).of_le (by norm_num)) i)
    (hasCompactSupport_withinPartial (hasCompactSupport_localizedPullback e z w c d hχc (A.seq n)) i) 2
  have hBb := (exists_firstTrace B i).choose_spec.1
  apply ae_eq_of_limits (fun n ↦ (hPb n).restrict K) (hBb.restrict K) hm
    (restrict_convergence hPb hBb (pullback_firstTrace_limit e z w c d hz hw hχ hχc hχU A i) K)
  refine H'.congr fun n ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  exact .of_forall fun t ↦ congrArg (fun u ↦ u - firstReading e z w c d χ (valueTrace A) (firstTrace A) i t)
    (firstReading_smooth e z w c d hz hw hχ ((A.seq_contDiff n).of_le (by norm_num)) hχU i t).symm

/-- info: 'SteklovLean.FullChartBoundaryPullbackTrace.valueReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueReading

/-- info: 'SteklovLean.FullChartBoundaryPullbackTrace.firstReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstReading

/-- info: 'SteklovLean.FullChartBoundaryPullbackTrace.valueTrace_pullback_ae_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace_pullback_ae_on

/-- info: 'SteklovLean.FullChartBoundaryPullbackTrace.firstTrace_pullback_ae_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace_pullback_ae_on

end SteklovLean.FullChartBoundaryPullbackTrace
