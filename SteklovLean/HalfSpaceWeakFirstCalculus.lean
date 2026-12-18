module

public import SteklovLean.HalfSpaceWeakFirstGreen
public import SteklovLean.HalfSpaceWithinApprox
public import SteklovLean.WeakDerivativeLimits

@[expose] public section

/-! # Locality and within-smooth limits for the first weak trace
Only first-order data are used. Weak identities follow from the actual first
approximation, so local scalar equality suffices for equality of traces.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal
namespace SteklovLean.HalfSpaceWeakFirstCalculus
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstApprox
open HalfSpaceWeakFirstTrace HalfSpaceWeakFirstGreen HalfSpaceWithinGreen
open HalfSpaceWithinApprox WeakDeriv WeakDerivativeLimits

/-- Upper-half-plane L² convergence implies compact-local interior convergence. -/
theorem local_convergence {s : ℕ → CoordinatePlane → ℝ} {f : CoordinatePlane → ℝ}
    (hs : ∀ n, MemLp (s n) 2 (volume.restrict upperHalfPlane))
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    TendstoLocallyL2 volume openUpperHalfPlane s f := by
  intro K _ hKU
  apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ h
  intro n
  exact ENNReal.toReal_mono ((hs n).sub hf).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono (hKU.trans open_upper_subset) (le_refl volume)))

private theorem local_memLp {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane)) {K : Set CoordinatePlane}
    (hK : K ⊆ openUpperHalfPlane) : MemLp f 2 (volume.restrict K) :=
  hf.mono_measure (Measure.restrict_mono (hK.trans open_upper_subset) (le_refl volume))

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}

/-- The first approximation itself certifies the actual interior weak identities. -/
theorem weakLine_of_approx (A : Approx f g) (i : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2 volume f (g i) (coordinateAxis i) openUpperHalfPlane := by
  apply weakLine_of_tendstoLocallyL2 volume
    (fun n ↦ ⟨(hasWeakLineDerivAt_of_differentiable (coordinateAxis i)
      ((A.seq_contDiff n).differentiable (by simp))
      (A.seq_contDiff n).continuous
      (((A.seq_contDiff n).continuous_fderiv (by simp)).clm_apply continuous_const)).toOn,
      fun K _ hKU ↦ ⟨local_memLp (A.seq_value_memLp n) hKU,
        local_memLp (A.seq_first_memLp n i) hKU⟩⟩)
    (fun K _ hKU ↦ ⟨local_memLp A.value_memLp hKU, local_memLp (A.first_memLp i) hKU⟩)
  · exact local_convergence A.seq_value_memLp A.value_memLp A.tendsto_value
  · exact local_convergence (fun n ↦ A.seq_first_memLp n i) (A.first_memLp i) (A.tendsto_first i)

/-- Local scalar equality determines the weak normal derivative and hence the trace. -/
theorem trace_locality_of_value {F : CoordinatePlane → ℝ} {G : Fin 2 → CoordinatePlane → ℝ}
    (A : Approx f g) (B : Approx F G) {U : Set CoordinatePlane} (hU : IsOpen U)
    (hv : ∀ᵐ x ∂volume, x ∈ U ∩ openUpperHalfPlane → f x = F x) :
    ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ U → trace A t = trace B t := by
  have H := (weakLine_of_approx A 0).restrict (show U ∩ openUpperHalfPlane ⊆ openUpperHalfPlane from inter_subset_right)
  have H' := (weakLine_of_approx B 0).restrict (show U ∩ openUpperHalfPlane ⊆ openUpperHalfPlane from inter_subset_right)
  have hd := (H.congr_ae_on hv (.of_forall fun _ _ ↦ rfl)).unique_on (hU.inter isOpen_upper) H'
  have hup : ∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  apply trace_locality A B hU
  · filter_upwards [ae_restrict_of_ae hv, hup] with q hq hqu hqU
    exact hq ⟨hqU, hqu⟩
  · filter_upwards [ae_restrict_of_ae hd, hup] with q hq hqu hqU
    exact hq ⟨hqU, hqu⟩

/-- A C¹ function smooth only within the closed half-plane has a constructed
first-only approximation. No extension or second derivative is supplied. -/
def withinApprox (hf : ContDiffOn ℝ 1 f upperHalfPlane) (hfc : HasCompactSupport f) :
    Approx f (withinPartial f) := by
  apply approx (memLp_restrict_of_continuousOn (μ := volume) isClosed_upper hf.continuousOn hfc 2)
    (fun i ↦ memLp_withinPartial hf hfc i 2) (weak_withinPartial hf)
  refine HasCompactSupport.intro hfc ?_
  intro x hx
  by_cases hxu : x ∈ upperHalfPlane
  · rw [indicator_of_mem hxu]
    exact image_eq_zero_of_notMem_tsupport hx
  · exact indicator_of_notMem hxu _

/-- The constructed first trace reads the literal within-C¹ boundary value. -/
theorem trace_withinApprox (hf : ContDiffOn ℝ 1 f upperHalfPlane) (hfc : HasCompactSupport f) :
    trace (withinApprox hf hfc) =ᵐ[volume] fun t ↦ f (boundaryPoint t) :=
  trace_eq_boundary (withinApprox hf hfc) hf hfc .rfl .rfl

private theorem tendsto_toLp_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f : α → ℝ} (hs : ∀ n, MemLp (s n) 2 μ) (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 (hf.toLp f)) ↔
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

/-- Actual first traces are continuous in the value/normal energy pair. -/
theorem trace_tendsto {F : ℕ → CoordinatePlane → ℝ} {G : ℕ → Fin 2 → CoordinatePlane → ℝ}
    (A : Approx f g) (B : ∀ n, Approx (F n) (G n))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ F n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ G n 0 x - g 0 x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ trace (B n)) atTop (𝓝 (trace A)) := by
  have hv' := (tendsto_toLp_iff (fun n ↦ (B n).value_memLp) A.value_memLp).mpr hv
  have hd' := (tendsto_toLp_iff (fun n ↦ (B n).first_memLp 0) (A.first_memLp 0)).mpr hd
  have hp : Tendsto (fun n ↦ (⟨((B n).value_memLp.toLp (F n),
      ((B n).first_memLp 0).toLp (G n 0)), valuePair_mem (B n)⟩ : HalfSpaceL2TraceClosure.energyClosure))
      atTop (𝓝 ⟨(A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0)), valuePair_mem A⟩) :=
    tendsto_subtype_rng.mpr (hv'.prodMk_nhds hd')
  exact HalfSpaceL2TraceClosure.closureTrace.continuous.continuousAt.tendsto.comp hp

/-- Literal boundary values of C¹-within approximants converge from only
value and normal-derivative L² convergence. -/
theorem literal_trace_tendsto {F : ℕ → CoordinatePlane → ℝ} (A : Approx f g)
    (hF : ∀ n, ContDiffOn ℝ 1 (F n) upperHalfPlane) (hFc : ∀ n, HasCompactSupport (F n))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ F n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (F n) 0 x - g 0 x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦ F n (boundaryPoint t) - trace A t) 2 volume).toReal)
      atTop (𝓝 0) := by
  have ht := trace_tendsto A (fun n ↦ withinApprox (hF n) (hFc n)) hv hd
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht
  refine ht.congr fun n ↦ ?_
  rw [Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (trace (withinApprox (hF n) (hFc n))) (trace A),
    trace_withinApprox (hF n) (hFc n)] with t hs ht
  exact hs.trans (congrArg (fun a : ℝ ↦ a - trace A t) ht)

end SteklovLean.HalfSpaceWeakFirstCalculus

/-- info: 'SteklovLean.HalfSpaceWeakFirstCalculus.local_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstCalculus.local_convergence

/-- info: 'SteklovLean.HalfSpaceWeakFirstCalculus.weakLine_of_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstCalculus.weakLine_of_approx

/-- info: 'SteklovLean.HalfSpaceWeakFirstCalculus.trace_locality_of_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstCalculus.trace_locality_of_value

/-- info: 'SteklovLean.HalfSpaceWeakFirstCalculus.withinApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstCalculus.withinApprox

/-- info: 'SteklovLean.HalfSpaceWeakFirstCalculus.trace_withinApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstCalculus.trace_withinApprox

/-- info: 'SteklovLean.HalfSpaceWeakFirstCalculus.trace_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstCalculus.trace_tendsto

/-- info: 'SteklovLean.HalfSpaceWeakFirstCalculus.literal_trace_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstCalculus.literal_trace_tendsto
