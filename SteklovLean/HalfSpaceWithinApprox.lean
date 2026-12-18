module

public import SteklovLean.HalfSpaceWithinGreen

@[expose] public section

/-!
# Actual interior and boundary approximation from one-sided C² regularity

A compact function C² on the closed half-plane has a single globally smooth
compact sequence converging to its value, two first and four second within
derivatives. Its three boundary limits are the literal restrictions. The
construction uses zero extension only as L² data for inward mollification;
weak derivatives are required only on the open upper half-plane.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal Topology ContDiff

namespace SteklovLean.HalfSpaceWithinApprox

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits WeakDeriv

theorem isOpen_upper : IsOpen openUpperHalfPlane :=
  isOpen_lt continuous_const (continuous_apply 0)

theorem open_upper_subset : openUpperHalfPlane ⊆ upperHalfPlane :=
  fun x hx ↦ show 0 ≤ x 0 from le_of_lt hx

/-- The first within derivative of a C² function is C¹ on the same closed set. -/
theorem contDiffOn_withinPartial {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) (i : Fin 2) :
    ContDiffOn ℝ 1 (withinPartial f i) upperHalfPlane :=
  (hf.fderivWithin uniqueDiffOn_upper (by norm_num)).clm_apply contDiffOn_const

/-- On the strictly interior test domain, the within derivative is the
genuine weak derivative. The formula imposes no condition across the seam. -/
theorem weak_withinPartial {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 1 f upperHalfPlane) (i : Fin 2) :
    HasWeakLineDerivAtOn volume f (withinPartial f i) (coordinateAxis i)
      openUpperHalfPlane := by
  have he : ∀ x ∈ openUpperHalfPlane,
      withinPartial f i x = fderiv ℝ f x (coordinateAxis i) := by
    intro x hx
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis i))
      (fderivWithin_of_mem_nhds (upper_mem_nhds hx))
  have H := hasWeakLineDerivAtOn_of_differentiableOn (μ := volume) isOpen_upper
    (coordinateAxis i)
    (fun x hx ↦ (hf.differentiableOn one_ne_zero x (open_upper_subset hx)).differentiableAt
      (upper_mem_nhds hx))
    (hf.continuousOn.mono open_upper_subset)
    (((continuousOn_withinPartial hf i).mono open_upper_subset).congr (fun x hx ↦ (he x hx).symm))
  exact H.congr_on (fun _ _ ↦ rfl) (fun x hx ↦ (he x hx).symm)

/-- The second within derivatives form the actual weak second jet. -/
theorem weak_second {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) (i j : Fin 2) :
    HasWeakSecondLineDerivAtOn volume f (withinPartial f i)
      (withinPartial (withinPartial f i) j) (coordinateAxis i) (coordinateAxis j)
      openUpperHalfPlane :=
  ⟨weak_withinPartial (hf.of_le (by norm_num)) i,
    weak_withinPartial (contDiffOn_withinPartial hf i) j⟩

public def zeroUpper (f : CoordinatePlane → ℝ) : CoordinatePlane → ℝ :=
  upperHalfPlane.indicator f

public theorem zeroUpper_eq {f : CoordinatePlane → ℝ} {x : CoordinatePlane}
    (hx : x ∈ upperHalfPlane) : zeroUpper f x = f x := indicator_of_mem hx f

public theorem zeroUpper_memLp {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane)) : MemLp (zeroUpper f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).mpr hf

public theorem zeroUpper_compact {f : CoordinatePlane → ℝ}
    (hfc : HasCompactSupport f) : HasCompactSupport (zeroUpper f) := by
  refine HasCompactSupport.intro hfc ?_
  intro x hx
  by_cases hxu : x ∈ upperHalfPlane
  · rw [zeroUpper_eq hxu, image_eq_zero_of_notMem_tsupport hx]
  · exact indicator_of_notMem hxu f

public theorem norm_sub_zeroUpper (s f : CoordinatePlane → ℝ) :
    eLpNorm (fun x ↦ s x - zeroUpper f x) 2 (volume.restrict upperHalfPlane) =
      eLpNorm (fun x ↦ s x - f x) 2 (volume.restrict upperHalfPlane) := by
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  rw [zeroUpper_eq hx]

/-- A constructed approximation, with all seven interior limits derived
solely from compact support and C² regularity on the closed half-plane. -/
def interiorApprox {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) (hfc : HasCompactSupport f) :
    InteriorApprox f (withinPartial f) (fun i ↦ withinPartial (withinPartial f i)) := by
  have h0 : MemLp f 2 (volume.restrict upperHalfPlane) :=
    memLp_restrict_of_continuousOn isClosed_upper hf.continuousOn hfc 2
  have h1 := fun i ↦ memLp_withinPartial (hf.of_le (by norm_num)) hfc i 2
  have h2 := fun i j ↦ memLp_withinPartial (contDiffOn_withinPartial hf i)
    (hasCompactSupport_withinPartial hfc i) j 2
  have H : ∀ i j, HasWeakSecondLineDerivAtOn volume (zeroUpper f)
      (zeroUpper (withinPartial f i)) (zeroUpper (withinPartial (withinPartial f i) j))
      (coordinateAxis i) (coordinateAxis j) openUpperHalfPlane := by
    intro i j
    refine ⟨(weak_second hf i j).1.congr_on ?_ ?_, (weak_second hf i j).2.congr_on ?_ ?_⟩ <;>
      exact fun x hx ↦ (zeroUpper_eq (open_upper_subset hx)).symm
  let A := HalfSpaceInwardMollifier.interiorApprox (zeroUpper_memLp h0) (zeroUpper_compact hfc)
    (fun i ↦ zeroUpper_memLp (h1 i)) (fun i j ↦ zeroUpper_memLp (h2 i j)) H
  exact {
    seq := A.seq
    seq_contDiff := A.seq_contDiff
    seq_hasCompactSupport := A.seq_hasCompactSupport
    value_memLp := h0
    first_memLp := h1
    second_memLp := h2
    tendsto_value := A.tendsto_value.congr fun n ↦ congrArg ENNReal.toReal
      (norm_sub_zeroUpper (A.seq n) f)
    tendsto_first := fun i ↦ (A.tendsto_first i).congr fun n ↦ congrArg ENNReal.toReal
      (norm_sub_zeroUpper _ _)
    tendsto_second := fun i j ↦ (A.tendsto_second i j).congr fun n ↦ congrArg ENNReal.toReal
      (norm_sub_zeroUpper _ _) }

/-- The constructed value trace is the literal boundary value. -/
theorem valueTrace_interiorApprox {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) (hfc : HasCompactSupport f) :
    valueTrace (interiorApprox hf hfc) =ᵐ[volume] fun t ↦ f (boundaryPoint t) :=
  valueTrace_eq_boundary (interiorApprox hf hfc) (hf.of_le (by norm_num)) hfc
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl

/-- Each constructed first trace is the literal first within derivative. -/
theorem firstTrace_interiorApprox {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) (hfc : HasCompactSupport f) (i : Fin 2) :
    firstTrace (interiorApprox hf hfc) i =ᵐ[volume]
      fun t ↦ withinPartial f i (boundaryPoint t) :=
  firstTrace_eq_boundary (interiorApprox hf hfc) i (contDiffOn_withinPartial hf i)
    (hasCompactSupport_withinPartial hfc i) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl

/-- The actual compact smooth sequence converges to the literal value on the boundary. -/
theorem tendsto_boundary_value {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) (hfc : HasCompactSupport f) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦ (interiorApprox hf hfc).seq n (boundaryPoint t) -
      f (boundaryPoint t)) 2 volume).toReal) atTop (𝓝 0) := by
  refine (exists_valueTrace (interiorApprox hf hfc)).choose_spec.2.congr fun n ↦ ?_
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  exact (valueTrace_interiorApprox hf hfc).mono fun t ht ↦
    congrArg (fun r : ℝ ↦ (interiorApprox hf hfc).seq n (boundaryPoint t) - r) ht

/-- The same sequence converges to both literal first derivatives on the boundary. -/
theorem tendsto_boundary_first {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) (hfc : HasCompactSupport f) (i : Fin 2) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦
      fderiv ℝ ((interiorApprox hf hfc).seq n) (boundaryPoint t) (coordinateAxis i) -
        withinPartial f i (boundaryPoint t)) 2 volume).toReal) atTop (𝓝 0) := by
  refine (exists_firstTrace (interiorApprox hf hfc) i).choose_spec.2.congr fun n ↦ ?_
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  exact (firstTrace_interiorApprox hf hfc i).mono fun t ht ↦
    congrArg (fun r : ℝ ↦
      fderiv ℝ ((interiorApprox hf hfc).seq n) (boundaryPoint t) (coordinateAxis i) - r) ht

/-- info: 'SteklovLean.HalfSpaceWithinApprox.isOpen_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isOpen_upper

/-- info: 'SteklovLean.HalfSpaceWithinApprox.open_upper_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms open_upper_subset

/-- info: 'SteklovLean.HalfSpaceWithinApprox.contDiffOn_withinPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_withinPartial

/-- info: 'SteklovLean.HalfSpaceWithinApprox.weak_withinPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weak_withinPartial

/-- info: 'SteklovLean.HalfSpaceWithinApprox.weak_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weak_second

/-- info: 'SteklovLean.HalfSpaceWithinApprox.interiorApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interiorApprox

/-- info: 'SteklovLean.HalfSpaceWithinApprox.valueTrace_interiorApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace_interiorApprox

/-- info: 'SteklovLean.HalfSpaceWithinApprox.firstTrace_interiorApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace_interiorApprox

/-- info: 'SteklovLean.HalfSpaceWithinApprox.tendsto_boundary_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_boundary_value

/-- info: 'SteklovLean.HalfSpaceWithinApprox.tendsto_boundary_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_boundary_first

end SteklovLean.HalfSpaceWithinApprox
