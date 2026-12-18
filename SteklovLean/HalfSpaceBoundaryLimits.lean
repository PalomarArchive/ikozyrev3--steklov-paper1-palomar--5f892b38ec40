module

public import SteklovLean.HalfSpaceInwardMollifier
public import SteklovLean.HalfSpaceWeakTraceOperator

@[expose] public section

/-!
# Boundary limits derived from interior smooth density

The interior value and normal derivative limits make the smooth sequence
Cauchy in the existing H¹ seminorm. Its bounded trace operator therefore
produces a Cauchy sequence in boundary L². Completeness supplies the boundary
limit. Applying the same argument to each first derivative constructs every
boundary field required for the genuine weak Green identities.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceBoundaryLimits

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceWeakTraceOperator HalfSpaceGreenDensityTransfer
open HalfSpaceWeakTraceInequality HalfSpaceMollifierApprox HalfSpaceTraceInequality
open HalfSpaceSmoothGreenWitness

private theorem tendsto_toLp_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f : α → ℝ} (hs : ∀ n, MemLp (s n) 2 μ) (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 (hf.toLp f)) ↔
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

/-- The trace bound persists for limits of two smooth sequences, with
the exact existing normal H¹ seminorm on their limiting interior pairs. -/
theorem trace_limit_norm_sub_le {s t : ℕ → H1CS} {p q : L2up × L2up} {b c : L2bd}
    (hs : Tendsto (embLM ∘ s) atTop (𝓝 p)) (ht : Tendsto (embLM ∘ t) atTop (𝓝 q))
    (hb : Tendsto (traceCLM ∘ s) atTop (𝓝 b)) (hc : Tendsto (traceCLM ∘ t) atTop (𝓝 c)) :
    ‖b - c‖ ≤ Real.sqrt 2 * ‖p - q‖ := by
  apply le_of_tendsto_of_tendsto (hb.sub hc).norm ((hs.sub ht).norm.const_mul (Real.sqrt 2))
  refine .of_forall fun n ↦ ?_
  calc
    ‖traceCLM (s n) - traceCLM (t n)‖ = ‖traceCLM (s n - t n)‖ := by rw [map_sub]
    _ ≤ Real.sqrt 2 * ‖s n - t n‖ := norm_traceLM_le _
    _ = Real.sqrt 2 * ‖embLM (s n) - embLM (t n)‖ := by rw [H1CS.norm_eq, map_sub]

private theorem boundary_limits_ae_eq {s t : ℕ → CoordinatePlane → ℝ}
    (hs : ∀ n, ContDiff ℝ ∞ (s n)) (hsc : ∀ n, HasCompactSupport (s n))
    (ht : ∀ n, ContDiff ℝ ∞ (t n)) (htc : ∀ n, HasCompactSupport (t n))
    {f g : CoordinatePlane → ℝ} {b c : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : MemLp g 2 (volume.restrict upperHalfPlane))
    (hb : MemLp b 2 volume) (hc : MemLp c 2 volume)
    (hsv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hsd : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ fderiv ℝ (s n) x (coordinateAxis 0) - g x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (htv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ t n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (htd : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ fderiv ℝ (t n) x (coordinateAxis 0) - g x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hsb : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n (boundaryPoint x) - b x) 2 volume).toReal)
      atTop (𝓝 0))
    (htb : Tendsto (fun n ↦ (eLpNorm (fun x ↦ t n (boundaryPoint x) - c x) 2 volume).toReal)
      atTop (𝓝 0)) : b =ᵐ[volume] c := by
  let u : ℕ → H1CS := fun n ↦ (⟨s n, hs n, hsc n⟩ : SmoothFieldSub)
  let v : ℕ → H1CS := fun n ↦ (⟨t n, ht n, htc n⟩ : SmoothFieldSub)
  have hu : Tendsto (embLM ∘ u) atTop (𝓝 (hf.toLp f, hg.toLp g)) :=
    ((tendsto_toLp_iff (fun n ↦ valMemLp (u n)) hf).mpr hsv).prodMk_nhds
      ((tendsto_toLp_iff (fun n ↦ derMemLp (u n)) hg).mpr hsd)
  have hv : Tendsto (embLM ∘ v) atTop (𝓝 (hf.toLp f, hg.toLp g)) :=
    ((tendsto_toLp_iff (fun n ↦ valMemLp (v n)) hf).mpr htv).prodMk_nhds
      ((tendsto_toLp_iff (fun n ↦ derMemLp (v n)) hg).mpr htd)
  have hub : Tendsto (traceCLM ∘ u) atTop (𝓝 (hb.toLp b)) := by
    simpa only [Function.comp_def, traceCLM_apply] using
      (tendsto_toLp_iff (fun n ↦ traceMemLp (u n)) hb).mpr hsb
  have hvc : Tendsto (traceCLM ∘ v) atTop (𝓝 (hc.toLp c)) := by
    simpa only [Function.comp_def, traceCLM_apply] using
      (tendsto_toLp_iff (fun n ↦ traceMemLp (v n)) hc).mpr htb
  have he : hb.toLp b = hc.toLp c := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have h := trace_limit_norm_sub_le hu hv hub hvc
    exact le_antisymm (by simpa only [sub_self, norm_zero, mul_zero] using h) (norm_nonneg _)
  filter_upwards [hb.coeFn_toLp, hc.coeFn_toLp] with x hbx hcx
  rw [← hbx, ← hcx, he]

private theorem tendsto_sub_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f g : α → ℝ} (hfg : f =ᵐ[μ] g)
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - g x) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0) :=
  h.congr fun _ ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae (EventuallyEq.rfl.sub hfg.symm))

/-- Interior H¹ convergence of a smooth compact sequence forces a
boundary L² limit. Existence of a boundary trace is not an input. -/
theorem exists_boundary_limit {s : ℕ → CoordinatePlane → ℝ}
    (hs : ∀ n, ContDiff ℝ ∞ (s n)) (hsc : ∀ n, HasCompactSupport (s n))
    {f g : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : MemLp g 2 (volume.restrict upperHalfPlane))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ fderiv ℝ (s n) x (coordinateAxis 0) - g x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    ∃ b : ℝ → ℝ, MemLp b 2 volume ∧
      Tendsto (fun n ↦ (eLpNorm (fun t ↦ s n (boundaryPoint t) - b t) 2 volume).toReal)
        atTop (𝓝 0) := by
  let u : ℕ → H1CS := fun n ↦ (⟨s n, hs n, hsc n⟩ : SmoothFieldSub)
  have hv' := (tendsto_toLp_iff (fun n ↦ valMemLp (u n)) hf).mpr hv
  have hd' := (tendsto_toLp_iff (fun n ↦ derMemLp (u n)) hg).mpr hd
  have he : Tendsto (fun n ↦ embLM (u n)) atTop (𝓝 (hf.toLp f, hg.toLp g)) :=
    hv'.prodMk_nhds hd'
  have hi : Isometry embLM := AddMonoidHomClass.isometry_of_norm embLM (fun _ ↦ rfl)
  have hc : CauchySeq u := by
    apply hi.isUniformInducing.cauchy_map_iff.mp
    rw [map_map]
    exact he.cauchySeq
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (traceCLM.uniformContinuous.comp_cauchySeq hc)
  refine ⟨b, Lp.memLp b, ?_⟩
  apply (tendsto_toLp_iff (fun n ↦ traceMemLp (u n)) (Lp.memLp b)).mp
  simpa only [Lp.toLp_coeFn, Function.comp_def, traceCLM_apply] using hb

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- The value trace limit follows from the value and normal first slot. -/
theorem exists_valueTrace (A : InteriorApprox f g hh) :
    ∃ b : ℝ → ℝ, MemLp b 2 volume ∧
      Tendsto (fun n ↦ (eLpNorm (fun t ↦ A.seq n (boundaryPoint t) - b t) 2 volume).toReal)
        atTop (𝓝 0) :=
  exists_boundary_limit A.seq_contDiff A.seq_hasCompactSupport A.value_memLp (A.first_memLp 0)
    A.tendsto_value (A.tendsto_first 0)

/-- Each first trace limit follows from its first slot and its normal
second slot. No regularity of the weak limit itself is assumed. -/
theorem exists_firstTrace (A : InteriorApprox f g hh) (i : Fin 2) :
    ∃ b : ℝ → ℝ, MemLp b 2 volume ∧
      Tendsto (fun n ↦ (eLpNorm
        (fun t ↦ fderiv ℝ (A.seq n) (boundaryPoint t) (coordinateAxis i) - b t) 2 volume).toReal)
        atTop (𝓝 0) := by
  exact exists_boundary_limit
    (s := fun n x ↦ fderiv ℝ (A.seq n) x (coordinateAxis i))
    (f := g i) (g := hh i 0)
    (fun n ↦ EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i))
    (fun n ↦ EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
      (coordinateAxis i))
    (A.first_memLp i) (A.second_memLp i 0) (A.tendsto_first i) (A.tendsto_second i 0)

/-- A boundary value representative chosen from the derived L² limit. -/
def valueTrace (A : InteriorApprox f g hh) : ℝ → ℝ := (exists_valueTrace A).choose

/-- First derivative representatives chosen from their derived L² limits. -/
def firstTrace (A : InteriorApprox f g hh) (i : Fin 2) : ℝ → ℝ :=
  (exists_firstTrace A i).choose

variable {f' : CoordinatePlane → ℝ} {g' : Fin 2 → CoordinatePlane → ℝ}
  {hh' : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- The value trace depends only on the interior L² value and normal
first-derivative classes, regardless of representatives or approximations. -/
theorem valueTrace_ae_eq_of_ae (A : InteriorApprox f g hh) (B : InteriorApprox f' g' hh')
    (hv : f =ᵐ[volume.restrict upperHalfPlane] f')
    (hd : g 0 =ᵐ[volume.restrict upperHalfPlane] g' 0) :
    valueTrace A =ᵐ[volume] valueTrace B :=
  boundary_limits_ae_eq A.seq_contDiff A.seq_hasCompactSupport B.seq_contDiff B.seq_hasCompactSupport
    A.value_memLp (A.first_memLp 0) (exists_valueTrace A).choose_spec.1
    (exists_valueTrace B).choose_spec.1 A.tendsto_value (A.tendsto_first 0)
    (tendsto_sub_congr_ae hv B.tendsto_value) (tendsto_sub_congr_ae hd (B.tendsto_first 0))
    (exists_valueTrace A).choose_spec.2 (exists_valueTrace B).choose_spec.2

/-- Each first trace depends only on its first slot and normal second
slot as L² classes, without depending on representatives or approximations. -/
theorem firstTrace_ae_eq_of_ae (A : InteriorApprox f g hh) (B : InteriorApprox f' g' hh') (i : Fin 2)
    (hv : g i =ᵐ[volume.restrict upperHalfPlane] g' i)
    (hd : hh i 0 =ᵐ[volume.restrict upperHalfPlane] hh' i 0) :
    firstTrace A i =ᵐ[volume] firstTrace B i := by
  exact boundary_limits_ae_eq
    (s := fun n x ↦ fderiv ℝ (A.seq n) x (coordinateAxis i))
    (t := fun n x ↦ fderiv ℝ (B.seq n) x (coordinateAxis i))
    (f := g i) (g := hh i 0)
    (fun n ↦ EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i))
    (fun n ↦ EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
      (coordinateAxis i))
    (fun n ↦ EuclideanClosable.contDiff_fderiv_apply (B.seq_contDiff n) (coordinateAxis i))
    (fun n ↦ EuclideanClosable.hasCompactSupport_fderiv_apply (B.seq_hasCompactSupport n)
      (coordinateAxis i))
    (A.first_memLp i) (A.second_memLp i 0) (exists_firstTrace A i).choose_spec.1
    (exists_firstTrace B i).choose_spec.1 (A.tendsto_first i) (A.tendsto_second i 0)
    (tendsto_sub_congr_ae hv (B.tendsto_first i)) (tendsto_sub_congr_ae hd (B.tendsto_second i 0))
    (exists_firstTrace A i).choose_spec.2 (exists_firstTrace B i).choose_spec.2

/-- The value trace is independent, as an L² class, of the smooth
approximation used for the same interior weak data. -/
theorem valueTrace_ae_eq (A B : InteriorApprox f g hh) : valueTrace A =ᵐ[volume] valueTrace B :=
  valueTrace_ae_eq_of_ae A B .rfl .rfl

/-- Both first trace classes are independent of the chosen smooth
approximation of the same interior weak data. -/
theorem firstTrace_ae_eq (A B : InteriorApprox f g hh) (i : Fin 2) :
    firstTrace A i =ᵐ[volume] firstTrace B i := firstTrace_ae_eq_of_ae A B i .rfl .rfl

/-- The complete approximation datum is constructed from interior
convergence alone; all boundary limits are supplied by completeness. -/
def toUpperHalfW22Approx (A : InteriorApprox f g hh) : UpperHalfW22Approx f g hh where
  seq := A.seq
  seq_contDiff := A.seq_contDiff
  seq_hasCompactSupport := A.seq_hasCompactSupport
  valueTrace := valueTrace A
  firstTrace := firstTrace A
  value_memLp := A.value_memLp
  first_memLp := A.first_memLp
  second_memLp := A.second_memLp
  valueTrace_memLp := (exists_valueTrace A).choose_spec.1
  firstTrace_memLp := fun i ↦ (exists_firstTrace A i).choose_spec.1
  tendsto_value := A.tendsto_value
  tendsto_first := A.tendsto_first
  tendsto_second := A.tendsto_second
  tendsto_valueTrace := (exists_valueTrace A).choose_spec.2
  tendsto_firstTrace := fun i ↦ (exists_firstTrace A i).choose_spec.2

/-- Both weak Green identities now follow from genuine interior density. -/
def toUpperGreenW22Data (A : InteriorApprox f g hh) : UpperGreenW22Data f g hh :=
  (toUpperHalfW22Approx A).toUpperGreenW22Data

private theorem trace_limit_sq_le {s : ℕ → CoordinatePlane → ℝ}
    (hs : ∀ n, ContDiff ℝ ∞ (s n)) (hsc : ∀ n, HasCompactSupport (s n))
    {f g : CoordinatePlane → ℝ} {b : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : MemLp g 2 (volume.restrict upperHalfPlane)) (hb : MemLp b 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ fderiv ℝ (s n) x (coordinateAxis 0) - g x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (ht : Tendsto (fun n ↦ (eLpNorm (fun t ↦ s n (boundaryPoint t) - b t) 2 volume).toReal)
      atTop (𝓝 0)) :
    ∫ t, b t ^ 2 ≤ (∫ x, f x ^ 2 ∂(volume.restrict upperHalfPlane)) +
      ∫ x, g x ^ 2 ∂(volume.restrict upperHalfPlane) := by
  have hv' := tendsto_integral_sq_of_tendsto_eLpNorm
    (fun n ↦ memLp_restrict_of_smooth (hs n).continuous (hsc n)) hf hv
  have hd' := tendsto_integral_sq_of_tendsto_eLpNorm
    (fun n ↦ memLp_restrict_of_smooth
      (EuclideanClosable.contDiff_fderiv_apply (hs n) (coordinateAxis 0)).continuous
      (EuclideanClosable.hasCompactSupport_fderiv_apply (hsc n) (coordinateAxis 0))) hg hd
  have ht' := tendsto_integral_sq_of_tendsto_eLpNorm
    (fun n ↦ memLp_boundaryComp (hs n).continuous (hsc n)) hb ht
  exact le_of_tendsto_of_tendsto ht' (hv'.add hd') (.of_forall fun n ↦ l2_trace_sq_le (hs n) (hsc n))

/-- The constructed value trace satisfies the quantitative H¹ bound. -/
theorem valueTrace_sq_le (A : InteriorApprox f g hh) :
    ∫ t, valueTrace A t ^ 2 ≤ (∫ x, f x ^ 2 ∂(volume.restrict upperHalfPlane)) +
      ∫ x, g 0 x ^ 2 ∂(volume.restrict upperHalfPlane) :=
  weak_l2_valueTrace_sq_le (toUpperHalfW22Approx A)

/-- Both constructed first traces satisfy their normal H¹ bounds. -/
theorem firstTrace_sq_le (A : InteriorApprox f g hh) (i : Fin 2) :
    ∫ t, firstTrace A i t ^ 2 ≤ (∫ x, g i x ^ 2 ∂(volume.restrict upperHalfPlane)) +
      ∫ x, hh i 0 x ^ 2 ∂(volume.restrict upperHalfPlane) := by
  exact trace_limit_sq_le
    (s := fun n x ↦ fderiv ℝ (A.seq n) x (coordinateAxis i))
    (f := g i) (g := hh i 0) (b := firstTrace A i)
    (fun n ↦ EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i))
    (fun n ↦ EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
      (coordinateAxis i))
    (A.first_memLp i) (A.second_memLp i 0) ((exists_firstTrace A i).choose_spec.1)
    (A.tendsto_first i) (A.tendsto_second i 0) ((exists_firstTrace A i).choose_spec.2)

/-- A genuine whole-plane weak extension follows from the constructed
Green data, using the existing reflection that cancels boundary seam terms. -/
def toWholePlaneWeakW22 (A : InteriorApprox f g hh) : WholePlaneWeakW22 :=
  (toUpperGreenW22Data A).toWholePlaneWeakW22

/-- The derived extension has the proved finite reflection bound. -/
theorem graphNorm_toWholePlaneWeakW22_le (A : InteriorApprox f g hh) :
    (toWholePlaneWeakW22 A).graphNorm ≤
      reflectedJetL2Constant 0 * eLpNorm f 2 (volume.restrict upperHalfPlane) +
        (∑ i, reflectedJetL2Constant (normalMultiplicity₁ i) *
          eLpNorm (g i) 2 (volume.restrict upperHalfPlane)) +
        ∑ i, ∑ j, reflectedJetL2Constant (normalMultiplicity₂ i j) *
          eLpNorm (hh i j) 2 (volume.restrict upperHalfPlane) :=
  (toUpperGreenW22Data A).graphNorm_toWholePlaneWeakW22_le

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.trace_limit_norm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_limit_norm_sub_le

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.exists_boundary_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_limit

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.exists_valueTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_valueTrace

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.exists_firstTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_firstTrace

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.valueTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.firstTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.valueTrace_ae_eq_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace_ae_eq_of_ae

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.firstTrace_ae_eq_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace_ae_eq_of_ae

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.valueTrace_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace_ae_eq

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.firstTrace_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace_ae_eq

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.toUpperHalfW22Approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toUpperHalfW22Approx

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.toUpperGreenW22Data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toUpperGreenW22Data

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.valueTrace_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace_sq_le

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.firstTrace_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace_sq_le

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.toWholePlaneWeakW22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toWholePlaneWeakW22

/-- info: 'SteklovLean.HalfSpaceBoundaryLimits.graphNorm_toWholePlaneWeakW22_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graphNorm_toWholePlaneWeakW22_le

end SteklovLean.HalfSpaceBoundaryLimits
