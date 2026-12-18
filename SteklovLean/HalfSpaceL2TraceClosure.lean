module

public import SteklovLean.HalfSpaceBoundaryLimits
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

/-!
# The L² trace as a linear operator on the closed normal H¹ graph

The closure consists of actual L² pairs arising as limits of smooth values
and normal derivatives. The existing smooth trace extends continuously and
linearly to this closure, with the same bound. Approximation identifies its
output with the boundary limits already constructed from weak interior data.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceL2TraceClosure

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceWeakTraceOperator HalfSpaceBoundaryLimits

/-- The closed graph of smooth value/normal-derivative pairs in L². -/
def energyClosure : Submodule ℝ (L2up × L2up) := embLM.range.topologicalClosure

/-- Smooth pairs read in their actual graph closure. -/
def energyCore : H1CS →ₗ[ℝ] energyClosure :=
  embLM.codRestrict energyClosure (fun u ↦ subset_closure ⟨u, rfl⟩)

/-- Density is a consequence of the definition of the graph closure. -/
theorem energyCore_dense : DenseRange energyCore := by
  intro p
  rw [closure_subtype]
  have he : (Subtype.val : energyClosure → L2up × L2up) '' range energyCore = range embLM := by
    rw [← range_comp]
    rfl
  rw [he]
  change (p : L2up × L2up) ∈ energyClosure
  exact p.property

/-- The actual bounded linear trace on the closed normal H¹ graph. -/
def closureTrace : energyClosure →L[ℝ] L2bd := traceLM.extendOfNorm energyCore

/-- The extension agrees with the original trace on every smooth field. -/
theorem closureTrace_energyCore (u : H1CS) : closureTrace (energyCore u) = traceCLM u :=
  LinearMap.extendOfNorm_eq energyCore_dense ⟨Real.sqrt 2, norm_traceLM_le⟩ u

/-- The same quantitative smooth trace bound survives completion. -/
theorem norm_closureTrace_le : ‖closureTrace‖ ≤ Real.sqrt 2 :=
  LinearMap.opNorm_extendOfNorm_le energyCore_dense (Real.sqrt_nonneg _) norm_traceLM_le

/-- Any convergent smooth energy sequence determines a point of the
closed graph; membership is proved from convergence. -/
theorem mem_energyClosure_of_tendsto {s : ℕ → H1CS} {p : L2up × L2up}
    (h : Tendsto (embLM ∘ s) atTop (𝓝 p)) : p ∈ energyClosure :=
  (embLM.range.isClosed_topologicalClosure).mem_of_tendsto h
    (.of_forall fun n ↦ subset_closure ⟨s n, rfl⟩)

/-- The extended linear trace equals any boundary L² limit along the
same smooth approximation of the interior pair. -/
theorem closureTrace_eq_of_tendsto {s : ℕ → H1CS} {p : L2up × L2up} {b : L2bd}
    (h : Tendsto (embLM ∘ s) atTop (𝓝 p)) (hp : p ∈ energyClosure)
    (hb : Tendsto (traceCLM ∘ s) atTop (𝓝 b)) : closureTrace ⟨p, hp⟩ = b := by
  have hs : Tendsto (energyCore ∘ s) atTop (𝓝 (⟨p, hp⟩ : energyClosure)) :=
    tendsto_subtype_rng.mpr h
  have ht := (closureTrace.continuous.tendsto ⟨p, hp⟩).comp hs
  simp only [Function.comp_def, closureTrace_energyCore] at ht
  exact tendsto_nhds_unique ht hb

private theorem tendsto_toLp_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f : α → ℝ} (hs : ∀ n, MemLp (s n) 2 μ) (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 (hf.toLp f)) ↔
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

private theorem energy_tendsto {s : ℕ → CoordinatePlane → ℝ}
    (hs : ∀ n, ContDiff ℝ ∞ (s n)) (hsc : ∀ n, HasCompactSupport (s n))
    {f g : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : MemLp g 2 (volume.restrict upperHalfPlane))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ fderiv ℝ (s n) x (coordinateAxis 0) - g x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ embLM (show H1CS from (⟨s n, hs n, hsc n⟩ : SmoothFieldSub)))
      atTop (𝓝 (hf.toLp f, hg.toLp g)) := by
  let u : ℕ → H1CS := fun n ↦ (⟨s n, hs n, hsc n⟩ : SmoothFieldSub)
  exact ((tendsto_toLp_iff (fun n ↦ valMemLp (u n)) hf).mpr hv).prodMk_nhds
    ((tendsto_toLp_iff (fun n ↦ derMemLp (u n)) hg).mpr hd)

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- Interior density places the true value and normal first derivative
in the graph closure. -/
theorem valuePair_mem (A : InteriorApprox f g hh) :
    (A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0)) ∈ energyClosure :=
  mem_energyClosure_of_tendsto (energy_tendsto A.seq_contDiff A.seq_hasCompactSupport
    A.value_memLp (A.first_memLp 0) A.tendsto_value (A.tendsto_first 0))

/-- The pair of a first derivative and its normal derivative also lies
in the same closed graph. -/
theorem firstPair_mem (A : InteriorApprox f g hh) (i : Fin 2) :
    ((A.first_memLp i).toLp (g i), (A.second_memLp i 0).toLp (hh i 0)) ∈ energyClosure := by
  exact mem_energyClosure_of_tendsto (energy_tendsto
    (s := fun n x ↦ fderiv ℝ (A.seq n) x (coordinateAxis i)) (f := g i) (g := hh i 0)
    (fun n ↦ EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i))
    (fun n ↦ EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
      (coordinateAxis i))
    (A.first_memLp i) (A.second_memLp i 0) (A.tendsto_first i) (A.tendsto_second i 0))

/-- The linear extension gives exactly the previously constructed
boundary value class. -/
theorem closureTrace_valuePair (A : InteriorApprox f g hh) :
    closureTrace ⟨(A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0)), valuePair_mem A⟩ =
      (exists_valueTrace A).choose_spec.1.toLp (valueTrace A) := by
  let u : ℕ → H1CS := fun n ↦ (⟨A.seq n, A.seq_contDiff n, A.seq_hasCompactSupport n⟩ : SmoothFieldSub)
  apply closureTrace_eq_of_tendsto (s := u)
    (energy_tendsto A.seq_contDiff A.seq_hasCompactSupport A.value_memLp (A.first_memLp 0)
      A.tendsto_value (A.tendsto_first 0))
  simpa only [Function.comp_def, traceCLM_apply, valueTrace] using
    (tendsto_toLp_iff (fun n ↦ traceMemLp (u n)) (exists_valueTrace A).choose_spec.1).mpr
      (exists_valueTrace A).choose_spec.2

/-- The linear extension also gives each previously constructed first
boundary derivative class. -/
theorem closureTrace_firstPair (A : InteriorApprox f g hh) (i : Fin 2) :
    closureTrace ⟨((A.first_memLp i).toLp (g i), (A.second_memLp i 0).toLp (hh i 0)),
      firstPair_mem A i⟩ = (exists_firstTrace A i).choose_spec.1.toLp (firstTrace A i) := by
  let u : ℕ → H1CS := fun n ↦ (⟨fun x ↦ fderiv ℝ (A.seq n) x (coordinateAxis i),
    EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i),
    EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n) (coordinateAxis i)⟩ :
      SmoothFieldSub)
  apply closureTrace_eq_of_tendsto (s := u)
    (energy_tendsto
      (s := fun n x ↦ fderiv ℝ (A.seq n) x (coordinateAxis i)) (f := g i) (g := hh i 0)
      (fun n ↦ EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i))
      (fun n ↦ EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
        (coordinateAxis i))
      (A.first_memLp i) (A.second_memLp i 0) (A.tendsto_first i) (A.tendsto_second i 0))
  simpa only [Function.comp_def, traceCLM_apply, firstTrace] using
    (tendsto_toLp_iff (fun n ↦ traceMemLp (u n)) (exists_firstTrace A i).choose_spec.1).mpr
      (exists_firstTrace A i).choose_spec.2

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.energyClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energyClosure

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.energyCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energyCore

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.energyCore_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energyCore_dense

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.closureTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closureTrace

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.closureTrace_energyCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closureTrace_energyCore

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.norm_closureTrace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_closureTrace_le

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.mem_energyClosure_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_energyClosure_of_tendsto

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.closureTrace_eq_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closureTrace_eq_of_tendsto

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.valuePair_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valuePair_mem

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.firstPair_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstPair_mem

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.closureTrace_valuePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closureTrace_valuePair

/-- info: 'SteklovLean.HalfSpaceL2TraceClosure.closureTrace_firstPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closureTrace_firstPair

end SteklovLean.HalfSpaceL2TraceClosure
