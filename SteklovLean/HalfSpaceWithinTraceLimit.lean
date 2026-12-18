module

public import SteklovLean.HalfSpaceWithinApprox
public import SteklovLean.HalfSpaceL2TraceClosure

@[expose] public section

/-!
# Boundary convergence for approximants smooth only within the half-plane

Continuity of the existing closed normal-energy trace converts interior
convergence into convergence of the actual weak boundary traces. Applied to
the constructed C²-within approximations, it gives convergence of their
literal boundary values and first derivatives. No boundary convergence is
included in the hypotheses.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal Topology ContDiff

namespace SteklovLean.HalfSpaceWithinTraceLimit

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits HalfSpaceL2TraceClosure
open HalfSpaceWeakTraceOperator

private theorem tendsto_toLp_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f : α → ℝ} (hs : ∀ n, MemLp (s n) 2 μ) (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 (hf.toLp f)) ↔
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
  {F : ℕ → CoordinatePlane → ℝ} {G : ℕ → Fin 2 → CoordinatePlane → ℝ}
  {H : ℕ → Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- Actual weak value traces converge when their two normal-energy
components converge in L². The approximations may vary with the input. -/
theorem valueTrace_tendsto (A : InteriorApprox f g h) (B : ∀ n, InteriorApprox (F n) (G n) (H n))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ F n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ G n 0 x - g 0 x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦ valueTrace (B n) t - valueTrace A t) 2 volume).toReal)
      atTop (𝓝 0) := by
  have hv' := (tendsto_toLp_iff (fun n ↦ (B n).value_memLp) A.value_memLp).mpr hv
  have hd' := (tendsto_toLp_iff (fun n ↦ (B n).first_memLp 0) (A.first_memLp 0)).mpr hd
  have hp : Tendsto (fun n ↦ (⟨((B n).value_memLp.toLp (F n),
      ((B n).first_memLp 0).toLp (G n 0)), valuePair_mem (B n)⟩ : energyClosure))
      atTop (𝓝 ⟨(A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0)), valuePair_mem A⟩) :=
    tendsto_subtype_rng.mpr (hv'.prodMk_nhds hd')
  have ht := closureTrace.continuous.continuousAt.tendsto.comp hp
  simp only [Function.comp_def] at ht
  rw [closureTrace_valuePair A] at ht
  have ht' := ht.congr (fun n ↦ closureTrace_valuePair (B n))
  exact (tendsto_toLp_iff (fun n ↦ (exists_valueTrace (B n)).choose_spec.1)
    (exists_valueTrace A).choose_spec.1).mp ht'

/-- Each actual first trace is continuous in its first and normal second
interior components. -/
theorem firstTrace_tendsto (A : InteriorApprox f g h) (B : ∀ n, InteriorApprox (F n) (G n) (H n))
    (i : Fin 2)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ G n i x - g i x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ H n i 0 x - h i 0 x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦ firstTrace (B n) i t - firstTrace A i t) 2 volume).toReal)
      atTop (𝓝 0) := by
  have hv' := (tendsto_toLp_iff (fun n ↦ (B n).first_memLp i) (A.first_memLp i)).mpr hv
  have hd' := (tendsto_toLp_iff (fun n ↦ (B n).second_memLp i 0) (A.second_memLp i 0)).mpr hd
  have hp : Tendsto (fun n ↦ (⟨(((B n).first_memLp i).toLp (G n i),
      ((B n).second_memLp i 0).toLp (H n i 0)), firstPair_mem (B n) i⟩ : energyClosure))
      atTop (𝓝 ⟨((A.first_memLp i).toLp (g i), (A.second_memLp i 0).toLp (h i 0)),
        firstPair_mem A i⟩) :=
    tendsto_subtype_rng.mpr (hv'.prodMk_nhds hd')
  have ht := closureTrace.continuous.continuousAt.tendsto.comp hp
  simp only [Function.comp_def] at ht
  rw [closureTrace_firstPair A i] at ht
  have ht' := ht.congr (fun n ↦ closureTrace_firstPair (B n) i)
  exact (tendsto_toLp_iff (fun n ↦ (exists_firstTrace (B n) i).choose_spec.1)
    (exists_firstTrace A i).choose_spec.1).mp ht'

/-- C²-within compact approximants need no ambient smooth extension:
normal interior convergence forces their literal boundary values to converge
to the actual weak trace. -/
theorem literal_value_tendsto (A : InteriorApprox f g h)
    (hF : ∀ n, ContDiffOn ℝ 2 (F n) upperHalfPlane) (hFc : ∀ n, HasCompactSupport (F n))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ F n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (F n) 0 x - g 0 x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦ F n (boundaryPoint t) - valueTrace A t) 2 volume).toReal)
      atTop (𝓝 0) := by
  have ht := valueTrace_tendsto A (fun n ↦ HalfSpaceWithinApprox.interiorApprox (hF n) (hFc n)) hv hd
  refine ht.congr fun n ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  exact (HalfSpaceWithinApprox.valueTrace_interiorApprox (hF n) (hFc n)).sub
    Filter.EventuallyEq.rfl

/-- The analogous first-derivative statement uses the corresponding first
and normal second within derivatives. -/
theorem literal_first_tendsto (A : InteriorApprox f g h)
    (hF : ∀ n, ContDiffOn ℝ 2 (F n) upperHalfPlane) (hFc : ∀ n, HasCompactSupport (F n))
    (i : Fin 2)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (F n) i x - g i x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (withinPartial (F n) i) 0 x - h i 0 x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm
      (fun t ↦ withinPartial (F n) i (boundaryPoint t) - firstTrace A i t) 2 volume).toReal)
      atTop (𝓝 0) := by
  have ht := firstTrace_tendsto A (fun n ↦ HalfSpaceWithinApprox.interiorApprox (hF n) (hFc n)) i hv hd
  refine ht.congr fun n ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  exact (HalfSpaceWithinApprox.firstTrace_interiorApprox (hF n) (hFc n) i).sub
    Filter.EventuallyEq.rfl

/-- info: 'SteklovLean.HalfSpaceWithinTraceLimit.valueTrace_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace_tendsto

/-- info: 'SteklovLean.HalfSpaceWithinTraceLimit.firstTrace_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace_tendsto

/-- info: 'SteklovLean.HalfSpaceWithinTraceLimit.literal_value_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms literal_value_tendsto

/-- info: 'SteklovLean.HalfSpaceWithinTraceLimit.literal_first_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms literal_first_tendsto

end SteklovLean.HalfSpaceWithinTraceLimit
