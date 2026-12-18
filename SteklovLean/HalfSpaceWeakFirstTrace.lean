module

public import SteklovLean.HalfSpaceWeakFirstApprox
public import SteklovLean.HalfSpaceL2TraceClosure

@[expose] public section

/-! # A boundary trace from only first-order weak half-plane data

The actual value and normal derivative enter the closed normal energy graph
by the constructed first-order approximation. Its continuous trace supplies
the boundary limit, with the original sum-of-squares bound. No second weak
derivative, prior trace or graph-closure membership is an input.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceWeakFirstTrace
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstApprox
open HalfSpaceWeakTraceOperator HalfSpaceL2TraceClosure

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}

/-- The actual smooth approximant as an element of the trace core. -/
def smoothCore (A : Approx f g) (n : ℕ) : H1CS :=
  (⟨A.seq n, A.seq_contDiff n, A.seq_hasCompactSupport n⟩ : SmoothFieldSub)

/-- The value/normal pair converges in its actual product of L² spaces. -/
theorem energy_tendsto (A : Approx f g) :
    Tendsto (embLM ∘ smoothCore A) atTop
      (𝓝 (A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0))) :=
  A.tendsto_value_toLp.prodMk_nhds (A.tendsto_first_toLp 0)

/-- Membership of the genuine first-order pair is a conclusion of density. -/
theorem valuePair_mem (A : Approx f g) :
    (A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0)) ∈ energyClosure :=
  mem_energyClosure_of_tendsto (energy_tendsto A)

/-- The boundary L² class of first-order data, obtained from its interior pair. -/
def trace (A : Approx f g) : L2bd :=
  closureTrace ⟨(A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0)), valuePair_mem A⟩

/-- The literal smooth boundary classes converge to the constructed trace. -/
theorem tendsto_trace (A : Approx f g) :
    Tendsto (traceCLM ∘ smoothCore A) atTop (𝓝 (trace A)) := by
  have hp : Tendsto (energyCore ∘ smoothCore A) atTop
      (𝓝 (⟨(A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0)),
        valuePair_mem A⟩ : energyClosure)) := tendsto_subtype_rng.mpr (energy_tendsto A)
  have ht := closureTrace.continuous.continuousAt.tendsto.comp hp
  simpa only [Function.comp_def, closureTrace_energyCore, trace] using ht

/-- The same convergence in the finite L² norm of actual boundary functions. -/
theorem tendsto_boundary (A : Approx f g) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦ A.seq n (boundaryPoint t) - trace A t) 2
      (volume : Measure ℝ)).toReal) atTop (𝓝 0) := by
  have ht := tendsto_trace A
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht
  have he (n : ℕ) :
      ‖traceCLM (smoothCore A n) - trace A‖ =
        (eLpNorm (fun t ↦ A.seq n (boundaryPoint t) - trace A t) 2 volume).toReal := by
    rw [traceCLM_apply, ← Lp.toLp_coeFn (trace A) (Lp.memLp (trace A)),
      ← MemLp.toLp_sub, Lp.norm_toLp]
    simp only [Lp.toLp_coeFn]
    rfl
  exact ht.congr he

/-- The sharp normal-energy sum-of-squares estimate survives the limit. -/
theorem norm_trace_sq_le (A : Approx f g) :
    ‖trace A‖ ^ 2 ≤ ‖A.value_memLp.toLp f‖ ^ 2 + ‖(A.first_memLp 0).toLp (g 0)‖ ^ 2 := by
  apply le_of_tendsto_of_tendsto ((tendsto_trace A).norm.pow 2)
    ((A.tendsto_value_toLp.norm.pow 2).add ((A.tendsto_first_toLp 0).norm.pow 2))
  apply Eventually.of_forall
  intro n
  have h := HalfSpaceTraceInequality.l2_trace_sq_le (A.seq_contDiff n) (A.seq_hasCompactSupport n)
  change ‖traceCLM (smoothCore A n)‖ ^ 2 ≤
    ‖comp1LM (smoothCore A n)‖ ^ 2 + ‖comp2LM (smoothCore A n)‖ ^ 2
  rw [traceCLM_apply, Lp.norm_toLp,
    HalfSpaceMollifierApprox.toReal_eLpNorm_sq (traceMemLp (smoothCore A n)),
    ← integral_sq_eq_comp1, ← integral_sq_eq_comp2]
  exact h

/-- Independence of approximation and of representatives of the normal-energy pair. -/
theorem trace_congr_ae {F : CoordinatePlane → ℝ} {G : Fin 2 → CoordinatePlane → ℝ}
    (A : Approx f g) (B : Approx F G)
    (hv : f =ᵐ[volume.restrict upperHalfPlane] F)
    (hd : g 0 =ᵐ[volume.restrict upperHalfPlane] G 0) : trace A = trace B := by
  apply congrArg closureTrace
  apply Subtype.ext
  exact Prod.ext ((MemLp.toLp_eq_toLp_iff A.value_memLp B.value_memLp).mpr hv)
    ((MemLp.toLp_eq_toLp_iff (A.first_memLp 0) (B.first_memLp 0)).mpr hd)

/-- A trace constructed for every compact first-order weak input, without
assuming an approximation or a boundary value. -/
def weakTrace (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
    (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume f (g i) (coordinateAxis i) openUpperHalfPlane)
    (hfc : HasCompactSupport (upperHalfPlane.indicator f)) : L2bd :=
  trace (approx hf hg H hfc)

/-- The constructed trace is bounded by the actual input value and normal derivative. -/
theorem weakTrace_norm_sq_le (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
    (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume f (g i) (coordinateAxis i) openUpperHalfPlane)
    (hfc : HasCompactSupport (upperHalfPlane.indicator f)) :
    ‖weakTrace hf hg H hfc‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 + ‖(hg 0).toLp (g 0)‖ ^ 2 :=
  norm_trace_sq_le (approx hf hg H hfc)

end SteklovLean.HalfSpaceWeakFirstTrace

/-- info: 'SteklovLean.HalfSpaceWeakFirstTrace.smoothCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstTrace.smoothCore

/-- info: 'SteklovLean.HalfSpaceWeakFirstTrace.energy_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstTrace.energy_tendsto

/-- info: 'SteklovLean.HalfSpaceWeakFirstTrace.valuePair_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstTrace.valuePair_mem

/-- info: 'SteklovLean.HalfSpaceWeakFirstTrace.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstTrace.trace

/-- info: 'SteklovLean.HalfSpaceWeakFirstTrace.tendsto_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstTrace.tendsto_trace

/-- info: 'SteklovLean.HalfSpaceWeakFirstTrace.tendsto_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstTrace.tendsto_boundary

/-- info: 'SteklovLean.HalfSpaceWeakFirstTrace.norm_trace_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstTrace.norm_trace_sq_le

/-- info: 'SteklovLean.HalfSpaceWeakFirstTrace.trace_congr_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstTrace.trace_congr_ae

/-- info: 'SteklovLean.HalfSpaceWeakFirstTrace.weakTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstTrace.weakTrace

/-- info: 'SteklovLean.HalfSpaceWeakFirstTrace.weakTrace_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstTrace.weakTrace_norm_sq_le
