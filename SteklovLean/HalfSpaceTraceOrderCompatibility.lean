module

public import SteklovLean.HalfSpaceWeakFirstCalculus
public import SteklovLean.HalfSpaceL2TraceClosure

@[expose] public section

/-! # The first-order and second-order trace constructions coincide
Forgetting second derivatives preserves the actual approximation sequence.
Equality of scalar classes then determines the same physical boundary trace.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SteklovLean.HalfSpaceTraceOrderCompatibility
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace HalfSpaceBoundaryLimits

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- The same approximation and its first slots, with the second slots forgotten. -/
def firstApprox (A : InteriorApprox f g hh) : Approx f g where
  seq := A.seq
  seq_contDiff := A.seq_contDiff
  seq_hasCompactSupport := A.seq_hasCompactSupport
  value_memLp := A.value_memLp
  first_memLp := A.first_memLp
  tendsto_value := A.tendsto_value
  tendsto_first := A.tendsto_first

theorem trace_firstApprox (A : InteriorApprox f g hh) :
    trace (firstApprox A) = (exists_valueTrace A).choose_spec.1.toLp (valueTrace A) :=
  HalfSpaceL2TraceClosure.closureTrace_valuePair A

/-- Equality of the interior scalar alone identifies the two trace procedures. -/
theorem trace_eq_of_value_ae (A : InteriorApprox f g hh)
    {v : CoordinatePlane → ℝ} {w : Fin 2 → CoordinatePlane → ℝ} (B : Approx v w)
    (h : f =ᵐ[volume.restrict upperHalfPlane] v) :
    (exists_valueTrace A).choose_spec.1.toLp (valueTrace A) = trace B := by
  rw [← trace_firstApprox]
  apply Lp.ext
  have he := HalfSpaceWeakFirstCalculus.trace_locality_of_value (firstApprox A) B isOpen_univ
    ((ae_imp_of_ae_restrict h).mono (fun q hq hqu ↦ hq (HalfSpaceWithinApprox.open_upper_subset hqu.2)))
  exact he.mono (fun _ hq ↦ hq (mem_univ _))

end SteklovLean.HalfSpaceTraceOrderCompatibility

/-- info: 'SteklovLean.HalfSpaceTraceOrderCompatibility.firstApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTraceOrderCompatibility.firstApprox

/-- info: 'SteklovLean.HalfSpaceTraceOrderCompatibility.trace_firstApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTraceOrderCompatibility.trace_firstApprox

/-- info: 'SteklovLean.HalfSpaceTraceOrderCompatibility.trace_eq_of_value_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTraceOrderCompatibility.trace_eq_of_value_ae
