module

public import SteklovLean.SmoothFirstTraceEstimate
public import SteklovLean.BoundaryLineFourierReading
public import SteklovLean.HalfSpaceWeakFirstTrace

@[expose] public section

/-! # H¹/² regularity of the constructed first-order weak trace

Only first-order smooth approximation is used. The fractional limit is
identified with the Fourier reading of the existing L² trace; its bound
contains exactly the three original first-order slots.
-/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology ContDiff

namespace SteklovLean.HalfSpaceWeakFirstFractionalTrace
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstApprox
open SmoothBoundaryFourierJet SmoothFirstFourierTrace SmoothFirstTraceEstimate
open BoundaryFourierGraphEstimate HalfSpaceGraphCauchy SmoothBoundarySobolevReading
open BoundaryCircle BoundaryLineFourierReading HalfSpaceWeakFirstTrace HalfSpaceWeakTraceOperator

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ} (A : Approx f g)

/-- The two-index Cauchy energy uses only the value and first derivatives. -/
theorem firstEnergy_sub_tendsto :
    Tendsto (fun p : ℕ × ℕ ↦ firstSourceEnergy (A.seq p.1 - A.seq p.2)
      (coordDeriv (A.seq p.1 - A.seq p.2))) (atTop ×ˢ atTop) (𝓝 0) := by
  have hv := upperL2Energy_sub_tendsto A.seq_value_memLp A.value_memLp A.tendsto_value
  have hg (i : Fin 2) := upperL2Energy_sub_tendsto (fun n ↦ A.seq_first_memLp n i)
    (A.first_memLp i) (A.tendsto_first i)
  have H := hv.add (tendsto_finsetSum Finset.univ (fun i _ ↦ hg i))
  simp only [Finset.sum_const_zero, add_zero] at H
  simp_rw [firstSourceEnergy, coordDeriv_sub (A.seq_contDiff _) (A.seq_contDiff _)]
  exact H

theorem firstEnergy_tendsto :
    Tendsto (fun k ↦ firstSourceEnergy (A.seq k) (coordDeriv (A.seq k))) atTop
      (𝓝 (firstSourceEnergy f g)) := by
  have H := (A.tendsto_value_toLp.norm.pow 2).add
    (tendsto_finsetSum Finset.univ (fun i _ ↦ (A.tendsto_first_toLp i).norm.pow 2))
  simp only [Lp.norm_toLp] at H
  exact H

variable {R scale : ℝ} (hs : ∀ k, tsupport (A.seq k) ⊆ {x | |x 1| ≤ R})
  (hfit : R < scale * Real.pi) (hscale : 0 < scale)

include hs hfit in
public theorem seq_summable (k : ℕ) :
    Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
      ‖coeff (A.seq k) scale n 0‖ ^ 2) :=
  summable_boundary_half (A.seq_contDiff k) (hs k) hfit (a := 1) (by norm_num)

include hs hfit hscale in
theorem boundary_difference_tendsto :
    Tendsto (fun p : ℕ × ℕ ↦ ∑' n : ℤ,
      (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖coeff (A.seq p.1 - A.seq p.2) scale n 0‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
  have H := (firstEnergy_sub_tendsto A).const_mul (traceConstant scale 1)
  simp only [mul_zero] at H
  apply squeeze_zero (fun p ↦ tsum_nonneg (fun n ↦ by positivity)) _ H
  intro p
  exact boundary_half_le_of_compact ((A.seq_contDiff p.1).sub (A.seq_contDiff p.2))
    ((tsupport_binop_subset (fun u v : ℝ ↦ u - v) (sub_self 0) _ _).trans
      (union_subset (hs p.1) (hs p.2))) hfit hscale (by norm_num)
    ((A.seq_hasCompactSupport p.1).sub (A.seq_hasCompactSupport p.2))

/-- The actual scalar boundary coefficients in the complete real H¹/² carrier. -/
def valueApprox (k : ℕ) : ActualBoundarySobolevScale.B12 Unit :=
  reading (A.seq k) scale (1 / 2) (seq_summable A hs hfit k)

theorem valueApprox_apply (k : ℕ) (p : Unit × ℤ) :
    (valueApprox A hs hfit k).1 p = coeff (A.seq k) scale p.2 0 :=
  reading_apply _ _ _ _ _

include hscale in
theorem valueApprox_cauchy : CauchySeq (valueApprox A hs hfit) :=
  cauchySeq_reading (seq_summable A hs hfit) A.seq_contDiff hs hfit
    (boundary_difference_tendsto A hs hfit hscale)

def valueLimit : ActualBoundarySobolevScale.B12 Unit :=
  (cauchySeq_tendsto_of_complete (valueApprox_cauchy A hs hfit hscale)).choose

theorem valueApprox_tendsto : Tendsto (valueApprox A hs hfit) atTop
    (𝓝 (valueLimit A hs hfit hscale)) :=
  (cauchySeq_tendsto_of_complete (valueApprox_cauchy A hs hfit hscale)).choose_spec

theorem norm_valueLimit_sq_le : ‖valueLimit A hs hfit hscale‖ ^ 2 ≤
    traceConstant scale 1 * firstSourceEnergy f g := by
  apply le_of_tendsto_of_tendsto ((valueApprox_tendsto A hs hfit hscale).norm.pow 2)
    ((firstEnergy_tendsto A).const_mul (traceConstant scale 1))
  filter_upwards [] with k
  change ‖reading _ _ _ _‖ ^ 2 ≤ _
  rw [norm_reading_sq]
  exact boundary_half_le_of_compact (A.seq_contDiff k) (hs k) hfit hscale
    (by norm_num) (A.seq_hasCompactSupport k)

theorem valueApprox_zero_eq (k : ℕ) :
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (valueApprox A hs hfit k) = lineFourier hscale (traceCLM (smoothCore A k)) := by
  apply reading_zero_eq_lineFourier hscale (by norm_num)
  rw [traceCLM_apply]
  exact MemLp.coeFn_toLp _

/-- The fractional construction has exactly the existing weak L² reading. -/
theorem valueLimit_zero_eq :
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (valueLimit A hs hfit hscale) = lineFourier hscale (trace A) := by
  have hleft := (conjugateSymmetricFiniteHsInclusion
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuous.continuousAt.tendsto.comp
      (valueApprox_tendsto A hs hfit hscale)
  have hright := (lineFourier hscale).continuous.continuousAt.tendsto.comp (tendsto_trace A)
  exact tendsto_nhds_unique (hleft.congr (fun k ↦ valueApprox_zero_eq A hs hfit hscale k)) hright

/-- In particular the fractional reading is independent of the first-only
approximation whenever its original value/normal pair agrees almost everywhere. -/
theorem valueLimit_eq_of_ae {F : CoordinatePlane → ℝ} {G : Fin 2 → CoordinatePlane → ℝ}
    (B : Approx F G) {S : ℝ} (hB : ∀ k, tsupport (B.seq k) ⊆ {x | |x 1| ≤ S})
    (hBfit : S < scale * Real.pi)
    (hv : f =ᵐ[volume.restrict upperHalfPlane] F)
    (hn : g 0 =ᵐ[volume.restrict upperHalfPlane] G 0) :
    valueLimit A hs hfit hscale = valueLimit B hB hBfit hscale := by
  apply conjugateSymmetricFiniteHsInclusion_injective (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [valueLimit_zero_eq, valueLimit_zero_eq, trace_congr_ae A B hv hn]

end SteklovLean.HalfSpaceWeakFirstFractionalTrace

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.firstEnergy_sub_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.firstEnergy_sub_tendsto

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.firstEnergy_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.firstEnergy_tendsto

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.boundary_difference_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.boundary_difference_tendsto

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueApprox

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueApprox_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueApprox_apply

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueApprox_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueApprox_cauchy

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueLimit

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueApprox_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueApprox_tendsto

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.norm_valueLimit_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.norm_valueLimit_sq_le

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueApprox_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueApprox_zero_eq

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueLimit_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueLimit_zero_eq

/-- info: 'SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueLimit_eq_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstFractionalTrace.valueLimit_eq_of_ae
