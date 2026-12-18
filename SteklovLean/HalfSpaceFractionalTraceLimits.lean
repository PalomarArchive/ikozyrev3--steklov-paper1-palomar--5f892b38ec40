module

public import SteklovLean.SmoothBoundarySobolevReading

@[expose] public section

/-!
# Fractional boundary limits from genuine interior smooth density

For an actual interior approximation with a common tangential support strip,
the proved graph estimates construct real H³/² value and H¹/² normal readings.
They are Cauchy and converge in the complete coefficient Sobolev carriers.
Their bounds involve the seven original interior L² slots. No boundary limit,
Fourier regularity, summability, or trace estimate is an input.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff

namespace SteklovLean.HalfSpaceFractionalTraceLimits

open HalfSpaceW22Extension HalfSpaceInwardMollifier SmoothBoundaryFourierJet
open BoundaryFourierGraphEstimate HalfSpaceGraphCauchy SmoothBoundarySobolevReading
open BoundaryCircle

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (A : InteriorApprox f g h)
  {R scale : ℝ} (hs : ∀ k, tsupport (A.seq k) ⊆ {x | |x 1| ≤ R})
  (hfit : R < scale * Real.pi) (hscale : 0 < scale)

include hs hfit hscale in
public theorem seq_estimate (k : ℕ) : GraphBoundaryEstimates (A.seq k) scale 1 :=
  boundary_graph_estimates_of_compact (A.seq_contDiff k) (hs k) hfit hscale
    (A.seq_hasCompactSupport k) (by norm_num)

include hs hfit hscale in
private theorem difference_estimate (k l : ℕ) :
    GraphBoundaryEstimates (A.seq k - A.seq l) scale 1 := by
  apply boundary_graph_estimates_of_compact
    ((A.seq_contDiff k).sub (A.seq_contDiff l)) _ hfit hscale
    ((A.seq_hasCompactSupport k).sub (A.seq_hasCompactSupport l)) (by norm_num)
  exact (tsupport_binop_subset (fun u v : ℝ ↦ u - v) (sub_self 0) _ _).trans
    (union_subset (hs k) (hs l))

/-- The real H³/² reading of the actual smooth value trace. -/
def valueApprox (k : ℕ) : ActualBoundarySobolevScale.B32 Unit :=
  reading (A.seq k) scale (3 / 2) (seq_estimate A hs hfit hscale k).1

/-- The real H¹/² reading of the actual smooth normal derivative. -/
def normalApprox (k : ℕ) : ActualBoundarySobolevScale.B12 Unit :=
  reading (coordDeriv (A.seq k) 0) scale (1 / 2) (seq_estimate A hs hfit hscale k).2.1

theorem valueApprox_apply (k : ℕ) (p : Unit × ℤ) :
    (valueApprox A hs hfit hscale k).1 p = coeff (A.seq k) scale p.2 0 :=
  reading_apply _ _ _ _ _

theorem normalApprox_apply (k : ℕ) (p : Unit × ℤ) :
    (normalApprox A hs hfit hscale k).1 p = coeff (coordDeriv (A.seq k) 0) scale p.2 0 :=
  reading_apply _ _ _ _ _

theorem valueApprox_cauchy : CauchySeq (valueApprox A hs hfit hscale) := by
  exact cauchySeq_reading (fun k ↦ (seq_estimate A hs hfit hscale k).1)
    A.seq_contDiff hs hfit
    (boundary_difference_energies_tendsto A (difference_estimate A hs hfit hscale)).1

theorem normalApprox_cauchy : CauchySeq (normalApprox A hs hfit hscale) := by
  have he := (boundary_difference_energies_tendsto A
    (difference_estimate A hs hfit hscale)).2
  simp_rw [coordDeriv_sub (A.seq_contDiff _) (A.seq_contDiff _)] at he
  exact cauchySeq_reading (fun k ↦ (seq_estimate A hs hfit hscale k).2.1)
    (fun k ↦ coordDeriv_contDiff (A.seq_contDiff k) 0)
    (fun k ↦ (coordDeriv_support_subset _ 0).trans (hs k)) hfit he

/-- The fractional value limit exists by completeness of the real carrier. -/
def valueLimit : ActualBoundarySobolevScale.B32 Unit :=
  (cauchySeq_tendsto_of_complete (valueApprox_cauchy A hs hfit hscale)).choose

/-- The fractional normal limit exists by the same complete-carrier argument. -/
def normalLimit : ActualBoundarySobolevScale.B12 Unit :=
  (cauchySeq_tendsto_of_complete (normalApprox_cauchy A hs hfit hscale)).choose

theorem valueApprox_tendsto : Tendsto (valueApprox A hs hfit hscale) atTop
    (𝓝 (valueLimit A hs hfit hscale)) :=
  (cauchySeq_tendsto_of_complete (valueApprox_cauchy A hs hfit hscale)).choose_spec

theorem normalApprox_tendsto : Tendsto (normalApprox A hs hfit hscale) atTop
    (𝓝 (normalLimit A hs hfit hscale)) :=
  (cauchySeq_tendsto_of_complete (normalApprox_cauchy A hs hfit hscale)).choose_spec

/-- Coefficients of the genuine smooth traces converge to those of the limit. -/
theorem value_coeff_tendsto (n : ℤ) :
    Tendsto (fun k ↦ coeff (A.seq k) scale n 0) atTop
      (𝓝 ((valueLimit A hs hfit hscale).1 ((), n))) := by
  have H := (((finiteHsEvalCLM (s := (3 / 2 : ℝ)) ((), n)).continuous.comp
    continuous_subtype_val).tendsto (valueLimit A hs hfit hscale)).comp
      (valueApprox_tendsto A hs hfit hscale)
  simpa only [comp_def, finiteHsEvalCLM_apply, valueApprox_apply] using H

theorem normal_coeff_tendsto (n : ℤ) :
    Tendsto (fun k ↦ coeff (coordDeriv (A.seq k) 0) scale n 0) atTop
      (𝓝 ((normalLimit A hs hfit hscale).1 ((), n))) := by
  have H := (((finiteHsEvalCLM (s := (1 / 2 : ℝ)) ((), n)).continuous.comp
    continuous_subtype_val).tendsto (normalLimit A hs hfit hscale)).comp
      (normalApprox_tendsto A hs hfit hscale)
  simpa only [comp_def, finiteHsEvalCLM_apply, normalApprox_apply] using H

/-- The original seven L² slots, before any boundary construction. -/
def sourceEnergy (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) : ℝ :=
  upperL2Energy f + ∑ i : Fin 2, upperL2Energy (g i) +
    ∑ i : Fin 2, ∑ j : Fin 2, upperL2Energy (h i j)

/-- Restriction to the upper half-plane decreases the squared L² norm,
including for any almost-everywhere representative of the original class. -/
theorem upperL2Energy_le_norm_sq (v : Lp ℝ 2 (volume : Measure CoordinatePlane))
    {q : CoordinatePlane → ℝ} (hv : (v : CoordinatePlane → ℝ) =ᵐ[volume] q) :
    upperL2Energy q ≤ ‖v‖ ^ 2 := by
  have he : eLpNorm q 2 (volume.restrict upperHalfPlane) ≤ eLpNorm v 2 volume := by
    rw [eLpNorm_congr_ae hv]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  rw [upperL2Energy, Lp.norm_def]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) he) 2

/-- The weak-source energy is bounded by its seven original full-plane
L² classes. Only the scalar may be read through an alternate representative. -/
theorem sourceEnergy_le_norms
    (v : Lp ℝ 2 (volume : Measure CoordinatePlane))
    (g : Fin 2 → Lp ℝ 2 (volume : Measure CoordinatePlane))
    (h : Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure CoordinatePlane))
    {q : CoordinatePlane → ℝ} (hv : (v : CoordinatePlane → ℝ) =ᵐ[volume] q) :
    sourceEnergy q (fun i ↦ g i) (fun i j ↦ h i j) ≤
      ‖v‖ ^ 2 + ∑ i : Fin 2, ‖g i‖ ^ 2 + ∑ i : Fin 2, ∑ j : Fin 2, ‖h i j‖ ^ 2 := by
  exact add_le_add
    (add_le_add (upperL2Energy_le_norm_sq v hv)
      (Finset.sum_le_sum (fun i _ ↦ upperL2Energy_le_norm_sq (g i) Filter.EventuallyEq.rfl)))
    (Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum
      (fun j _ ↦ upperL2Energy_le_norm_sq (h i j) Filter.EventuallyEq.rfl)))

private theorem energy_tendsto {u : ℕ → CoordinatePlane → ℝ} {v : CoordinatePlane → ℝ}
    (hu : ∀ k, MemLp (u k) 2 (volume.restrict upperHalfPlane))
    (hv : MemLp v 2 (volume.restrict upperHalfPlane))
    (hc : Tendsto (fun k ↦ (eLpNorm (fun x ↦ u k x - v x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun k ↦ upperL2Energy (u k)) atTop (𝓝 (upperL2Energy v)) := by
  have H : Tendsto (fun k ↦ (hu k).toLp (u k)) atTop (𝓝 (hv.toLp v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [← MemLp.toLp_sub, Lp.norm_toLp]
    exact hc
  simpa only [upperL2Energy, Lp.norm_toLp] using H.norm.pow 2

/-- The smooth graph energies converge to the energy of the original weak jet. -/
theorem upperJetEnergy_tendsto : Tendsto (fun k ↦ upperJetEnergy (A.seq k)) atTop
    (𝓝 (sourceEnergy f g h)) := by
  have hv := energy_tendsto (fun k ↦ (seq_jet_memLp A k).1) A.value_memLp A.tendsto_value
  have hg (i : Fin 2) := energy_tendsto (fun k ↦ (seq_jet_memLp A k).2.1 i)
    (A.first_memLp i) (A.tendsto_first i)
  have hh (i j : Fin 2) := energy_tendsto (fun k ↦ (seq_jet_memLp A k).2.2 i j)
    (A.second_memLp i j) (A.tendsto_second i j)
  exact (hv.add (tendsto_finsetSum Finset.univ (fun i _ ↦ hg i))).add
    (tendsto_finsetSum Finset.univ
      (fun i _ ↦ tendsto_finsetSum Finset.univ (fun j _ ↦ hh i j)))

/-- The fractional value bound survives passage to the actual weak limit. -/
theorem norm_valueLimit_sq_le : ‖valueLimit A hs hfit hscale‖ ^ 2 ≤
    graphTraceConstant scale 1 * sourceEnergy f g h := by
  apply le_of_tendsto_of_tendsto ((valueApprox_tendsto A hs hfit hscale).norm.pow 2)
    ((upperJetEnergy_tendsto A).const_mul (graphTraceConstant scale 1))
  filter_upwards [] with k
  change ‖reading _ _ _ _‖ ^ 2 ≤ _
  rw [norm_reading_sq]
  exact (seq_estimate A hs hfit hscale k).2.2.1

/-- The fractional normal bound uses the same original seven-slot energy. -/
theorem norm_normalLimit_sq_le : ‖normalLimit A hs hfit hscale‖ ^ 2 ≤
    graphTraceConstant scale 1 * sourceEnergy f g h := by
  apply le_of_tendsto_of_tendsto ((normalApprox_tendsto A hs hfit hscale).norm.pow 2)
    ((upperJetEnergy_tendsto A).const_mul (graphTraceConstant scale 1))
  filter_upwards [] with k
  change ‖reading _ _ _ _‖ ^ 2 ≤ _
  rw [norm_reading_sq]
  exact (seq_estimate A hs hfit hscale k).2.2.2

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.valueApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueApprox

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.normalApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalApprox

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.valueApprox_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueApprox_apply

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.normalApprox_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalApprox_apply

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.valueApprox_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueApprox_cauchy

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.normalApprox_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalApprox_cauchy

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.valueLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueLimit

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.normalLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalLimit

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.valueApprox_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueApprox_tendsto

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.normalApprox_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalApprox_tendsto

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.value_coeff_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_coeff_tendsto

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.normal_coeff_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_coeff_tendsto

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.sourceEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sourceEnergy

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.upperL2Energy_le_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperL2Energy_le_norm_sq

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.sourceEnergy_le_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sourceEnergy_le_norms

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.upperJetEnergy_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperJetEnergy_tendsto

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.norm_valueLimit_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_valueLimit_sq_le

/-- info: 'SteklovLean.HalfSpaceFractionalTraceLimits.norm_normalLimit_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_normalLimit_sq_le

end SteklovLean.HalfSpaceFractionalTraceLimits
