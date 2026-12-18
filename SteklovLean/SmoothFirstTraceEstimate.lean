module

public import SteklovLean.SmoothFirstFourierTrace
public import SteklovLean.BoundaryFourierGraphEstimate

@[expose] public section

/-! # The scalar fractional trace bound in the true first-order L² norm -/
noncomputable section
open Set Function MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.SmoothFirstTraceEstimate
open HalfSpaceW22Extension HalfSpaceW22SeamClosure SmoothBoundaryFourierJet SmoothBoundaryFourierTrace
open SmoothFirstFourierTrace BoundaryFourierGraphEstimate

/-- Exactly the three first-order slots on the closed upper half-plane. -/
def firstSourceEnergy (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ) : ℝ :=
  upperL2Energy f + ∑ i : Fin 2, upperL2Energy (g i)

def traceConstant (scale a : ℝ) : ℝ :=
  (1 + a⁻¹) * (2 * Real.pi * scale)⁻¹ * (1 + scale ^ 2)

theorem traceConstant_nonneg {scale a : ℝ} (hscale : 0 < scale) (ha : 0 ≤ a) :
    0 ≤ traceConstant scale a := by
  unfold traceConstant
  positivity

variable {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
  {R scale a : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
  (hfit : R < scale * Real.pi) (hscale : 0 < scale)

include hf hs hfit hscale in
theorem integral_firstEnergy_le (ha : 0 ≤ a)
    (hv : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i : Fin 2, MemLp (coordDeriv f i) 2 (volume.restrict upperHalfPlane)) :
    (∫ s in (0 : ℝ)..a, firstEnergy f scale s) ≤
      (2 * Real.pi * scale)⁻¹ * (1 + scale ^ 2) * firstSourceEnergy f (coordDeriv f) := by
  have hi := (sliceL2Energy_continuous hf hs hfit).intervalIntegrable (μ := volume) 0 a
  have ht := (sliceL2Energy_continuous (coordDeriv_contDiff hf 1)
    ((coordDeriv_support_subset f 1).trans hs) hfit).intervalIntegrable (μ := volume) 0 a
  have hn := (sliceL2Energy_continuous (coordDeriv_contDiff hf 0)
    ((coordDeriv_support_subset f 0).trans hs) hfit).intervalIntegrable (μ := volume) 0 a
  have he : (∫ s in (0 : ℝ)..a, firstEnergy f scale s) =
      (∫ s in (0 : ℝ)..a, sliceL2Energy f scale s) +
      scale ^ 2 * (∫ s in (0 : ℝ)..a, sliceL2Energy (coordDeriv f 1) scale s) +
      (∫ s in (0 : ℝ)..a, sliceL2Energy (coordDeriv f 0) scale s) := by
    simp only [firstEnergy]
    rw [intervalIntegral.integral_add (hi.add (ht.const_mul _)) hn,
      intervalIntegral.integral_add hi (ht.const_mul _), intervalIntegral.integral_const_mul]
  rw [he]
  calc
    _ ≤ (2 * Real.pi * scale)⁻¹ * upperL2Energy f +
        scale ^ 2 * ((2 * Real.pi * scale)⁻¹ * upperL2Energy (coordDeriv f 1)) +
        (2 * Real.pi * scale)⁻¹ * upperL2Energy (coordDeriv f 0) :=
      add_le_add (add_le_add (integral_sliceL2Energy_le_norm hv hscale ha)
        (mul_le_mul_of_nonneg_left (integral_sliceL2Energy_le_norm (hg 1) hscale ha)
          (sq_nonneg scale))) (integral_sliceL2Energy_le_norm (hg 0) hscale ha)
    _ = (2 * Real.pi * scale)⁻¹ *
        (upperL2Energy f + scale ^ 2 * upperL2Energy (coordDeriv f 1) +
          upperL2Energy (coordDeriv f 0)) := by ring
    _ ≤ (2 * Real.pi * scale)⁻¹ * ((1 + scale ^ 2) * firstSourceEnergy f (coordDeriv f)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [firstSourceEnergy]
      simp only [Fin.sum_univ_two]
      nlinarith [upperL2Energy_nonneg f, upperL2Energy_nonneg (coordDeriv f 0),
        upperL2Energy_nonneg (coordDeriv f 1),
        mul_nonneg (sq_nonneg scale) (upperL2Energy_nonneg f),
        mul_nonneg (sq_nonneg scale) (upperL2Energy_nonneg (coordDeriv f 0))]
    _ = _ := by ring

include hf hs hfit hscale in
/-- A uniform scalar H¹/² estimate with no second-derivative term. -/
theorem boundary_half_le (ha : 0 < a)
    (hv : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i : Fin 2, MemLp (coordDeriv f i) 2 (volume.restrict upperHalfPlane)) :
    (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) ≤
      traceConstant scale a * firstSourceEnergy f (coordDeriv f) := by
  have hc : 0 ≤ 1 + a⁻¹ := by positivity
  have H := mul_le_mul_of_nonneg_left (integral_firstEnergy_le hf hs hfit hscale ha.le hv hg) hc
  exact (boundary_half_le_firstEnergy hf hs hfit ha).trans
    (by simpa only [traceConstant, mul_assoc] using H)

include hf hs hfit hscale in
theorem boundary_half_le_of_compact (ha : 0 < a) (hc : HasCompactSupport f) :
    (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) ≤
      traceConstant scale a * firstSourceEnergy f (coordDeriv f) :=
  boundary_half_le hf hs hfit hscale ha
    ((hf.continuous.memLp_of_hasCompactSupport hc).restrict upperHalfPlane)
    (fun i ↦ ((coordDeriv_contDiff hf i).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply hc (coordinateAxis i))).restrict upperHalfPlane)

end SteklovLean.SmoothFirstTraceEstimate

/-- info: 'SteklovLean.SmoothFirstTraceEstimate.firstSourceEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstTraceEstimate.firstSourceEnergy

/-- info: 'SteklovLean.SmoothFirstTraceEstimate.traceConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstTraceEstimate.traceConstant

/-- info: 'SteklovLean.SmoothFirstTraceEstimate.traceConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstTraceEstimate.traceConstant_nonneg

/-- info: 'SteklovLean.SmoothFirstTraceEstimate.integral_firstEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstTraceEstimate.integral_firstEnergy_le

/-- info: 'SteklovLean.SmoothFirstTraceEstimate.boundary_half_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstTraceEstimate.boundary_half_le

/-- info: 'SteklovLean.SmoothFirstTraceEstimate.boundary_half_le_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFirstTraceEstimate.boundary_half_le_of_compact
