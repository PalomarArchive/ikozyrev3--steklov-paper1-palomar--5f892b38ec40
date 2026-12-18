module

public import SteklovLean.BoundaryFourierEnergyTransport

@[expose] public section

/-!
# Fractional boundary estimates in terms of the actual interior L² jet

The normalized angular energy is bounded by the seven upper-half-plane L²
slots. The constant is independent of the scalar and hence applies uniformly
to differences of the geometric smooth approximations.
-/

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.BoundaryFourierGraphEstimate

open HalfSpaceW22Extension HalfSpaceMollifierApprox SmoothBoundaryFourierJet
open SmoothBoundaryFourierTrace BoundaryFourierEnergyTransport

def upperL2Energy (f : CoordinatePlane → ℝ) : ℝ :=
  (eLpNorm f 2 (volume.restrict upperHalfPlane)).toReal ^ 2

theorem upperL2Energy_nonneg (f : CoordinatePlane → ℝ) : 0 ≤ upperL2Energy f := sq_nonneg _

theorem upperL2Energy_eq_integral {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane)) :
    upperL2Energy f = ∫ x in upperHalfPlane, f x ^ 2 :=
  toReal_eLpNorm_sq hf

/-- One scalar, two first derivatives and four second derivatives, all
on the same upper-half-plane measure. -/
def upperJetEnergy (f : CoordinatePlane → ℝ) : ℝ :=
  upperL2Energy f + (∑ i : Fin 2, upperL2Energy (coordDeriv f i)) +
    ∑ i : Fin 2, ∑ j : Fin 2, upperL2Energy (coordDeriv (coordDeriv f i) j)

def weightedUpperEnergy (f : CoordinatePlane → ℝ) (scale : ℝ) : ℝ :=
  upperL2Energy f + 2 * scale ^ 2 * upperL2Energy (coordDeriv f 1) +
    scale ^ 4 * upperL2Energy (coordDeriv (coordDeriv f 1) 1) +
    upperL2Energy (coordDeriv f 0) +
    scale ^ 2 * upperL2Energy (coordDeriv (coordDeriv f 0) 1) +
    upperL2Energy (coordDeriv (coordDeriv f 0) 0)

theorem weightedUpperEnergy_le (f : CoordinatePlane → ℝ) (scale : ℝ) :
    weightedUpperEnergy f scale ≤ (1 + scale ^ 2) ^ 2 * upperJetEnergy f := by
  let C := (1 + scale ^ 2) ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  have h1 : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg scale]
  have h2 : 2 * scale ^ 2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg (scale ^ 2)]
  have h4 : scale ^ 4 ≤ C := by dsimp [C]; nlinarith [sq_nonneg scale]
  have hsq : scale ^ 2 ≤ C := by nlinarith [sq_nonneg scale]
  have hb (c : ℝ) (hc : c ≤ C) (g : CoordinatePlane → ℝ) :
      c * upperL2Energy g ≤ C * upperL2Energy g :=
    mul_le_mul_of_nonneg_right hc (upperL2Energy_nonneg g)
  have hv : upperL2Energy f ≤ C * upperL2Energy f := by simpa using hb 1 h1 f
  have hn : upperL2Energy (coordDeriv f 0) ≤ C * upperL2Energy (coordDeriv f 0) := by
    simpa using hb 1 h1 (coordDeriv f 0)
  have hnn : upperL2Energy (coordDeriv (coordDeriv f 0) 0) ≤
      C * upperL2Energy (coordDeriv (coordDeriv f 0) 0) := by
    simpa using hb 1 h1 (coordDeriv (coordDeriv f 0) 0)
  calc
    weightedUpperEnergy f scale ≤
        C * upperL2Energy f + C * upperL2Energy (coordDeriv f 1) +
        C * upperL2Energy (coordDeriv (coordDeriv f 1) 1) + C * upperL2Energy (coordDeriv f 0) +
        C * upperL2Energy (coordDeriv (coordDeriv f 0) 1) +
        C * upperL2Energy (coordDeriv (coordDeriv f 0) 0) :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hv
        (hb _ h2 _)) (hb _ h4 _)) hn) (hb _ hsq _)) hnn
    _ ≤ C * upperJetEnergy f := by
      have h10 := mul_nonneg hC (upperL2Energy_nonneg (coordDeriv (coordDeriv f 1) 0))
      simp only [upperJetEnergy, Fin.sum_univ_two]
      nlinarith

theorem integral_sliceL2Energy_le_norm {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    {scale a : ℝ} (hscale : 0 < scale) (ha : 0 ≤ a) :
    (∫ s in (0 : ℝ)..a, sliceL2Energy f scale s) ≤
      (2 * Real.pi * scale)⁻¹ * upperL2Energy f := by
  rw [upperL2Energy_eq_integral hf]
  exact integral_sliceL2Energy_le_upper hf hscale ha

variable {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
  {R scale a : ℝ} (hs : tsupport f ⊆ {x | |x 1| ≤ R})
  (hfit : R < scale * Real.pi) (hscale : 0 < scale) (ha : 0 ≤ a)
  (hv : MemLp f 2 (volume.restrict upperHalfPlane))
  (hg : ∀ i : Fin 2, MemLp (coordDeriv f i) 2 (volume.restrict upperHalfPlane))
  (hh : ∀ i j : Fin 2, MemLp (coordDeriv (coordDeriv f i) j) 2 (volume.restrict upperHalfPlane))

include hf hs hfit hscale ha hv hg hh in
/-- Exact weighted interior comparison, retaining the true scaling factors. -/
theorem integral_coordinateEnergy_le_weighted :
    (∫ s in (0 : ℝ)..a, coordinateEnergy f scale s) ≤
      (2 * Real.pi * scale)⁻¹ * weightedUpperEnergy f scale := by
  have hA := (sliceL2Energy_continuous hf hs hfit).intervalIntegrable (μ := volume) 0 a
  have h1 := (sliceL2Energy_continuous (coordDeriv_contDiff hf 1)
    ((coordDeriv_support_subset f 1).trans hs) hfit).intervalIntegrable (μ := volume) 0 a
  have h11 := (sliceL2Energy_continuous (coordDeriv_contDiff (coordDeriv_contDiff hf 1) 1)
    ((coordDeriv_support_subset (coordDeriv f 1) 1).trans
      ((coordDeriv_support_subset f 1).trans hs)) hfit).intervalIntegrable (μ := volume) 0 a
  have hn := (sliceL2Energy_continuous (coordDeriv_contDiff hf 0)
    ((coordDeriv_support_subset f 0).trans hs) hfit).intervalIntegrable (μ := volume) 0 a
  have hn1 := (sliceL2Energy_continuous (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 1)
    ((coordDeriv_support_subset (coordDeriv f 0) 1).trans
      ((coordDeriv_support_subset f 0).trans hs)) hfit).intervalIntegrable (μ := volume) 0 a
  have hnn := (sliceL2Energy_continuous (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
    ((coordDeriv_support_subset (coordDeriv f 0) 0).trans
      ((coordDeriv_support_subset f 0).trans hs)) hfit).intervalIntegrable (μ := volume) 0 a
  have hB := h1.const_mul (2 * scale ^ 2)
  have hC := h11.const_mul (scale ^ 4)
  have hE := hn1.const_mul (scale ^ 2)
  have he : (∫ s in (0 : ℝ)..a, coordinateEnergy f scale s) =
      (∫ s in (0 : ℝ)..a, sliceL2Energy f scale s) +
      2 * scale ^ 2 * (∫ s in (0 : ℝ)..a, sliceL2Energy (coordDeriv f 1) scale s) +
      scale ^ 4 * (∫ s in (0 : ℝ)..a, sliceL2Energy (coordDeriv (coordDeriv f 1) 1) scale s) +
      (∫ s in (0 : ℝ)..a, sliceL2Energy (coordDeriv f 0) scale s) +
      scale ^ 2 * (∫ s in (0 : ℝ)..a, sliceL2Energy (coordDeriv (coordDeriv f 0) 1) scale s) +
      (∫ s in (0 : ℝ)..a, sliceL2Energy (coordDeriv (coordDeriv f 0) 0) scale s) := by
    simp only [coordinateEnergy]
    rw [intervalIntegral.integral_add ((((hA.add hB).add hC).add hn).add hE) hnn,
      intervalIntegral.integral_add (((hA.add hB).add hC).add hn) hE,
      intervalIntegral.integral_add ((hA.add hB).add hC) hn,
      intervalIntegral.integral_add (hA.add hB) hC, intervalIntegral.integral_add hA hB]
    simp only [intervalIntegral.integral_const_mul]
  rw [he]
  calc
    _ ≤ (2 * Real.pi * scale)⁻¹ * upperL2Energy f +
        2 * scale ^ 2 * ((2 * Real.pi * scale)⁻¹ * upperL2Energy (coordDeriv f 1)) +
        scale ^ 4 * ((2 * Real.pi * scale)⁻¹ * upperL2Energy (coordDeriv (coordDeriv f 1) 1)) +
        (2 * Real.pi * scale)⁻¹ * upperL2Energy (coordDeriv f 0) +
        scale ^ 2 * ((2 * Real.pi * scale)⁻¹ * upperL2Energy (coordDeriv (coordDeriv f 0) 1)) +
        (2 * Real.pi * scale)⁻¹ * upperL2Energy (coordDeriv (coordDeriv f 0) 0) := by
      gcongr
      · exact integral_sliceL2Energy_le_norm hv hscale ha
      · exact integral_sliceL2Energy_le_norm (hg 1) hscale ha
      · exact integral_sliceL2Energy_le_norm (hh 1 1) hscale ha
      · exact integral_sliceL2Energy_le_norm (hg 0) hscale ha
      · exact integral_sliceL2Energy_le_norm (hh 0 1) hscale ha
      · exact integral_sliceL2Energy_le_norm (hh 0 0) hscale ha
    _ = _ := by unfold weightedUpperEnergy; ring

include hf hs hfit hscale ha hv hg hh in
/-- One scalar-independent constant controls the full seven-slot graph energy. -/
theorem integral_coordinateEnergy_le_graph :
    (∫ s in (0 : ℝ)..a, coordinateEnergy f scale s) ≤
      ((2 * Real.pi * scale)⁻¹ * (1 + scale ^ 2) ^ 2) * upperJetEnergy f := by
  have h := integral_coordinateEnergy_le_weighted hf hs hfit hscale ha hv hg hh
  calc
    _ ≤ (2 * Real.pi * scale)⁻¹ * weightedUpperEnergy f scale := h
    _ ≤ (2 * Real.pi * scale)⁻¹ * ((1 + scale ^ 2) ^ 2 * upperJetEnergy f) :=
      mul_le_mul_of_nonneg_left (weightedUpperEnergy_le f scale) (by positivity)
    _ = _ := by ring

def graphTraceConstant (scale a : ℝ) : ℝ :=
  (1 + a⁻¹) * (2 * Real.pi * scale)⁻¹ * (1 + scale ^ 2) ^ 2

theorem graphTraceConstant_pos {scale a : ℝ} (hscale : 0 < scale) (ha : 0 < a) :
    0 < graphTraceConstant scale a := by
  unfold graphTraceConstant
  positivity

def GraphBoundaryEstimates (f : CoordinatePlane → ℝ) (scale a : ℝ) : Prop :=
  Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) ∧
  Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
    ‖coeff (coordDeriv f 0) scale n 0‖ ^ 2) ∧
  (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) ≤
    graphTraceConstant scale a * upperJetEnergy f ∧
  (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖coeff (coordDeriv f 0) scale n 0‖ ^ 2) ≤
    graphTraceConstant scale a * upperJetEnergy f

include hf hs hfit hscale hv hg hh in
/-- The smooth value trace estimate now uses the actual interior graph norm. -/
theorem boundary_three_halves_le_graph (ha' : 0 < a) :
    (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖coeff f scale n 0‖ ^ 2) ≤
      graphTraceConstant scale a * upperJetEnergy f := by
  have hb := (boundary_estimates hf hs hfit ha').2.2.1
  refine hb.trans ?_
  calc
    _ ≤ (1 + a⁻¹) * (((2 * Real.pi * scale)⁻¹ * (1 + scale ^ 2) ^ 2) * upperJetEnergy f) :=
      mul_le_mul_of_nonneg_left
        (integral_coordinateEnergy_le_graph hf hs hfit hscale ha'.le hv hg hh) (by positivity)
    _ = _ := by unfold graphTraceConstant; ring

include hf hs hfit hscale hv hg hh in
/-- The smooth normal trace has the same graph-norm constant. -/
theorem boundary_normal_half_le_graph (ha' : 0 < a) :
    (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖coeff (coordDeriv f 0) scale n 0‖ ^ 2) ≤
      graphTraceConstant scale a * upperJetEnergy f := by
  have hb := (boundary_estimates hf hs hfit ha').2.2.2
  refine hb.trans ?_
  calc
    _ ≤ (1 + a⁻¹) * (((2 * Real.pi * scale)⁻¹ * (1 + scale ^ 2) ^ 2) * upperJetEnergy f) :=
      mul_le_mul_of_nonneg_left
        (integral_coordinateEnergy_le_graph hf hs hfit hscale ha'.le hv hg hh) (by positivity)
    _ = _ := by unfold graphTraceConstant; ring

include hf hs hfit hscale hv hg hh in
theorem boundary_graph_estimates (ha' : 0 < a) : GraphBoundaryEstimates f scale a := by
  have hb := boundary_estimates hf hs hfit ha'
  exact ⟨hb.1, hb.2.1, boundary_three_halves_le_graph hf hs hfit hscale hv hg hh ha',
    boundary_normal_half_le_graph hf hs hfit hscale hv hg hh ha'⟩

include hf hs hfit hscale in
/-- Compact smooth approximation supplies all seven L² premises automatically. -/
theorem boundary_graph_estimates_of_compact (hfc : HasCompactSupport f) (ha' : 0 < a) :
    GraphBoundaryEstimates f scale a := by
  have hmem {g : CoordinatePlane → ℝ} (hc : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) :
      MemLp g 2 (volume.restrict upperHalfPlane) :=
    (hc.continuous.memLp_of_hasCompactSupport hcs).restrict upperHalfPlane
  have hdc (i : Fin 2) : HasCompactSupport (coordDeriv f i) :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hfc (HalfSpaceW22SeamClosure.coordinateAxis i)
  apply boundary_graph_estimates hf hs hfit hscale (hmem hf hfc)
    (fun i ↦ hmem (coordDeriv_contDiff hf i) (hdc i)) _ ha'
  intro i j
  exact hmem (coordDeriv_contDiff (coordDeriv_contDiff hf i) j)
    (EuclideanClosable.hasCompactSupport_fderiv_apply (hdc i) (HalfSpaceW22SeamClosure.coordinateAxis j))

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.upperL2Energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperL2Energy

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.upperL2Energy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperL2Energy_nonneg

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.upperL2Energy_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperL2Energy_eq_integral

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.upperJetEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperJetEnergy

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.weightedUpperEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedUpperEnergy

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.weightedUpperEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedUpperEnergy_le

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.integral_sliceL2Energy_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_sliceL2Energy_le_norm

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.integral_coordinateEnergy_le_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_coordinateEnergy_le_weighted

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.integral_coordinateEnergy_le_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_coordinateEnergy_le_graph

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.graphTraceConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graphTraceConstant

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.graphTraceConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graphTraceConstant_pos

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.GraphBoundaryEstimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphBoundaryEstimates

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.boundary_three_halves_le_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_three_halves_le_graph

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.boundary_normal_half_le_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_normal_half_le_graph

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.boundary_graph_estimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_graph_estimates

/-- info: 'SteklovLean.BoundaryFourierGraphEstimate.boundary_graph_estimates_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_graph_estimates_of_compact

end SteklovLean.BoundaryFourierGraphEstimate
