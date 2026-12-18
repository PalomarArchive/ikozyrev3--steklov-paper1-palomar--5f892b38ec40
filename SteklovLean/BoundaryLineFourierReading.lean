module

public import SteklovLean.BoundaryLinePeriodization

@[expose] public section

/-!
# The zero-order Fourier reading of actual line L² traces

Periodization followed by the existing real Fourier isometry defines a
bounded linear reading on line L² classes. For smooth boundary restrictions,
it agrees exactly with the zero-order inclusion of their fractional reading.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff

namespace SteklovLean.BoundaryLineFourierReading

open BoundaryRealL2 BoundaryCircle BoundaryLinePeriodization CircleFourierL2
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open SmoothBoundaryFourierReading SmoothBoundaryFourierJet SmoothBoundarySobolevReading

/-- The actual line L² class of a compact continuous boundary restriction. -/
def smoothBoundaryL2 (f : CoordinatePlane → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    LineL2 := (memLp_boundaryComp hf hc).toLp (fun t ↦ f (boundaryPoint t))

theorem smoothBoundaryL2_coe_ae (f : CoordinatePlane → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    (smoothBoundaryL2 f hf hc : ℝ → ℝ) =ᵐ[volume] fun t ↦ f (boundaryPoint t) :=
  (memLp_boundaryComp hf hc).coeFn_toLp

/-- A single actual circle, in the existing finite-boundary L² carrier. -/
def singleCircle : CircleL2 →L[ℝ] BoundaryL2 Unit :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Unit ↦ CircleL2)).symm.toContinuousLinearMap

theorem singleCircle_apply (v : CircleL2) (p : Unit) : singleCircle v p = v := rfl

/-- Genuine real Fourier analysis after actual line-to-circle periodization. -/
def lineFourier {scale : ℝ} (hscale : 0 < scale) :
    LineL2 →L[ℝ] ConjugateSymmetricFiniteHs Unit 0 :=
  boundaryFourierRealLinearIsometry.toContinuousLinearMap.comp
    (singleCircle.comp (periodize hscale))

theorem lineFourier_apply {scale : ℝ} (hscale : 0 < scale) (v : LineL2) (p : Unit × ℤ) :
    (lineFourier hscale v).1 p = fourierCoeff (complexify (periodize hscale v)) p.2 := by
  change (finiteHsZeroEquivLp Unit).symm (boundaryFourierLp (singleCircle (periodize hscale v))) p = _
  rw [finiteHsZeroEquivLp_symm_apply, boundaryFourierLp_apply, singleCircle_apply,
    circleFourierEquiv_apply]

/-- The Fourier reading uses any actual line representative, almost everywhere. -/
theorem lineFourier_coeff_of_ae {scale : ℝ} (hscale : 0 < scale) (v : LineL2)
    {q : ℝ → ℝ} (hv : (v : ℝ → ℝ) =ᵐ[volume] q) (p : Unit × ℤ) :
    (lineFourier hscale v).1 p =
      fourierCoeff (fun θ ↦ (q (parameter scale θ) : ℂ)) p.2 := by
  rw [lineFourier_apply]
  apply congrFun
  apply fourierCoeff_congr_ae
  have hc := (@RCLike.ofRealCLM ℂ _).coeFn_compLp (periodize hscale v)
  filter_upwards [hc, periodize_coe_ae hscale v hv] with θ hc hθ
  exact hc.trans (congrArg (fun t : ℝ ↦ (t : ℂ)) hθ)

/-- The actual smooth line restriction reads exactly the circleSlice
coefficients already used in the fractional estimates. -/
theorem lineFourier_boundary_coeff {scale : ℝ} (hscale : 0 < scale) (v : LineL2)
    {f : CoordinatePlane → ℝ}
    (hv : (v : ℝ → ℝ) =ᵐ[volume] fun t ↦ f (boundaryPoint t)) (p : Unit × ℤ) :
    (lineFourier hscale v).1 p = coeff f scale p.2 0 := by
  rw [lineFourier_coeff_of_ae hscale v hv]
  change fourierCoeff _ p.2 = fourierCoeff (circleSlice f scale 0) p.2
  congr 1
  funext θ
  change (f (boundaryPoint (parameter scale θ)) : ℂ) =
    (f (cle.symm (0, parameter scale θ)) : ℂ)
  rw [cle_symm_zero_snd]

/-- Inclusion of a genuine fractional smooth reading is exactly the
bounded linear Fourier reading of its actual line L² class. -/
theorem reading_zero_eq_lineFourier {scale s : ℝ} (hscale : 0 < scale) (hs : 0 ≤ s)
    (f : CoordinatePlane → ℝ)
    (hsum : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖coeff f scale n 0‖ ^ 2)
    (v : LineL2) (hv : (v : ℝ → ℝ) =ᵐ[volume] fun t ↦ f (boundaryPoint t)) :
    conjugateSymmetricFiniteHsInclusion hs (reading f scale s hsum) = lineFourier hscale v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [] with p
  rw [conjugateSymmetricFiniteHsInclusion_apply_coeff, reading_apply,
    lineFourier_boundary_coeff hscale v hv]

/-- Real Fourier synthesis recovers the actual periodized L² class. -/
theorem synthesis_lineFourier {scale : ℝ} (hscale : 0 < scale) (v : LineL2) :
    (boundaryFourierRealEquiv (κ := Unit)).symm (lineFourier hscale v) =
      singleCircle (periodize hscale v) := by
  change (boundaryFourierRealEquiv (κ := Unit)).symm
    ((boundaryFourierRealEquiv (κ := Unit)) (singleCircle (periodize hscale v))) = _
  exact (boundaryFourierRealEquiv (κ := Unit)).symm_apply_apply _

/-- info: 'SteklovLean.BoundaryLineFourierReading.synthesis_lineFourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms synthesis_lineFourier

/-- info: 'SteklovLean.BoundaryLineFourierReading.smoothBoundaryL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothBoundaryL2

/-- info: 'SteklovLean.BoundaryLineFourierReading.smoothBoundaryL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothBoundaryL2_coe_ae

/-- info: 'SteklovLean.BoundaryLineFourierReading.singleCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleCircle

/-- info: 'SteklovLean.BoundaryLineFourierReading.singleCircle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleCircle_apply

/-- info: 'SteklovLean.BoundaryLineFourierReading.lineFourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineFourier

/-- info: 'SteklovLean.BoundaryLineFourierReading.lineFourier_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineFourier_apply

/-- info: 'SteklovLean.BoundaryLineFourierReading.lineFourier_coeff_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineFourier_coeff_of_ae

/-- info: 'SteklovLean.BoundaryLineFourierReading.lineFourier_boundary_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineFourier_boundary_coeff

/-- info: 'SteklovLean.BoundaryLineFourierReading.reading_zero_eq_lineFourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reading_zero_eq_lineFourier

end SteklovLean.BoundaryLineFourierReading
