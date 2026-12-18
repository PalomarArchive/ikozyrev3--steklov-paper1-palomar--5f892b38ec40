module

public import SteklovLean.FraserSargentFourierExtensions
public import SteklovLean.FraserSargentFullTraceRank

@[expose] public section

/-! # Genuine angular Fourier modes on the original half-cylinder -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Manifold Bundle MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.FraserSargentFourierModes
open FraserSargentProperEmbedding FraserSargentHalfCylinderCharts
open FraserSargentFourierExtensions FraserSargentFullTraceRank
open FraserSargentLocalThickening FraserSargentParametrization
open HigherCodimensionStandardExteriorFBMS (standardBasis)
open HigherCodimensionImmersionChartConormal
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Cosine and sine are the real and imaginary parts of the genuine
integer Fourier character on the angular quotient. -/
def angular (n : ℕ) (sine : Bool) (θ : AddCircle (2*Real.pi)) : ℝ :=
  if sine then (fourier (n : ℤ) θ).im else (fourier (n : ℤ) θ).re

def angularReading (n : ℕ) (sine : Bool) (θ : ℝ) : ℝ :=
  if sine then Real.sin ((n : ℝ)*θ) else Real.cos ((n : ℝ)*θ)

theorem angular_coe (n : ℕ) (sine : Bool) (θ : ℝ) :
    angular n sine (θ : AddCircle (2*Real.pi)) = angularReading n sine θ := by
  unfold angular angularReading
  rw [fourier_trig]
  cases sine <;> simp only [↓reduceIte, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero,
    Int.cast_natCast]

theorem angular_continuous (n : ℕ) (sine : Bool) : Continuous (angular n sine) := by
  cases sine
  · exact Complex.continuous_re.comp (fourier (n : ℤ)).continuous
  · exact Complex.continuous_im.comp (fourier (n : ℤ)).continuous

/-- The selected extension as a literal function on the actual source. -/
def mode (k N n : ℕ) (T : ℝ) (sine : Bool) (q : HalfCylinder T) : ℝ :=
  extension k N n T (q.1 : ℝ) * angular n sine q.2

def reading (k N n : ℕ) (T : ℝ) (sine : Bool) (x : Model2) : ℝ :=
  extension k N n T (T+x 0) * angularReading n sine (x 1)

theorem extension_contDiff (k N n : ℕ) (T : ℝ) : ContDiff ℝ ∞ (extension k N n T) := by
  unfold extension
  split_ifs <;> fun_prop

theorem reading_contDiff (k N n : ℕ) (T : ℝ) (sine : Bool) :
    ContDiff ℝ ∞ (reading k N n T sine) := by
  unfold reading angularReading
  have h0 : ContDiff ℝ ∞ (fun x : Model2 => T+x 0) := by fun_prop
  have hU := (extension_contDiff k N n T).comp h0
  cases sine <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hU.mul (by fun_prop)

theorem mode_continuous (k N n : ℕ) (T : ℝ) (sine : Bool) :
    Continuous (mode k N n T sine) :=
  ((extension_contDiff k N n T).continuous.comp
    (continuous_subtype_val.comp continuous_fst)).mul
      ((angular_continuous n sine).comp continuous_snd)

theorem mode_boundaryChart_symm (k N n : ℕ) (T a : ℝ) (sine : Bool)
    (p : EuclideanHalfSpace 2) :
    mode k N n T sine ((boundaryChart T a).symm p) =
      reading k N n T sine p.1 := by
  change extension k N n T (T+p.1 0) * angular n sine
    (p.1 1 : AddCircle (2*Real.pi)) = _
  rw [angular_coe]
  rfl

theorem writtenInExtChartAt_mode (k N n : ℕ) (T : ℝ) (sine : Bool)
    (q : HalfCylinder T) (y : Model2) (hy : y ∈ range (𝓡∂ 2)) :
    writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) q (mode k N n T sine) y =
      reading k N n T sine y := by
  have hinv : ((𝓡∂ 2).symm y).1 = y := (𝓡∂ 2).right_inv hy
  change mode k N n T sine
    ((boundaryChart T (exists_boundaryChart T q).choose).symm ((𝓡∂ 2).symm y)) = _
  rw [mode_boundaryChart_symm, hinv]

theorem mode_contMDiff (k N n : ℕ) (T : ℝ) (sine : Bool) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (mode k N n T sine) := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨(mode_continuous k N n T sine).continuousAt, ?_⟩
  have hpoint : extChartAt (𝓡∂ 2) q q ∈ range (𝓡∂ 2) :=
    ⟨chartAt (EuclideanHalfSpace 2) q q, rfl⟩
  exact (reading_contDiff k N n T sine).contDiffAt.contDiffWithinAt.congr
    (fun y hy => writtenInExtChartAt_mode k N n T sine q y hy)
    (writtenInExtChartAt_mode k N n T sine q _ hpoint)

theorem mfderiv_mode_eq (k N n : ℕ) (T : ℝ) (sine : Bool) (q : HalfCylinder T) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (mode k N n T sine) q =
      fderiv ℝ (reading k N n T sine) (extChartAt (𝓡∂ 2) q q) := by
  apply HasMFDerivAt.mfderiv
  refine ⟨(mode_continuous k N n T sine).continuousAt, ?_⟩
  have hpoint : extChartAt (𝓡∂ 2) q q ∈ range (𝓡∂ 2) :=
    ⟨chartAt (EuclideanHalfSpace 2) q q, rfl⟩
  exact ((reading_contDiff k N n T sine).contDiffAt.differentiableAt
    (by simp)).hasFDerivAt.hasFDerivWithinAt.congr
      (fun y hy => writtenInExtChartAt_mode k N n T sine q y hy)
      (writtenInExtChartAt_mode k N n T sine q _ hpoint)

theorem reading_derivative_time (k N n : ℕ) (T : ℝ) (sine : Bool) (x : Model2) :
    fderiv ℝ (reading k N n T sine) x (standardBasis 0) =
      extensionDerivative k N n T (T+x 0) * angularReading n sine (x 1) := by
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)
  let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)
  have hU := (hasDerivAt_extension k N n T (T+x 0)).hasFDerivAt.comp x
    (p0.hasFDerivAt.const_add T)
  simp only [Function.comp_def] at hU
  have hA : DifferentiableAt ℝ (fun y : Model2 => angularReading n sine (y 1)) x := by
    cases sine <;> simp only [angularReading, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  change (fderiv ℝ ((fun y : Model2 => extension k N n T (T+p0 y)) *
    (fun y : Model2 => angularReading n sine (y 1))) x) (standardBasis 0) = _
  rw [(hU.mul hA.hasFDerivAt).fderiv]
  have hAzero : fderiv ℝ (fun y : Model2 => angularReading n sine (y 1)) x
      (standardBasis 0) = 0 := by
    have ha : DifferentiableAt ℝ (angularReading n sine) (x 1) := by
      unfold angularReading
      cases sine <;> simp only [angularReading, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    rw [show (fun y : Model2 => angularReading n sine (y 1)) =
      angularReading n sine ∘ p1 from rfl,
      fderiv_comp x ha p1.differentiableAt, ContinuousLinearMap.comp_apply,
      p1.fderiv]
    simp [p1, standardBasis, FullChartAffineWeakJet.halfSpaceBasis]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    hAzero, smul_zero, add_zero, smul_eq_mul]
  simp [p0, standardBasis, FullChartAffineWeakJet.halfSpaceBasis, mul_comm]

theorem mode_eq_reading_center (k N n : ℕ) (T : ℝ) (sine : Bool) (q : HalfCylinder T) :
    mode k N n T sine q = reading k N n T sine (extChartAt (𝓡∂ 2) q q) := by
  have h := writtenInExtChartAt_mode k N n T sine q (extChartAt (𝓡∂ 2) q q)
    (show extChartAt (𝓡∂ 2) q q ∈ range (𝓡∂ 2) from
      ⟨chartAt (EuclideanHalfSpace 2) q q, rfl⟩)
  change mode k N n T sine ((extChartAt (𝓡∂ 2) q).symm (extChartAt (𝓡∂ 2) q q)) = _ at h
  rw [(extChartAt (𝓡∂ 2) q).left_inv (mem_extChartAt_source q)] at h
  exact h

/-- The computed radial coefficients are now the true geometric conormal
derivatives of these actual globally smooth angular modes. -/
theorem boundary_conormal_mode (k N n : ℕ) (T : ℝ) (sine : Bool)
    (hk : k ≠ 0) (hT : 0 < T) (q : HalfCylinder T)
    (hq : q ∈ (𝓡∂ 2).boundary (HalfCylinder T)) :
    let s := boundaryScale k 1 T
    let hs : s ≠ 0 := (boundaryScale_pos k 1 T one_ne_zero).ne'
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (mode k N n T sine) q
      (conormal (exteriorC2Immersion k 1 s T hk one_ne_zero hs) standardBasis q q) =
      conormalCoefficient k N n T * mode k N n T sine q := by
  dsimp only
  have htime : (q.1 : ℝ) = T := (isBoundaryPoint_iff T q).mp hq
  have h0 : extChartAt (𝓡∂ 2) q q 0 = 0 := by
    change (q.1 : ℝ)-T = 0
    rw [htime, sub_self]
  have hd : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (mode k N n T sine) q (standardBasis 0) =
      extensionDerivative k N n T (T+(extChartAt (𝓡∂ 2) q q) 0) *
        angularReading n sine ((extChartAt (𝓡∂ 2) q q) 1) := by
    rw [mfderiv_mode_eq]
    exact reading_derivative_time k N n T sine (extChartAt (𝓡∂ 2) q q)
  rw [FraserSargentImmersionBoundaryGeometry.conormal_self, map_smul, hd,
    mode_eq_reading_center]
  simp only [smul_eq_mul, htime, h0, add_zero, reading, extension_boundary k N n T hT,
    one_mul]
  unfold conormalCoefficient boundarySpeed
  rw [(hasDerivAt_extension k N n T T).deriv]
  ring

theorem mode_boundary (k N n : ℕ) (T : ℝ) (sine : Bool) (hT : 0 < T)
    (q : HalfCylinder T) (hq : q ∈ (𝓡∂ 2).boundary (HalfCylinder T)) :
    mode k N n T sine q = angular n sine q.2 := by
  have ht := (isBoundaryPoint_iff T q).mp hq
  simp [mode, ht, extension_boundary k N n T hT]

/-- The mode trace is square-integrable for the actual induced metric
boundary measure, without substituting normalized Haar. -/
theorem mode_memLp (k N n : ℕ) (s T : ℝ) (sine : Bool)
    (hk : k ≠ 0) (hs : s ≠ 0) :
    MemLp (mode k N n T sine) 2
      (FraserSargentPhysicalBoundaryL2.boundaryMeasure k 1 s T hk one_ne_zero hs) :=
  ConformalSmoothBoundaryL2.memLp_of_continuous _ _ (mode_continuous k N n T sine)

def modeL2 (k N n : ℕ) (s T : ℝ) (sine : Bool) (hk : k ≠ 0) (hs : s ≠ 0) :
    Lp ℝ 2 (FraserSargentPhysicalBoundaryL2.boundaryMeasure k 1 s T hk one_ne_zero hs) :=
  (mode_memLp k N n s T sine hk hs).toLp (mode k N n T sine)

/-- Changing the cutoff changes the harmonic extension, but each selected
profile still represents exactly the same physical boundary Fourier vector. -/
theorem modeL2_independent_cutoff (k N N' n : ℕ) (s T : ℝ) (sine : Bool)
    (hk : k ≠ 0) (hs : s ≠ 0) (hT : 0 < T) :
    modeL2 k N n s T sine hk hs = modeL2 k N' n s T sine hk hs := by
  apply Lp.ext
  filter_upwards [(mode_memLp k N n s T sine hk hs).coeFn_toLp,
    (mode_memLp k N' n s T sine hk hs).coeFn_toLp,
    FraserSargentPhysicalBoundaryL2.boundaryMeasure_ae_mem k 1 s T hk one_ne_zero hs]
    with q hq hq' hb
  exact hq.trans ((mode_boundary k N n T sine hT q hb).trans
    ((mode_boundary k N' n T sine hT q hb).symm.trans hq'.symm))

end SteklovLean.FraserSargentFourierModes

/-- info: 'SteklovLean.FraserSargentFourierModes.angular_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.angular_coe

/-- info: 'SteklovLean.FraserSargentFourierModes.angular_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.angular_continuous

/-- info: 'SteklovLean.FraserSargentFourierModes.extension_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.extension_contDiff

/-- info: 'SteklovLean.FraserSargentFourierModes.reading_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.reading_contDiff

/-- info: 'SteklovLean.FraserSargentFourierModes.mode_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.mode_continuous

/-- info: 'SteklovLean.FraserSargentFourierModes.mode_boundaryChart_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.mode_boundaryChart_symm

/-- info: 'SteklovLean.FraserSargentFourierModes.writtenInExtChartAt_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.writtenInExtChartAt_mode

/-- info: 'SteklovLean.FraserSargentFourierModes.mode_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.mode_contMDiff

/-- info: 'SteklovLean.FraserSargentFourierModes.mfderiv_mode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.mfderiv_mode_eq

/-- info: 'SteklovLean.FraserSargentFourierModes.reading_derivative_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.reading_derivative_time

/-- info: 'SteklovLean.FraserSargentFourierModes.mode_eq_reading_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.mode_eq_reading_center

/-- info: 'SteklovLean.FraserSargentFourierModes.boundary_conormal_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.boundary_conormal_mode

/-- info: 'SteklovLean.FraserSargentFourierModes.mode_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.mode_boundary

/-- info: 'SteklovLean.FraserSargentFourierModes.mode_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.mode_memLp

/-- info: 'SteklovLean.FraserSargentFourierModes.modeL2_independent_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.modeL2_independent_cutoff

/-- info: 'SteklovLean.FraserSargentFourierModes.modeL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFourierModes.modeL2
