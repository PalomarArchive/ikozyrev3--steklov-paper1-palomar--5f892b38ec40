module

public import SteklovLean.FlatEndDataMap

@[expose] public section

/-!
# Exact consequences of vanishing flat-end data

This extension closes the algebraic link between the exact six-coefficient flat data map and its
low modes. It deliberately makes no claim about higher modes: the data map does not record their
growing coefficients, which in the paper are excluded by weighted `W^(2,2)` membership rather
than by `q = 0` itself.
-/

noncomputable section

namespace SteklovLean.FlatEndDataClosure

open SteklovLean.CylindricalEnd
open SteklovLean.HalfLine (InWeighted)
open SteklovLean.EndDecay
open SteklovLean.EndAsymptoticData
open SteklovLean.FlatEndDataMap

/-- Vanishing flat-model asymptotic data is exactly vanishing of the two zero-root coefficients
and the four root-one coefficients. -/
theorem dataMap_eq_zero_iff (u : FullCircleModes) :
    dataMap u = 0 ↔
      deriv (u.1 0) 0 = 0 ∧
      growCoeff 1 (u.1 1) = 0 ∧
      growCoeff 1 (u.1 2) = 0 ∧
      u.1 0 0 = 0 ∧
      decayCoeff 1 (u.1 1) = 0 ∧
      decayCoeff 1 (u.1 2) = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := congrFun (congrArg Prod.fst h) 0
      simpa [dataMap, ofPaperCoeffs] using h0
    · have h1 := congrFun (congrArg Prod.fst h) 1
      simpa [dataMap, ofPaperCoeffs] using h1
    · have h2 := congrFun (congrArg Prod.fst h) 2
      simpa [dataMap, ofPaperCoeffs] using h2
    · have h0 := congrFun (congrArg Prod.snd h) 0
      simpa [dataMap, ofPaperCoeffs] using h0
    · have h1 := congrFun (congrArg Prod.snd h) 1
      simpa [dataMap, ofPaperCoeffs] using h1
    · have h2 := congrFun (congrArg Prod.snd h) 2
      simpa [dataMap, ofPaperCoeffs] using h2
  · rintro ⟨h0d, h1g, h2g, h0v, h1d, h2d⟩
    apply Prod.ext <;> funext i <;> fin_cases i
    · simpa [dataMap, ofPaperCoeffs] using h0d
    · simpa [dataMap, ofPaperCoeffs] using h1g
    · simpa [dataMap, ofPaperCoeffs] using h2g
    · simpa [dataMap, ofPaperCoeffs] using h0v
    · simpa [dataMap, ofPaperCoeffs] using h1d
    · simpa [dataMap, ofPaperCoeffs] using h2d

/-- For a supplied smooth flat harmonic Fourier field, vanishing of all six flat model data
coordinates is exactly vanishing of the corresponding zero- and first-mode coefficient data.
This is not the paper's three-coordinate geometric extraction condition: it is a flat-model
description of the stronger `dataMap = 0` premise used by the tail theorem. -/
theorem dataMap_fullCircleModesOfFourierModel_eq_zero_iff
    (u ut utt : ℝ → AddCircle (2 * Real.pi) → ℂ)
    (hdata : ∀ n t,
      HasDerivAt (fun s ↦ fourierCoeff (u s) n) (fourierCoeff (ut t) n) t ∧
      HasDerivAt (fun s ↦ fourierCoeff (ut s) n) (fourierCoeff (utt t) n) t ∧
      fourierCoeff (utt t) n = (n : ℂ) ^ 2 * fourierCoeff (u t) n) :
    dataMap (fullCircleModesOfFourierModel u ut utt hdata) = 0 ↔
      deriv (fun t ↦ (fourierCoeff (u t) 0).re) 0 = 0 ∧
      growCoeff 1 (fun t ↦ (fourierCoeff (u t) 1).re) = 0 ∧
      growCoeff 1 (fun t ↦ (fourierCoeff (u t) 1).im) = 0 ∧
      (fourierCoeff (u 0) 0).re = 0 ∧
      decayCoeff 1 (fun t ↦ (fourierCoeff (u t) 1).re) = 0 ∧
      decayCoeff 1 (fun t ↦ (fourierCoeff (u t) 1).im) = 0 := by
  have hzero : fullCircleModesOfFourier u 0 = fun t ↦ (fourierCoeff (u t) 0).re := by
    funext t
    simp [fullCircleModesOfFourier]
  have honeRe : fullCircleModesOfFourier u 1 = fun t ↦ (fourierCoeff (u t) 1).re := by
    funext t
    simp [fullCircleModesOfFourier, show Nat.div 2 2 = 1 by decide]
  have honeIm : fullCircleModesOfFourier u 2 = fun t ↦ (fourierCoeff (u t) 1).im := by
    funext t
    simp [fullCircleModesOfFourier, show Nat.div 3 2 = 1 by decide]
  simpa [fullCircleModesOfFourierModel, hzero, honeRe, honeIm] using
    (dataMap_eq_zero_iff (fullCircleModesOfFourierModel u ut utt hdata))

/-- The six vanishing data coefficients force exactly the zero and root-one modes to vanish on
the flat cylinder. A tail conclusion needs the additional weighted exclusion of higher growing
modes, so it is intentionally absent here. -/
theorem low_modes_eq_zero_of_dataMap_eq_zero (u : FullCircleModes) (hdata : dataMap u = 0)
    (t : ℝ) : u.1 0 t = 0 ∧ u.1 1 t = 0 ∧ u.1 2 t = 0 := by
  obtain ⟨h0d, h1g, h2g, h0v, h1d, h2d⟩ := dataMap_eq_zero_iff u |>.mp hdata
  have hu0 : CrossSection.Solves 0 (u.1 0) := by
    simpa [fullCircleCS_root_zero] using u.2 0
  have hu1 : CrossSection.Solves 1 (u.1 1) := by
    simpa [fullCircleCS_root_one] using u.2 1
  have hu2 : CrossSection.Solves 1 (u.1 2) := by
    simpa [fullCircleCS_root_two] using u.2 2
  refine ⟨eq_zero_of_affine_data_zero hu0 h0v h0d t, ?_, ?_⟩
  · rw [eq_comb (by norm_num) hu1 t, h1g, h1d]
    ring
  · rw [eq_comb (by norm_num) hu2 t, h2g, h2d]
    ring

/-- At the cylindrical weight window corresponding to the paper's `-3 < delta < -2`, weighted
membership selects the decaying solution on every tail mode. This is an exact flat-cylinder
statement; it does not derive membership from a geometric `W^(2,2)` space. -/
theorem tail_mode_eq_decay_of_weighted (u : FullCircleModes) {delta : ℝ}
    (hdelta_lo : -2 < delta) (hdelta_hi : delta < -1)
    (hmem : ∀ k, InWeighted delta (u.1 (k + 3))) (k : ℕ) (t : ℝ) :
    u.1 (k + 3) t = u.1 (k + 3) 0 * Real.exp (-fullCircleTailCS.root k * t) := by
  apply CrossSection.unique_solution (c := fullCircleTailCS.root k) (δ := delta)
    (fullCircleTailCS_root_pos k)
  · have hroot := fullCircleTailCS_root_ge_two k
    linarith
  · have hroot := fullCircleTailCS_root_ge_two k
    linarith
  · simpa [fullCircleTailCS_root] using u.2 (k + 3)
  · exact hmem k

/-- The preceding weighted-selection result supplies the `DataZero` condition for all high tail
modes. The decaying coefficient is free there because every tail root is at least two. -/
theorem tail_dataZero_of_weighted (u : FullCircleModes) {delta : ℝ}
    (hdelta_lo : -2 < delta) (hdelta_hi : delta < -1)
    (hmem : ∀ k, InWeighted delta (u.1 (k + 3))) (k : ℕ) :
    DataZero 2 (fullCircleTailCS.root k) (u.1 (k + 3)) := by
  refine ⟨?_, fun hlt ↦ False.elim ((not_lt_of_ge (fullCircleTailCS_root_ge_two k)) hlt)⟩
  have hfun : u.1 (k + 3) = fun t ↦ u.1 (k + 3) 0 *
      Real.exp (-fullCircleTailCS.root k * t) :=
    funext (tail_mode_eq_decay_of_weighted u hdelta_lo hdelta_hi hmem k)
  rw [hfun]
  exact growCoeff_const_mul_expNeg _ _

/-- On the exact flat circle model, vanishing six-coefficient data together with the weighted
tail hypothesis yields the full `e^(-2t)` remainder estimate. The two tail summability premises
remain explicit: deriving them from geometric Sobolev data is still an open bridge. -/
theorem full_tsum_decay_of_data_zero_and_weighted
    (u : FullCircleModes) {delta : ℝ}
    (hdelta_lo : -2 < delta) (hdelta_hi : delta < -1)
    (hmem : ∀ k, InWeighted delta (u.1 (k + 3))) {e : ℕ → ℝ}
    (he : ∀ k, |e k| ≤ 1)
    (hsum : Summable fun k ↦ |u.1 (k + 3) 0|)
    (hsum' : Summable fun k ↦ fullCircleTailCS.root k * |u.1 (k + 3) 0|)
    (hdata : dataMap u = 0) {t : ℝ} (ht : 0 ≤ t) :
    (∑' k, u.1 k t * e k) = ∑' k, u.1 (k + 3) t * e (k + 3) ∧
    (∑' k, deriv (u.1 k) t * e k) = ∑' k, deriv (u.1 (k + 3)) t * e (k + 3) ∧
    |∑' k, u.1 k t * e k| ≤ (∑' k, |u.1 (k + 3) 0|) * Real.exp (-2 * t) ∧
    |∑' k, deriv (u.1 k) t * e k|
      ≤ (∑' k, fullCircleTailCS.root k * |u.1 (k + 3) 0|) * Real.exp (-2 * t) := by
  obtain ⟨h0d, h1g, h2g, h0v, h1d, h2d⟩ := dataMap_eq_zero_iff u |>.mp hdata
  have hu0 : CrossSection.Solves 0 (u.1 0) := by
    simpa [fullCircleCS_root_zero] using u.2 0
  have hu1 : CrossSection.Solves 1 (u.1 1) := by
    simpa [fullCircleCS_root_one] using u.2 1
  have hu2 : CrossSection.Solves 1 (u.1 2) := by
    simpa [fullCircleCS_root_two] using u.2 2
  exact fullCircle_data_zero_full_tsum hu0 h0v h0d hu1 ⟨h1g, fun _ ↦ h1d⟩
    hu2 ⟨h2g, fun _ ↦ h2d⟩
    (fun k ↦ by simpa [fullCircleTailCS_root] using u.2 (k + 3))
    (tail_dataZero_of_weighted u hdelta_lo hdelta_hi hmem) he hsum hsum' ht

/-- Every explicit six-coefficient head lies in the flat cylindrical weighted L2 space below the
root-one lower threshold. For the paper's polar parameter `δ ∈ (-3,-2)`, the usual cylindrical
parameter is `δ + 1 ∈ (-2,-1)`, so this verifies only flat-model weight admissibility of the low
asymptotic modes. It does not construct Fourier synthesis, regular-end transport, or geometric
W22 membership. -/
theorem headCoeffs_inWeighted
    (a0 b0 a1 c1 at1 ct1 delta : ℝ) (hdelta : delta < -1) :
    ∀ k, InWeighted delta ((headCoeffs a0 b0 a1 c1 at1 ct1).1 k) := by
  intro k
  by_cases hk0 : k = 0
  · subst k
    simp only [headCoeffs]
    have hconst : InWeighted delta (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa using (CrossSection.inWeighted_exp_iff 0 delta).2 (by linarith)
    have hlin : InWeighted delta CrossSection.linMode :=
      (CrossSection.inWeighted_linMode_iff delta).2 (by linarith)
    have hlincont : Continuous CrossSection.linMode := by
      change Continuous fun t : ℝ ↦ t
      fun_prop
    have ha : InWeighted delta (fun t : ℝ ↦ a0 * 1) := hconst.smul
    have hb : InWeighted delta (fun t : ℝ ↦ b0 * CrossSection.linMode t) := hlin.smul
    have hsum := ha.add (by fun_prop) (continuous_const.mul hlincont) hb
    simpa [CrossSection.linMode] using hsum
  by_cases hk1 : k = 1
  · subst k
    simp only [headCoeffs, ite_eq_right (by omega)]
    have hgrow : InWeighted delta (fun t : ℝ ↦ Real.exp t) := by
      simpa using (CrossSection.inWeighted_exp_iff 1 delta).2 (by linarith)
    have hdecay : InWeighted delta (fun t : ℝ ↦ Real.exp (-t)) := by
      simpa using (CrossSection.inWeighted_exp_iff (-1) delta).2 (by linarith)
    exact hgrow.smul.add (by fun_prop) (by fun_prop) hdecay.smul
  by_cases hk2 : k = 2
  · subst k
    simp only [headCoeffs, ite_eq_right (by omega)]
    have hgrow : InWeighted delta (fun t : ℝ ↦ Real.exp t) := by
      simpa using (CrossSection.inWeighted_exp_iff 1 delta).2 (by linarith)
    have hdecay : InWeighted delta (fun t : ℝ ↦ Real.exp (-t)) := by
      simpa using (CrossSection.inWeighted_exp_iff (-1) delta).2 (by linarith)
    exact hgrow.smul.add (by fun_prop) (by fun_prop) hdecay.smul
  rw [show (headCoeffs a0 b0 a1 c1 at1 ct1).1 k = 0 by
    simp only [headCoeffs, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk2]]
  simp [InWeighted]

/-- Radial differentiation preserves the six-mode family, with the affine coefficient becoming
the new constant coefficient and the decaying root-one coefficients changing sign. -/
theorem deriv_headCoeffs
    (a0 b0 a1 c1 at1 ct1 : ℝ) (k : ℕ) :
    deriv ((headCoeffs a0 b0 a1 c1 at1 ct1).1 k) =
      (headCoeffs b0 0 a1 (-c1) at1 (-ct1)).1 k := by
  funext t
  by_cases hk0 : k = 0
  · subst k
    simp [headCoeffs, deriv_affine]
  by_cases hk1 : k = 1
  · subst k
    have hderiv : deriv (fun s ↦ a1 * Real.exp s + c1 * Real.exp (-s)) t =
        a1 * Real.exp t - c1 * Real.exp (-t) := by
      convert (hasDerivAt_comb a1 c1 1 t).deriv using 1
      all_goals ring_nf
    change deriv (fun s ↦ a1 * Real.exp s + c1 * Real.exp (-s)) t =
      a1 * Real.exp t + (-c1) * Real.exp (-t)
    convert hderiv using 1
    all_goals ring_nf
  by_cases hk2 : k = 2
  · subst k
    have hderiv : deriv (fun s ↦ at1 * Real.exp s + ct1 * Real.exp (-s)) t =
        at1 * Real.exp t - ct1 * Real.exp (-t) := by
      convert (hasDerivAt_comb at1 ct1 1 t).deriv using 1
      all_goals ring_nf
    change deriv (fun s ↦ at1 * Real.exp s + ct1 * Real.exp (-s)) t =
      at1 * Real.exp t + (-ct1) * Real.exp (-t)
    convert hderiv using 1
    all_goals ring_nf
  rw [show (headCoeffs a0 b0 a1 c1 at1 ct1).1 k = 0 by
    simp only [headCoeffs, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk2]]
  simp only [deriv_zero]
  simp only [headCoeffs, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk2]

/-- A six-coefficient flat head and its first two radial derivatives all belong to the same
cylindrical weighted L2 space below the root-one threshold. This is only a modewise radial
regularity fact; it is not a full two-dimensional Sobolev theorem. -/
theorem headCoeffs_inWeighted_radialDeriv
    (a0 b0 a1 c1 at1 ct1 delta : ℝ) (hdelta : delta < -1) :
    ∀ k, InWeighted delta ((headCoeffs a0 b0 a1 c1 at1 ct1).1 k) ∧
      InWeighted delta (deriv ((headCoeffs a0 b0 a1 c1 at1 ct1).1 k)) ∧
      InWeighted delta (deriv (deriv ((headCoeffs a0 b0 a1 c1 at1 ct1).1 k))) := by
  intro k
  refine ⟨headCoeffs_inWeighted a0 b0 a1 c1 at1 ct1 delta hdelta k, ?_, ?_⟩
  · rw [deriv_headCoeffs]
    exact headCoeffs_inWeighted b0 0 a1 (-c1) at1 (-ct1) delta hdelta k
  · rw [deriv_headCoeffs]
    rw [deriv_headCoeffs]
    simpa only [neg_neg] using
      (headCoeffs_inWeighted 0 0 a1 c1 at1 ct1 delta hdelta k)

/-- The coefficient-level angular second-order companion of the explicit six-mode head.
On the zero mode it vanishes, and on the two root-one modes it has multiplier `-1`.
This names a finite flat Fourier-model object only; it is not a weak angular derivative on a
two-dimensional cylinder. -/
def headCoeffsAngularSecond
    (_a0 _b0 a1 c1 at1 ct1 : ℝ) : FullCircleModes :=
  headCoeffs 0 0 (-a1) (-c1) (-at1) (-ct1)

/-- The explicit flat head has a weighted finite second-order coordinate carrier: its value,
first and second longitudinal derivatives, and its coefficient-level angular second companion
all lie in the same cylindrical weighted `L²` space below the root-one threshold.  This is a
finite-mode fact and does not identify the angular companion with a weak derivative or construct
a two-dimensional `W^(2,2)` space. -/
theorem headCoeffs_inWeighted_coordinateSecond
    (a0 b0 a1 c1 at1 ct1 delta : ℝ) (hdelta : delta < -1) :
    ∀ k, InWeighted delta ((headCoeffs a0 b0 a1 c1 at1 ct1).1 k) ∧
      InWeighted delta (deriv ((headCoeffs a0 b0 a1 c1 at1 ct1).1 k)) ∧
      InWeighted delta (deriv (deriv ((headCoeffs a0 b0 a1 c1 at1 ct1).1 k))) ∧
      InWeighted delta ((headCoeffsAngularSecond a0 b0 a1 c1 at1 ct1).1 k) := by
  intro k
  obtain ⟨h0, h1, h2⟩ :=
    headCoeffs_inWeighted_radialDeriv a0 b0 a1 c1 at1 ct1 delta hdelta k
  exact ⟨h0, h1, h2,
    headCoeffs_inWeighted 0 0 (-a1) (-c1) (-at1) (-ct1) delta hdelta k⟩

/-- The longitudinal and angular second-order coefficient carriers of the six-mode flat head
cancel exactly.  The identity is the finite Fourier-coordinate flat Laplace equation; it is not
a pointwise or weak two-variable PDE assertion. -/
theorem headCoeffs_flatCylinderLaplace_coordinate_eq_zero
    (_a0 _b0 a1 c1 at1 ct1 : ℝ) (k : ℕ) (t : ℝ) :
    deriv (deriv ((headCoeffs _a0 _b0 a1 c1 at1 ct1).1 k)) t +
      (headCoeffsAngularSecond _a0 _b0 a1 c1 at1 ct1).1 k t = 0 := by
  rw [deriv_headCoeffs, deriv_headCoeffs]
  by_cases hk0 : k = 0
  · subst k
    simp [headCoeffsAngularSecond, headCoeffs]
  by_cases hk1 : k = 1
  · subst k
    simp [headCoeffsAngularSecond, headCoeffs]
    ring
  by_cases hk2 : k = 2
  · subst k
    simp [headCoeffsAngularSecond, headCoeffs]
    ring
  simp [headCoeffsAngularSecond, headCoeffs, hk0, hk1, hk2]

/-- The exact flat quotient by its six-coefficient data map has dimension six. This is a model
dimension count; the corresponding geometric quotient needs the regular-end and weighted-Sobolev
bridges still absent from the package. -/
theorem finrank_quotientKer_dataMap :
    Module.finrank ℝ (FullCircleModes ⧸ LinearMap.ker dataMap) = 6 := by
  rw [LinearEquiv.finrank_eq quotientKerEquivOneEndData]
  exact finrank_oneEndData

end SteklovLean.FlatEndDataClosure

section AxiomCheck

/-- info: 'SteklovLean.FlatEndDataClosure.dataMap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.dataMap_eq_zero_iff

/-- info: 'SteklovLean.FlatEndDataClosure.dataMap_fullCircleModesOfFourierModel_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.dataMap_fullCircleModesOfFourierModel_eq_zero_iff

/-- info: 'SteklovLean.FlatEndDataClosure.low_modes_eq_zero_of_dataMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.low_modes_eq_zero_of_dataMap_eq_zero

/-- info: 'SteklovLean.FlatEndDataClosure.tail_mode_eq_decay_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.tail_mode_eq_decay_of_weighted

/-- info: 'SteklovLean.FlatEndDataClosure.tail_dataZero_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.tail_dataZero_of_weighted

/-- info: 'SteklovLean.FlatEndDataClosure.full_tsum_decay_of_data_zero_and_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.full_tsum_decay_of_data_zero_and_weighted

/-- info: 'SteklovLean.FlatEndDataClosure.finrank_quotientKer_dataMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.finrank_quotientKer_dataMap

/-- info: 'SteklovLean.FlatEndDataClosure.headCoeffs_inWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.headCoeffs_inWeighted

/-- info: 'SteklovLean.FlatEndDataClosure.deriv_headCoeffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.deriv_headCoeffs

/-- info: 'SteklovLean.FlatEndDataClosure.headCoeffs_inWeighted_radialDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.headCoeffs_inWeighted_radialDeriv

/-- info: 'SteklovLean.FlatEndDataClosure.headCoeffsAngularSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.headCoeffsAngularSecond

/-- info: 'SteklovLean.FlatEndDataClosure.headCoeffs_inWeighted_coordinateSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.headCoeffs_inWeighted_coordinateSecond

/-- info: 'SteklovLean.FlatEndDataClosure.headCoeffs_flatCylinderLaplace_coordinate_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatEndDataClosure.headCoeffs_flatCylinderLaplace_coordinate_eq_zero

end AxiomCheck
