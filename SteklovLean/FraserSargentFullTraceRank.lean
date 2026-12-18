module

public import SteklovLean.FraserSargentPhysicalBoundaryL2
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-! # Independence of all actual Fraser–Sargent boundary traces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory Manifold Bundle AddCircle
open scoped Manifold ContDiff Topology
namespace SteklovLean.FraserSargentFullTraceRank
open FraserSargentPhysicalBoundaryL2 FraserSargentAdmissibleDirections
open FraserSargentHarmonicCoordinates FraserSargentProperEmbedding

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Complex Fourier modes are used only to test a pointwise relation. -/
def fourModes (l k : ℕ) (A B C D : ℂ) : AddCircle (2*Real.pi) → ℂ :=
  A • (fourier (T := 2*Real.pi) (l : ℤ) : AddCircle (2*Real.pi) → ℂ) +
    B • (fourier (T := 2*Real.pi) (-(l : ℤ)) : AddCircle (2*Real.pi) → ℂ) +
    C • (fourier (T := 2*Real.pi) (k : ℤ) : AddCircle (2*Real.pi) → ℂ) +
    D • (fourier (T := 2*Real.pi) (-(k : ℤ)) : AddCircle (2*Real.pi) → ℂ)

theorem fourModes_coeff (l k : ℕ) (A B C D : ℂ) (n : ℤ) :
    fourierCoeff (fourModes l k A B C D) n =
      (if n = (l : ℤ) then A else 0) + (if n = -(l : ℤ) then B else 0) +
      (if n = (k : ℤ) then C else 0) + (if n = -(k : ℤ) then D else 0) := by
  have hi (m : ℤ) : Integrable (fourier m : AddCircle (2*Real.pi) → ℂ) haarAddCircle :=
    (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [fourModes, fourierCoeff.add (((hi _).smul A).add ((hi _).smul B) |>.add ((hi _).smul C))
      ((hi _).smul D),
    fourierCoeff.add (((hi _).smul A).add ((hi _).smul B)) ((hi _).smul C),
    fourierCoeff.add ((hi _).smul A) ((hi _).smul B)]
  simp only [Pi.add_apply, fourierCoeff.const_smul, fourierCoeff_fourier,
    Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all

theorem fourModes_eq_zero (l k : ℕ) (hl : 0 < l) (hkl : l < k)
    (A B C D : ℂ) (h : fourModes l k A B C D = 0) : A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hh (n : ℤ) : fourierCoeff (fourModes l k A B C D) n = 0 := by
    rw [h]
    simp [fourierCoeff]
  have h1 := hh (l : ℤ)
  have h2 := hh (-(l : ℤ))
  have h3 := hh (k : ℤ)
  have h4 := hh (-(k : ℤ))
  rw [fourModes_coeff] at h1 h2 h3 h4
  have hpos : (0 : ℤ) < l := by omega
  have hlt : (l : ℤ) < k := by omega
  simp only [ite_true] at h1 h2 h3 h4
  simp_all [show (l : ℤ) ≠ -(l : ℤ) by omega,
    show (l : ℤ) ≠ (k : ℤ) by omega, show (l : ℤ) ≠ -(k : ℤ) by omega,
    show -(l : ℤ) ≠ (l : ℤ) by omega, show -(l : ℤ) ≠ (k : ℤ) by omega,
    show -(l : ℤ) ≠ -(k : ℤ) by omega, show (k : ℤ) ≠ (l : ℤ) by omega,
    show (k : ℤ) ≠ -(l : ℤ) by omega, show (k : ℤ) ≠ -(k : ℤ) by omega,
    show -(k : ℤ) ≠ (l : ℤ) by omega, show -(k : ℤ) ≠ -(l : ℤ) by omega,
    show -(k : ℤ) ≠ (k : ℤ) by omega]

theorem fourier_trig (n : ℤ) (θ : ℝ) :
    fourier n (θ : AddCircle (2*Real.pi)) =
      (Real.cos ((n : ℝ)*θ) : ℂ) + (Real.sin ((n : ℝ)*θ) : ℂ)*Complex.I := by
  rw [fourier_coe_apply]
  have he : 2*(Real.pi : ℂ)*Complex.I*n*θ/(2*(Real.pi : ℂ)) =
      (((n : ℝ)*θ : ℝ) : ℂ)*Complex.I := by
    push_cast
    field_simp
  push_cast
  rw [he, Complex.exp_mul_I]
  simp



def pairCoefficient (u v : ℝ) : ℂ := ((u : ℂ) - (v : ℂ)*Complex.I)/2

theorem pairCoefficient_eq_zero (u v : ℝ) (h : pairCoefficient u v = 0) : u = 0 ∧ v = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pairCoefficient] at hr hi
  constructor <;> linarith

/-- Exact complex Fourier decomposition of the actual boundary reading. -/
theorem fourModes_boundary_reading (k l : ℕ) (s T θ : ℝ) (a : Fin 4 → ℝ) :
    fourModes l k
      (pairCoefficient (a 0*(s*(k : ℝ)*Real.sinh ((l : ℝ)*T)))
        (a 1*(s*(k : ℝ)*Real.sinh ((l : ℝ)*T))))
      (pairCoefficient (a 0*(s*(k : ℝ)*Real.sinh ((l : ℝ)*T)))
        (-(a 1*(s*(k : ℝ)*Real.sinh ((l : ℝ)*T)))))
      (pairCoefficient (a 2*(s*(l : ℝ)*Real.cosh ((k : ℝ)*T)))
        (a 3*(s*(l : ℝ)*Real.cosh ((k : ℝ)*T))))
      (pairCoefficient (a 2*(s*(l : ℝ)*Real.cosh ((k : ℝ)*T)))
        (-(a 3*(s*(l : ℝ)*Real.cosh ((k : ℝ)*T)))))
      (θ : AddCircle (2*Real.pi)) =
      (direction k l s T a (boundaryInclusion T (θ : AddCircle (2*Real.pi))) : ℂ) := by
  simp only [fourModes, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fourier_trig]
  simp only [Int.cast_natCast, Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg]
  simp only [direction, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordinate,
    exteriorPosition, boundaryInclusion,
    FraserSargentPunctureParametrization.circlePosition_coe,
    FraserSargentParametrization.position, WithLp.ofLp_toLp,
    FraserSargentParametrization.coordinates]
  apply Complex.ext <;> simp [pairCoefficient] <;> ring

/-- Four physical traces have no pointwise linear relation on the genuine
boundary. Positivity of T prevents the low amplitude from vanishing. -/
theorem direction_eq_zero_of_boundary (k l : ℕ) (s T : ℝ)
    (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : 0 < T) (a : Fin 4 → ℝ)
    (h : ∀ θ : AddCircle (2*Real.pi), direction k l s T a (boundaryInclusion T θ) = 0) :
    a = 0 := by
  let L := s*(k : ℝ)*Real.sinh ((l : ℝ)*T)
  let K := s*(l : ℝ)*Real.cosh ((k : ℝ)*T)
  have hL : L ≠ 0 := mul_ne_zero
    (mul_ne_zero hs (Nat.cast_ne_zero.mpr (hl.trans hkl).ne'))
    (Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hl) hT)).ne'
  have hK : K ≠ 0 := mul_ne_zero
    (mul_ne_zero hs (Nat.cast_ne_zero.mpr hl.ne')) (Real.cosh_pos _).ne'
  have hm : fourModes l k (pairCoefficient (a 0*L) (a 1*L))
      (pairCoefficient (a 0*L) (-(a 1*L)))
      (pairCoefficient (a 2*K) (a 3*K))
      (pairCoefficient (a 2*K) (-(a 3*K))) = 0 := by
    funext θ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2*Real.pi)) θ
    exact (fourModes_boundary_reading k l s T x a).trans (by rw [h]; rfl)
  obtain ⟨hp, _, hq, _⟩ := fourModes_eq_zero l k hl hkl _ _ _ _ hm
  obtain ⟨h0, h1⟩ := pairCoefficient_eq_zero _ _ hp
  obtain ⟨h2, h3⟩ := pairCoefficient_eq_zero _ _ hq
  have hz0 := (mul_eq_zero.mp h0).resolve_right hL
  have hz1 := (mul_eq_zero.mp h1).resolve_right hL
  have hz2 := (mul_eq_zero.mp h2).resolve_right hK
  have hz3 := (mul_eq_zero.mp h3).resolve_right hK
  funext i
  fin_cases i <;> simp [hz0, hz1, hz2, hz3]



/-- All four actual coordinate traces, for the constructed physical measure. -/
def traceMap (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    (Fin 4 → ℝ) →ₗ[ℝ] Lp ℝ 2 (boundaryMeasure k l s T hk hl hs) where
  toFun := directionL2 k l s T hk hl hs
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(direction_memLp k l s T hk hl hs (a+b)).coeFn_toLp,
      Lp.coeFn_add (directionL2 k l s T hk hl hs a) (directionL2 k l s T hk hl hs b),
      (direction_memLp k l s T hk hl hs a).coeFn_toLp,
      (direction_memLp k l s T hk hl hs b).coeFn_toLp] with q hab hadd ha hb
    change directionL2 k l s T hk hl hs (a+b) q = _ at hab
    change directionL2 k l s T hk hl hs a q = _ at ha
    change directionL2 k l s T hk hl hs b q = _ at hb
    rw [hab, hadd]
    simp only [Pi.add_apply]
    rw [ha, hb]
    simp [direction]
    ring
  map_smul' r a := by
    apply Lp.ext
    filter_upwards [(direction_memLp k l s T hk hl hs (r • a)).coeFn_toLp,
      Lp.coeFn_smul r (directionL2 k l s T hk hl hs a),
      (direction_memLp k l s T hk hl hs a).coeFn_toLp] with q hra hsm ha
    change directionL2 k l s T hk hl hs (r • a) q = _ at hra
    change directionL2 k l s T hk hl hs a q = _ at ha
    simp only [RingHom.id_apply]
    rw [hra, hsm]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ha]
    simp [direction]
    ring

theorem traceMap_injective (k l : ℕ) (s T : ℝ)
    (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : 0 < T) :
    Function.Injective (traceMap k l s T (hl.trans hkl).ne' hl.ne' hs) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  exact direction_eq_zero_of_boundary k l s T hl hkl hs hT a
    ((directionL2_eq_zero_iff k l s T (hl.trans hkl).ne' hl.ne' hs a).mp ha)

theorem finrank_traceMap_range (k l : ℕ) (s T : ℝ)
    (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : 0 < T) :
    Module.finrank ℝ (LinearMap.range (traceMap k l s T (hl.trans hkl).ne' hl.ne' hs)) = 4 := by
  rw [LinearMap.finrank_range_of_inj (traceMap_injective k l s T hl hkl hs hT)]
  simp

/-- The same physical trace map with the paper's Euclidean ambient carrier. -/
def ambientTraceMap (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    FraserSargentParametrization.Ambient →ₗ[ℝ] Lp ℝ 2 (boundaryMeasure k l s T hk hl hs) :=
  (traceMap k l s T hk hl hs).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toLinearMap

theorem ambientTraceMap_injective (k l : ℕ) (s T : ℝ)
    (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : 0 < T) :
    Function.Injective (ambientTraceMap k l s T (hl.trans hkl).ne' hl.ne' hs) :=
  (traceMap_injective k l s T hl hkl hs hT).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).injective

/-- Restriction to the actual admissible X, with actual induced harmonicity. -/
def restrictedTraceMap (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hT : T ≤ t₀) :=
  (ambientTraceMap k l s T hk.ne' hl.ne' hs).comp
    (admissibleDirections k l N s T t₀ hk hl hs hT).subtype

theorem restrictedTraceMap_injective (k l N : ℕ) (s T t₀ : ℝ)
    (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀) (hTp : 0 < T) :
    Function.Injective (restrictedTraceMap k l N s T t₀ (hl.trans hkl) hl hs hT) :=
  (ambientTraceMap_injective k l s T hl hkl hs hTp).comp Subtype.val_injective

theorem finrank_restrictedTraceMap_range (k l N : ℕ) (s T t₀ : ℝ)
    (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀) (hTp : 0 < T) :
    Module.finrank ℝ (LinearMap.range
      (restrictedTraceMap k l N s T t₀ (hl.trans hkl) hl hs hT)) =
      Module.finrank ℝ (admissibleDirections k l N s T t₀ (hl.trans hkl) hl hs hT) :=
  LinearMap.finrank_range_of_inj (restrictedTraceMap_injective k l N s T t₀ hl hkl hs hT hTp)



/-- Complete physical boundary trace rank at every admissibility order. -/
theorem finrank_restrictedTraceMap_range_eq (k l N : ℕ) (s T t₀ : ℝ)
    (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀) (hTp : 0 < T) :
    Module.finrank ℝ (LinearMap.range
      (restrictedTraceMap k l N s T t₀ (hl.trans hkl) hl hs hT)) =
      if N < l then 0 else if N < k then 2 else 4 := by
  rw [finrank_restrictedTraceMap_range k l N s T t₀ hl hkl hs hT hTp]
  by_cases hNl : N < l
  · rw [if_pos hNl]
    exact finrank_admissibleDirections_low k l N s T t₀ (hl.trans hkl) hl hkl hs hT hNl
  · rw [if_neg hNl]
    by_cases hNk : N < k
    · rw [if_pos hNk]
      exact finrank_admissibleDirections_mid k l N s T t₀ (hl.trans hkl) hl hkl hs hT
        (by omega) hNk
    · rw [if_neg hNk]
      exact finrank_admissibleDirections_high k l N s T t₀ (hl.trans hkl) hl hkl hs hT
        (by omega)

end SteklovLean.FraserSargentFullTraceRank

/-- info: 'SteklovLean.FraserSargentFullTraceRank.fourModes_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.fourModes_coeff

/-- info: 'SteklovLean.FraserSargentFullTraceRank.fourModes_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.fourModes_eq_zero

/-- info: 'SteklovLean.FraserSargentFullTraceRank.fourier_trig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.fourier_trig

/-- info: 'SteklovLean.FraserSargentFullTraceRank.pairCoefficient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.pairCoefficient_eq_zero

/-- info: 'SteklovLean.FraserSargentFullTraceRank.fourModes_boundary_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.fourModes_boundary_reading

/-- info: 'SteklovLean.FraserSargentFullTraceRank.direction_eq_zero_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.direction_eq_zero_of_boundary

/-- info: 'SteklovLean.FraserSargentFullTraceRank.traceMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.traceMap_injective

/-- info: 'SteklovLean.FraserSargentFullTraceRank.finrank_traceMap_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.finrank_traceMap_range

/-- info: 'SteklovLean.FraserSargentFullTraceRank.ambientTraceMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.ambientTraceMap_injective

/-- info: 'SteklovLean.FraserSargentFullTraceRank.restrictedTraceMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.restrictedTraceMap_injective

/-- info: 'SteklovLean.FraserSargentFullTraceRank.finrank_restrictedTraceMap_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.finrank_restrictedTraceMap_range

/-- info: 'SteklovLean.FraserSargentFullTraceRank.finrank_restrictedTraceMap_range_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentFullTraceRank.finrank_restrictedTraceMap_range_eq
