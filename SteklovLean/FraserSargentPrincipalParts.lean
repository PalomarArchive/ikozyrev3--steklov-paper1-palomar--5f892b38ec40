module

public import SteklovLean.FraserSargentIntrinsicEnd
public import SteklovLean.ConformalGlobalAdmissibleSpace

@[expose] public section

/-! # Actual Laurent principal parts of Fraser–Sargent coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped ComplexConjugate BigOperators
namespace SteklovLean.FraserSargentPrincipalParts
open HigherOrderPuncturePrincipalParts FraserSargentPunctureParametrization
open FraserSargentEndChart FraserSargentProperEmbedding

/-- The literal two coefficients of one admitted nonzero frequency. -/
def modeCoefficients (N : ℕ) (j : Fin N) (A B : ℝ) : Fin (2*N+1) → ℝ :=
  fun i => if i = realIndex j then A else if i = imaginaryIndex j then B else 0

theorem modeCoefficients_zero (N : ℕ) (j : Fin N) (A B : ℝ) :
    modeCoefficients N j A B 0 = 0 := by
  have hr : (0 : Fin (2*N+1)) ≠ realIndex j := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 2*j.val+1 at hv
    omega
  have hi : (0 : Fin (2*N+1)) ≠ imaginaryIndex j := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 2*j.val+2 at hv
    omega
  simp [modeCoefficients, hr, hi]

theorem modeCoefficients_realIndex (N : ℕ) (j i : Fin N) (A B : ℝ) :
    modeCoefficients N j A B (realIndex i) = if i = j then A else 0 := by
  have hr : realIndex i = realIndex j ↔ i = j := by
    rw [Fin.ext_iff, Fin.ext_iff]
    change 2*i.val+1 = 2*j.val+1 ↔ i.val = j.val
    omega
  have hi : realIndex i ≠ imaginaryIndex j := by
    intro h
    have hv := congrArg Fin.val h
    change 2*i.val+1 = 2*j.val+2 at hv
    omega
  simp [modeCoefficients, hr, hi]

theorem modeCoefficients_imaginaryIndex (N : ℕ) (j i : Fin N) (A B : ℝ) :
    modeCoefficients N j A B (imaginaryIndex i) = if i = j then B else 0 := by
  have hr : imaginaryIndex i ≠ realIndex j := by
    intro h
    have hv := congrArg Fin.val h
    change 2*i.val+2 = 2*j.val+1 at hv
    omega
  have hi : imaginaryIndex i = imaginaryIndex j ↔ i = j := by
    rw [Fin.ext_iff, Fin.ext_iff]
    change 2*i.val+2 = 2*j.val+2 ↔ i.val = j.val
    omega
  simp [modeCoefficients, hr, hi]

/-- Sparse paper-indexed coefficients give exactly the specified pole pair. -/
theorem principalPart_modeCoefficients (N : ℕ) (j : Fin N) (A B : ℝ) (z : ℂ) :
    principalPart N (modeCoefficients N j A B) z =
      A * realPole (j.1+1) z + B * imaginaryPole (j.1+1) z := by
  simp only [principalPart, modeCoefficients_zero, zero_mul, zero_add,
    modeCoefficients_realIndex, modeCoefficients_imaginaryIndex]
  have ht (i : Fin N) : (if i = j then A else 0) * realPole (i.val+1) z +
      (if i = j then B else 0) * imaginaryPole (i.val+1) z =
      if i = j then A*realPole (j.val+1) z + B*imaginaryPole (j.val+1) z else 0 := by
    by_cases hi : i = j
    · subst i; simp
    · simp [hi]
  simp_rw [ht]
  simp

/-- The real and imaginary positive-power remainders are bounded on the
entire chosen disk, with an explicit bound for every natural frequency. -/
theorem positivePower_bounds (m : ℕ) (R : ℝ) (_hR : 0 < R) (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) R) : |(conj (z^m)).re| ≤ R^m ∧ |(conj (z^m)).im| ≤ R^m := by
  have hn : ‖z‖ ≤ R := (by simpa only [mem_ball, dist_zero_right] using hz : ‖z‖ < R).le
  have hp : ‖conj (z^m)‖ ≤ R^m := by
    rw [Complex.norm_conj, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) hn m
  exact ⟨(Complex.abs_re_le_norm _).trans hp, (Complex.abs_im_le_norm _).trans hp⟩

/-- All four principal vectors in the paper's indexing at any order that
includes both literal frequencies. -/
def coordinateCoefficients (k l N : ℕ) (s : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkN : k ≤ N) (hlN : l ≤ N) :
    Fin 4 → Fin (2*N+1) → ℝ :=
  let jk : Fin N := ⟨k-1, by omega⟩
  let jl : Fin N := ⟨l-1, by omega⟩
  ![modeCoefficients N jl (s*(k : ℝ)/2) 0,
    modeCoefficients N jl 0 (s*(k : ℝ)/2),
    modeCoefficients N jk (s*(l : ℝ)/2) 0,
    modeCoefficients N jk 0 (s*(l : ℝ)/2)]

def coordinateRemainder (k l : ℕ) (s : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  ![-(s*(k : ℝ)/2)*(conj (z^l)).re, -(s*(k : ℝ)/2)*(conj (z^l)).im,
    (s*(l : ℝ)/2)*(conj (z^k)).re, (s*(l : ℝ)/2)*(conj (z^k)).im]

/-- The exact Laurent decomposition of every actual puncture coordinate. -/
theorem coordinate_decomposition (k l N : ℕ) (s : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkN : k ≤ N) (hlN : l ≤ N)
    (z : ℂ) (i : Fin 4) :
    punctureCoordinates k l s z i =
      principalPart N (coordinateCoefficients k l N s hk hl hkN hlN i) z +
        coordinateRemainder k l s z i := by
  have hkm : k-1+1 = k := by omega
  have hlm : l-1+1 = l := by omega
  fin_cases i <;>
    simp [coordinateCoefficients, principalPart_modeCoefficients, hkm, hlm,
      punctureCoordinates, coordinateRemainder, realPole, imaginaryPole,
      complexPole, inv_pow] <;> ring

/-- Explicit uniform bound for the regular remainders on the full disk. -/
theorem coordinateRemainder_bound (k l : ℕ) (s R : ℝ) (hR : 0 < R)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) (i : Fin 4) :
    |coordinateRemainder k l s z i| ≤
      |s*(k : ℝ)/2| * R^l + |s*(l : ℝ)/2| * R^k := by
  obtain ⟨hlr,hli⟩ := positivePower_bounds l R hR z hz
  obtain ⟨hkr,hki⟩ := positivePower_bounds k R hR z hz
  have hlr' := mul_le_mul_of_nonneg_left hlr (abs_nonneg (s*(k : ℝ)/2))
  have hli' := mul_le_mul_of_nonneg_left hli (abs_nonneg (s*(k : ℝ)/2))
  have hkr' := mul_le_mul_of_nonneg_left hkr (abs_nonneg (s*(l : ℝ)/2))
  have hki' := mul_le_mul_of_nonneg_left hki (abs_nonneg (s*(l : ℝ)/2))
  have hb0 : 0 ≤ |s*(k : ℝ)/2| * R^l := by positivity
  have hb1 : 0 ≤ |s*(l : ℝ)/2| * R^k := by positivity
  simp only [Complex.conj_re, Complex.conj_im, abs_neg] at *
  fin_cases i <;> dsimp [coordinateRemainder] <;> simp only [abs_mul, abs_neg] <;> linarith

/-- These are actual bounded-remainder coefficients in the existing
admissibility API, with explicit constants on the entire prescribed disk. -/
theorem coordinate_hasCoefficients (k l N : ℕ) (s R : ℝ) (hR : 0 < R)
    (hk : 0 < k) (hl : 0 < l) (hkN : k ≤ N) (hlN : l ≤ N) (i : Fin 4) :
    ConformalVariableOrderPunctureAdmissibility.HasCoefficients
      (fun _ : Unit => N) (fun _ => R) (fun _ z => punctureCoordinates k l s z i)
      (fun _ => coordinateCoefficients k l N s hk hl hkN hlN i) := by
  intro _
  refine ⟨|s*(k : ℝ)/2| * R^l + |s*(l : ℝ)/2| * R^k, ?_⟩
  intro z hz
  change |punctureCoordinates k l s z i -
    principalPart N (coordinateCoefficients k l N s hk hl hkN hlN i) z| ≤ _
  rw [coordinate_decomposition k l N s hk hl hkN hlN z i, add_sub_cancel_left]
  exact coordinateRemainder_bound k l s R hR z hz.1 i

/-- On the entire physical chart target, the inverse reading of the actual
ambient position is the literal puncture-position formula. -/
theorem physicalReading_eq (k l : ℕ) (s T t₀ : ℝ) (hT : T ≤ t₀)
    (z : ℂ) (hz : z ∈ (chart T t₀ hT).target) (i : Fin 4) :
    WithLp.ofLp (exteriorPosition k l s T ((chart T t₀ hT).symm z)) i =
      punctureCoordinates k l s z i := by
  let P := chart T t₀ hT
  have hq : P.symm z ∈ tail T t₀ := by
    simpa only [P, chart_source] using P.map_target hz
  have he := exteriorPosition_eq_puncturePosition k l s T t₀ hT (P.symm z) hq
  rw [P.right_inv hz] at he
  exact congrArg (fun v : FraserSargentParametrization.Ambient => WithLp.ofLp v i) he

/-- The coefficients apply to the literal global-coordinate readings on
the actual surface, rather than only a formal cylinder family. -/
theorem physical_hasCoefficients (k l N : ℕ) (s T t₀ : ℝ) (hT : T ≤ t₀)
    (hk : 0 < k) (hl : 0 < l) (hkN : k ≤ N) (hlN : l ≤ N) (i : Fin 4) :
    ConformalVariableOrderPunctureAdmissibility.HasCoefficients
      (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
      (fun _ z => WithLp.ofLp (exteriorPosition k l s T ((chart T t₀ hT).symm z)) i)
      (fun _ => coordinateCoefficients k l N s hk hl hkN hlN i) := by
  obtain ⟨M,hM⟩ := coordinate_hasCoefficients k l N s (Real.exp (-t₀))
    (Real.exp_pos _) hk hl hkN hlN i ()
  intro _
  refine ⟨M, ?_⟩
  intro z hz
  change |WithLp.ofLp (exteriorPosition k l s T ((chart T t₀ hT).symm z)) i -
    principalPart N (coordinateCoefficients k l N s hk hl hkN hlN i) z| ≤ M
  rw [physicalReading_eq k l s T t₀ hT z (by simpa only [chart_target] using hz) i]
  exact hM z hz

/-- The low pair needs only its own frequency to be admitted. -/
def lowCoefficients (k l N : ℕ) (s : ℝ) (hl : 0 < l) (hlN : l ≤ N) :
    Fin 2 → Fin (2*N+1) → ℝ :=
  let j : Fin N := ⟨l-1, by omega⟩
  ![modeCoefficients N j (s*(k : ℝ)/2) 0,
    modeCoefficients N j 0 (s*(k : ℝ)/2)]

/-- High-pair coefficients require only the high frequency. -/
def highCoefficients (k l N : ℕ) (s : ℝ) (hk : 0 < k) (hkN : k ≤ N) :
    Fin 2 → Fin (2*N+1) → ℝ :=
  let j : Fin N := ⟨k-1, by omega⟩
  ![modeCoefficients N j (s*(l : ℝ)/2) 0,
    modeCoefficients N j 0 (s*(l : ℝ)/2)]

theorem low_decomposition (k l N : ℕ) (s : ℝ) (hl : 0 < l) (hlN : l ≤ N)
    (z : ℂ) (i : Fin 2) :
    punctureCoordinates k l s z (i.castAdd 2) =
      principalPart N (lowCoefficients k l N s hl hlN i) z +
        coordinateRemainder k l s z (i.castAdd 2) := by
  have hm : l-1+1 = l := by omega
  fin_cases i <;> simp [lowCoefficients, principalPart_modeCoefficients, hm,
    punctureCoordinates, coordinateRemainder, realPole, imaginaryPole, complexPole, inv_pow] <;> ring

theorem high_decomposition (k l N : ℕ) (s : ℝ) (hk : 0 < k) (hkN : k ≤ N)
    (z : ℂ) (i : Fin 2) :
    punctureCoordinates k l s z (Fin.natAdd 2 i) =
      principalPart N (highCoefficients k l N s hk hkN i) z +
        coordinateRemainder k l s z (Fin.natAdd 2 i) := by
  have hm : k-1+1 = k := by omega
  fin_cases i <;> simp [highCoefficients, principalPart_modeCoefficients, hm,
    punctureCoordinates, coordinateRemainder, realPole, imaginaryPole, complexPole, inv_pow] <;> ring

/-- Actual low-pair bounded-remainder coefficients at every N ≥ l. -/
theorem low_hasCoefficients (k l N : ℕ) (s R : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hlN : l ≤ N) (i : Fin 2) :
    ConformalVariableOrderPunctureAdmissibility.HasCoefficients
      (fun _ : Unit => N) (fun _ => R)
      (fun _ z => punctureCoordinates k l s z (i.castAdd 2))
      (fun _ => lowCoefficients k l N s hl hlN i) := by
  intro _
  refine ⟨|s*(k : ℝ)/2| * R^l + |s*(l : ℝ)/2| * R^k, ?_⟩
  intro z hz
  change |punctureCoordinates k l s z (i.castAdd 2) -
    principalPart N (lowCoefficients k l N s hl hlN i) z| ≤ _
  rw [low_decomposition k l N s hl hlN z i, add_sub_cancel_left]
  exact coordinateRemainder_bound k l s R hR z hz.1 _

/-- Actual high-pair bounded-remainder coefficients at every N ≥ k. -/
theorem high_hasCoefficients (k l N : ℕ) (s R : ℝ) (hR : 0 < R)
    (hk : 0 < k) (hkN : k ≤ N) (i : Fin 2) :
    ConformalVariableOrderPunctureAdmissibility.HasCoefficients
      (fun _ : Unit => N) (fun _ => R)
      (fun _ z => punctureCoordinates k l s z (Fin.natAdd 2 i))
      (fun _ => highCoefficients k l N s hk hkN i) := by
  intro _
  refine ⟨|s*(k : ℝ)/2| * R^l + |s*(l : ℝ)/2| * R^k, ?_⟩
  intro z hz
  change |punctureCoordinates k l s z (Fin.natAdd 2 i) -
    principalPart N (highCoefficients k l N s hk hkN i) z| ≤ _
  rw [high_decomposition k l N s hk hkN z i, add_sub_cancel_left]
  exact coordinateRemainder_bound k l s R hR z hz.1 _

/-- Exact transfer of any proved local principal vector to the physical
coordinate reading on the actual chart. -/
theorem physical_hasCoefficients_of_local (k l N : ℕ) (s T t₀ : ℝ) (hT : T ≤ t₀)
    (i : Fin 4) (c : Fin (2*N+1) → ℝ)
    (hc : ConformalVariableOrderPunctureAdmissibility.HasCoefficients
      (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
      (fun _ z => punctureCoordinates k l s z i) (fun _ => c)) :
    ConformalVariableOrderPunctureAdmissibility.HasCoefficients
      (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
      (fun _ z => WithLp.ofLp (exteriorPosition k l s T ((chart T t₀ hT).symm z)) i)
      (fun _ => c) := by
  obtain ⟨M,hM⟩ := hc ()
  intro _
  refine ⟨M, ?_⟩
  intro z hz
  change |WithLp.ofLp (exteriorPosition k l s T ((chart T t₀ hT).symm z)) i -
    principalPart N c z| ≤ M
  rw [physicalReading_eq k l s T t₀ hT z (by simpa only [chart_target] using hz) i]
  exact hM z hz

theorem physical_low_hasCoefficients (k l N : ℕ) (s T t₀ : ℝ) (hT : T ≤ t₀)
    (hl : 0 < l) (hlN : l ≤ N) (i : Fin 2) :
    ConformalVariableOrderPunctureAdmissibility.HasCoefficients
      (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
      (fun _ z => WithLp.ofLp (exteriorPosition k l s T ((chart T t₀ hT).symm z)) (i.castAdd 2))
      (fun _ => lowCoefficients k l N s hl hlN i) :=
  physical_hasCoefficients_of_local k l N s T t₀ hT (i.castAdd 2) _
    (low_hasCoefficients k l N s (Real.exp (-t₀)) (Real.exp_pos _) hl hlN i)

theorem physical_high_hasCoefficients (k l N : ℕ) (s T t₀ : ℝ) (hT : T ≤ t₀)
    (hk : 0 < k) (hkN : k ≤ N) (i : Fin 2) :
    ConformalVariableOrderPunctureAdmissibility.HasCoefficients
      (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
      (fun _ z => WithLp.ofLp (exteriorPosition k l s T ((chart T t₀ hT).symm z)) (Fin.natAdd 2 i))
      (fun _ => highCoefficients k l N s hk hkN i) :=
  physical_hasCoefficients_of_local k l N s T t₀ hT (Fin.natAdd 2 i) _
    (high_hasCoefficients k l N s (Real.exp (-t₀)) (Real.exp_pos _) hk hkN i)

/-- Membership is in the existing global admissible space, for the actual
coordinate function on the actual surface. Harmonicity is a separate step. -/
theorem physical_low_mem_globalAdmissibleSubmodule (k l N : ℕ) (s T t₀ : ℝ)
    (hT : T ≤ t₀) (hl : 0 < l) (hlN : l ≤ N) (i : Fin 2) :
    (fun q => WithLp.ofLp (exteriorPosition k l s T q) (i.castAdd 2)) ∈
      ConformalGlobalAdmissibleSpace.globalAdmissibleSubmodule
        (fun _ : Unit => N) (fun _ => Real.exp (-t₀)) (fun _ => chart T t₀ hT) := by
  apply (ConformalGlobalAdmissibleSpace.mem_globalAdmissibleSubmodule_iff _ _ _ _).mpr
  exact ⟨fun _ => lowCoefficients k l N s hl hlN i,
    physical_low_hasCoefficients k l N s T t₀ hT hl hlN i⟩

theorem physical_high_mem_globalAdmissibleSubmodule (k l N : ℕ) (s T t₀ : ℝ)
    (hT : T ≤ t₀) (hk : 0 < k) (hkN : k ≤ N) (i : Fin 2) :
    (fun q => WithLp.ofLp (exteriorPosition k l s T q) (Fin.natAdd 2 i)) ∈
      ConformalGlobalAdmissibleSpace.globalAdmissibleSubmodule
        (fun _ : Unit => N) (fun _ => Real.exp (-t₀)) (fun _ => chart T t₀ hT) := by
  apply (ConformalGlobalAdmissibleSpace.mem_globalAdmissibleSubmodule_iff _ _ _ _).mpr
  exact ⟨fun _ => highCoefficients k l N s hk hkN i,
    physical_high_hasCoefficients k l N s T t₀ hT hk hkN i⟩

/-- The existing canonical global extractor reads exactly the derived
low-pair coefficient vector. -/
theorem physical_low_globalCoefficientMap (k l N : ℕ) (s T t₀ : ℝ)
    (hT : T ≤ t₀) (hl : 0 < l) (hlN : l ≤ N) (i : Fin 2) :
    ConformalGlobalAdmissibleSpace.globalCoefficientMap
      (fun _ : Unit => N) (fun _ => Real.exp (-t₀)) (fun _ => Real.exp_pos _)
      (fun _ => chart T t₀ hT)
      ⟨(fun q => WithLp.ofLp (exteriorPosition k l s T q) (i.castAdd 2)),
        physical_low_mem_globalAdmissibleSubmodule k l N s T t₀ hT hl hlN i⟩ =
      (fun _ => lowCoefficients k l N s hl hlN i) := by
  apply ConformalGlobalAdmissibleSpace.globalCoefficientMap_eq_of_hasCoefficients
  exact physical_low_hasCoefficients k l N s T t₀ hT hl hlN i

theorem physical_high_globalCoefficientMap (k l N : ℕ) (s T t₀ : ℝ)
    (hT : T ≤ t₀) (hk : 0 < k) (hkN : k ≤ N) (i : Fin 2) :
    ConformalGlobalAdmissibleSpace.globalCoefficientMap
      (fun _ : Unit => N) (fun _ => Real.exp (-t₀)) (fun _ => Real.exp_pos _)
      (fun _ => chart T t₀ hT)
      ⟨(fun q => WithLp.ofLp (exteriorPosition k l s T q) (Fin.natAdd 2 i)),
        physical_high_mem_globalAdmissibleSubmodule k l N s T t₀ hT hk hkN i⟩ =
      (fun _ => highCoefficients k l N s hk hkN i) := by
  apply ConformalGlobalAdmissibleSpace.globalCoefficientMap_eq_of_hasCoefficients
  exact physical_high_hasCoefficients k l N s T t₀ hT hk hkN i

end SteklovLean.FraserSargentPrincipalParts

/-- info: 'SteklovLean.FraserSargentPrincipalParts.principalPart_modeCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.principalPart_modeCoefficients

/-- info: 'SteklovLean.FraserSargentPrincipalParts.positivePower_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.positivePower_bounds

/-- info: 'SteklovLean.FraserSargentPrincipalParts.coordinate_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.coordinate_decomposition

/-- info: 'SteklovLean.FraserSargentPrincipalParts.coordinateRemainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.coordinateRemainder_bound

/-- info: 'SteklovLean.FraserSargentPrincipalParts.coordinate_hasCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.coordinate_hasCoefficients

/-- info: 'SteklovLean.FraserSargentPrincipalParts.physicalReading_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.physicalReading_eq

/-- info: 'SteklovLean.FraserSargentPrincipalParts.physical_hasCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.physical_hasCoefficients

/-- info: 'SteklovLean.FraserSargentPrincipalParts.low_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.low_decomposition

/-- info: 'SteklovLean.FraserSargentPrincipalParts.high_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.high_decomposition

/-- info: 'SteklovLean.FraserSargentPrincipalParts.low_hasCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.low_hasCoefficients

/-- info: 'SteklovLean.FraserSargentPrincipalParts.high_hasCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.high_hasCoefficients

/-- info: 'SteklovLean.FraserSargentPrincipalParts.physical_low_hasCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.physical_low_hasCoefficients

/-- info: 'SteklovLean.FraserSargentPrincipalParts.physical_high_hasCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.physical_high_hasCoefficients

/-- info: 'SteklovLean.FraserSargentPrincipalParts.physical_low_mem_globalAdmissibleSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.physical_low_mem_globalAdmissibleSubmodule

/-- info: 'SteklovLean.FraserSargentPrincipalParts.physical_high_mem_globalAdmissibleSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.physical_high_mem_globalAdmissibleSubmodule

/-- info: 'SteklovLean.FraserSargentPrincipalParts.physical_low_globalCoefficientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.physical_low_globalCoefficientMap

/-- info: 'SteklovLean.FraserSargentPrincipalParts.physical_high_globalCoefficientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPrincipalParts.physical_high_globalCoefficientMap
