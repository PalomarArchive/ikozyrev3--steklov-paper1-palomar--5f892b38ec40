module

public import SteklovLean.ConformalPrincipalOrderExtension
public import SteklovLean.FraserSargentHarmonicCoordinates

@[expose] public section

/-! # Exact order cutoffs for actual Fraser–Sargent coordinates -/
noncomputable section
set_option autoImplicit false
open Set Metric Bundle Manifold
open scoped Manifold ContDiff
namespace SteklovLean.FraserSargentCoordinateOrderCutoffs
open FraserSargentHarmonicCoordinates FraserSargentPrincipalParts FraserSargentEndChart
open FraserSargentProperEmbedding FraserSargentHalfCylinderCharts
open HigherOrderPuncturePrincipalParts ConformalGlobalAdmissibleSpace
open ConformalPrincipalOrderExtension ConformalSmoothHarmonicSpace
open FinitePunctureConformalHarmonicity

/-- Every member of a nonzero pole pair has a nonzero coefficient above
any smaller order. This includes the order-zero logarithmic carrier. -/
theorem pair_above (N m : ℕ) (hm : 0 < m) (hNm : N < m)
    (A : ℝ) (hA : A ≠ 0) (i : Fin 2) :
    ∃ j : Fin (2*(N+m)+1), 2*N+1 ≤ j.val ∧
      (![modeCoefficients (N+m) ⟨m-1, by omega⟩ A 0,
          modeCoefficients (N+m) ⟨m-1, by omega⟩ 0 A] i) j ≠ 0 := by
  fin_cases i
  · refine ⟨realIndex ⟨m-1, by omega⟩, ?_, ?_⟩
    · change 2*N+1 ≤ 2*(m-1)+1
      omega
    · simpa [modeCoefficients_realIndex] using hA
  · refine ⟨imaginaryIndex ⟨m-1, by omega⟩, ?_, ?_⟩
    · change 2*N+1 ≤ 2*(m-1)+2
      omega
    · simpa [modeCoefficients_imaginaryIndex] using hA

theorem low_mem_global_iff (k l N : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : 0 < l) (hs : s ≠ 0) (hT : T ≤ t₀) (i : Fin 2) :
    coordinate k l s T (i.castAdd 2) ∈
      globalAdmissibleSubmodule (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
        (fun _ => chart T t₀ hT) ↔ l ≤ N := by
  constructor
  · intro hu
    by_contra h
    have hNl : N < l := by omega
    have hA : s*(k : ℝ)/2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hs (Nat.cast_ne_zero.mpr hk)) (by norm_num)
    obtain ⟨j, hj, hne⟩ := pair_above N l hl hNl (s*(k : ℝ)/2) hA i
    have hne' : lowCoefficients k l (N+l) s hl (by omega) i j ≠ 0 := by
      simpa only [lowCoefficients] using hne
    obtain ⟨c, hc⟩ := (mem_globalAdmissibleSubmodule_iff _ _ _ _).mp hu
    have hb := physical_low_hasCoefficients k l (N+l) s T t₀ hT hl (by omega) i ()
    exact no_lower_order N l (Real.exp (-t₀)) (Real.exp_pos _)
      (fun z => coordinate k l s T (i.castAdd 2) ((chart T t₀ hT).symm z))
      (lowCoefficients k l (N+l) s hl (by omega) i) hb j hj hne'
      ⟨c (), hc ()⟩
  · intro h
    exact physical_low_mem_globalAdmissibleSubmodule k l N s T t₀ hT hl h i

theorem high_mem_global_iff (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀) (i : Fin 2) :
    coordinate k l s T (Fin.natAdd 2 i) ∈
      globalAdmissibleSubmodule (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
        (fun _ => chart T t₀ hT) ↔ k ≤ N := by
  constructor
  · intro hu
    by_contra h
    have hNk : N < k := by omega
    have hA : s*(l : ℝ)/2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hs (Nat.cast_ne_zero.mpr hl)) (by norm_num)
    obtain ⟨j, hj, hne⟩ := pair_above N k hk hNk (s*(l : ℝ)/2) hA i
    have hne' : highCoefficients k l (N+k) s hk (by omega) i j ≠ 0 := by
      simpa only [highCoefficients] using hne
    obtain ⟨c, hc⟩ := (mem_globalAdmissibleSubmodule_iff _ _ _ _).mp hu
    have hb := physical_high_hasCoefficients k l (N+k) s T t₀ hT hk (by omega) i ()
    exact no_lower_order N k (Real.exp (-t₀)) (Real.exp_pos _)
      (fun z => coordinate k l s T (Fin.natAdd 2 i) ((chart T t₀ hT).symm z))
      (highCoefficients k l (N+k) s hk (by omega) i) hb j hj hne'
      ⟨c (), hc ()⟩
  · intro h
    exact physical_high_mem_globalAdmissibleSubmodule k l N s T t₀ hT hk h i

theorem low_mem_paperHarmonicSpace_iff (k l N : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : 0 < l) (hs : s ≠ 0) (hT : T ≤ t₀) (i : Fin 2) :
    coordinate k l s T (i.castAdd 2) ∈
      paperHarmonicSpace (𝓡∂ 2) (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
        (fun _ => chart T t₀ hT)
        (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl.ne' hs)) ↔ l ≤ N := by
  rw [coordinate_mem_paperHarmonicSpace_iff k l N s T t₀ hk hl.ne' hs hT]
  exact low_mem_global_iff k l N s T t₀ hk hl hs hT i

theorem high_mem_paperHarmonicSpace_iff (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀) (i : Fin 2) :
    coordinate k l s T (Fin.natAdd 2 i) ∈
      paperHarmonicSpace (𝓡∂ 2) (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
        (fun _ => chart T t₀ hT)
        (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk.ne' hl hs)) ↔ k ≤ N := by
  rw [coordinate_mem_paperHarmonicSpace_iff k l N s T t₀ hk.ne' hl hs hT]
  exact high_mem_global_iff k l N s T t₀ hk hl hs hT i

end SteklovLean.FraserSargentCoordinateOrderCutoffs

/-- info: 'SteklovLean.FraserSargentCoordinateOrderCutoffs.pair_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateOrderCutoffs.pair_above

/-- info: 'SteklovLean.FraserSargentCoordinateOrderCutoffs.low_mem_global_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateOrderCutoffs.low_mem_global_iff

/-- info: 'SteklovLean.FraserSargentCoordinateOrderCutoffs.high_mem_global_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateOrderCutoffs.high_mem_global_iff

/-- info: 'SteklovLean.FraserSargentCoordinateOrderCutoffs.low_mem_paperHarmonicSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateOrderCutoffs.low_mem_paperHarmonicSpace_iff

/-- info: 'SteklovLean.FraserSargentCoordinateOrderCutoffs.high_mem_paperHarmonicSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateOrderCutoffs.high_mem_paperHarmonicSpace_iff
