module

public import SteklovLean.LocalL2WeakSubsequence
public import SteklovLean.HalfSpaceLocalEnergyBound
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SteklovLean.HalfSpaceDifferenceWeakSubsequence
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- Weak L2 compactness for the actual doubly restricted half-plane measure. -/
theorem on_region (V : Set CoordinatePlane) (u : ℕ → CoordinatePlane → ℝ)
    (hu : ∀ n, MemLp (u n) 2 ((ν).restrict V)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, (∫ x in V, (u n x)^2 ∂ν) ≤ C) :
    ∃ g : CoordinatePlane → ℝ, MemLp g 2 ((ν).restrict V) ∧ (∫ x in V, (g x)^2 ∂ν) ≤ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ v : CoordinatePlane → ℝ, MemLp v 2 ((ν).restrict V) →
        Tendsto (fun n ↦ ∫ x in V, u (φ n) x*v x ∂ν) atTop (𝓝 (∫ x in V, g x*v x ∂ν)) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let U := fun n ↦ (hu n).toLp (u n)
  have hnorm (n : ℕ) : ‖U n‖ ≤ Real.sqrt C := by
    apply (Real.le_sqrt (norm_nonneg _) hC).mpr
    simpa only [U, Lp.norm_toLp, MS.eLpNorm_toReal_sq (hu n)] using hb n
  obtain ⟨g, hg, φ, hφ, ht⟩ := HilbertWeakSubsequence.exists_limit U (Real.sqrt C) hnorm
  have hgsq : (∫ x in V, (g x)^2 ∂ν) ≤ C := by
    have hs := pow_le_pow_left₀ (norm_nonneg g) hg 2
    rw [Real.sq_sqrt hC, Lp.norm_def, MS.eLpNorm_toReal_sq (Lp.memLp g)] at hs
    exact hs
  refine ⟨g, Lp.memLp g, hgsq, φ, hφ, ?_⟩
  intro v hv
  have he := ht (hv.toLp v)
  have hleft (n : ℕ) : inner ℝ (U (φ n)) (hv.toLp v) = ∫ x in V, u (φ n) x*v x ∂ν :=
    LocalL2WeakSubsequence.pairing ((ν).restrict V) (hu (φ n)) hv
  have hright : inner ℝ g (hv.toLp v) = ∫ x in V, g x*v x ∂ν := by
    simpa only [Lp.toLp_coeFn] using LocalL2WeakSubsequence.pairing ((ν).restrict V) (Lp.memLp g) hv
  simp_rw [hleft, hright] at he
  exact he

/-- Positive tangent steps tend to zero while staying within the given allowance. -/
theorem steps (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n ∧ ‖boundaryPoint (s n)‖ < δ) ∧
      Tendsto s atTop (𝓝 0) := by
  let s := fun n : ℕ ↦ (δ/2)*(1/((n : ℝ)+1))
  refine ⟨s, ?_, ?_⟩
  · intro n
    have hs : 0 < s n := by dsimp [s]; positivity
    have hn : 1/((n : ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hb : s n ≤ δ/2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (show 0 ≤ δ/2 by positivity)
    have hnorm : ‖boundaryPoint (s n)‖ ≤ ‖s n‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg (s n))).mpr
      intro i
      fin_cases i <;> simp [boundaryPoint]
    refine ⟨hs, hnorm.trans_lt ?_⟩
    rw [Real.norm_eq_abs, abs_of_pos hs]
    linarith
  · simpa only [s, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ/2)

/-- Uniform local tangent differences yield one weak L2 limit for all local L2
pairings. No weak derivative identity is assumed or asserted at this stage. -/
theorem exists_limit (V : Set CoordinatePlane) (f : CoordinatePlane → ℝ)
    (hf : MemLp f 2 ν) (δ N : ℝ) (hδ : 0 < δ) (hN : 0 ≤ N)
    (hb : ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      (∫ x in V, (difference f a x)^2 ∂ν) ≤ N) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n ∧ ‖boundaryPoint (s n)‖ < δ) ∧
      Tendsto s atTop (𝓝 0) ∧ ∃ g : CoordinatePlane → ℝ,
        MemLp g 2 ((ν).restrict V) ∧ (∫ x in V, (g x)^2 ∂ν) ≤ N ∧
        ∀ φ : CoordinatePlane → ℝ, MemLp φ 2 ((ν).restrict V) →
          Tendsto (fun n ↦ ∫ x in V, difference f (s n) x*φ x ∂ν) atTop
            (𝓝 (∫ x in V, g x*φ x ∂ν)) := by
  obtain ⟨s, hs, ht⟩ := steps δ hδ
  obtain ⟨g, hg, hgN, σ, hσ, hw⟩ := on_region V (fun n ↦ difference f (s n))
    (fun n ↦ (memLp hf (s n)).restrict V) N hN (fun n ↦ hb (s n) (hs n).2)
  exact ⟨s ∘ σ, fun n ↦ hs (σ n), ht.comp hσ.tendsto_atTop, g, hg, hgN, hw⟩

end SteklovLean.HalfSpaceDifferenceWeakSubsequence

/-- info: 'SteklovLean.HalfSpaceDifferenceWeakSubsequence.on_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceWeakSubsequence.on_region

/-- info: 'SteklovLean.HalfSpaceDifferenceWeakSubsequence.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceWeakSubsequence.steps

/-- info: 'SteklovLean.HalfSpaceDifferenceWeakSubsequence.exists_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceWeakSubsequence.exists_limit
