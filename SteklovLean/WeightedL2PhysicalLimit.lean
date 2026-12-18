module

public import SteklovLean.CompactWeightedL2
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! # Physical L2 bounds retained by weighted L2 limits

A positive weight has the same null sets as physical measure. Weighted
convergence therefore supplies a physical a.e. subsequence, and Fatou passes
a separately proved uniform physical bound to its actual limit. No global
comparison between weighted and unweighted norms is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SteklovLean.WeightedL2PhysicalLimit
open GenuineWeakW22

variable {X : Type*} [MeasurableSpace X] {ν ω : Measure X}
  {f : ℕ → X → ℝ} {g : X → ℝ}

/-- Weighted norm convergence yields a physical a.e. subsequence whenever
physical measure is absolutely continuous with respect to the weighted one. -/
theorem exists_physical_ae_subseq (hac : ν ≪ ω)
    (hf : ∀ n, MemLp (f n) 2 ω) (hg : MemLp g 2 ω)
    (hlim : Tendsto (fun n ↦ weakLpTerm (f n - g) ω) atTop (𝓝 0)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ᵐ x ∂ν, Tendsto (fun n ↦ f (a n) x) atTop (𝓝 (g x)) := by
  have ht : Tendsto (fun n ↦ eLpNorm (f n - g) 2 ω) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_iff (fun n ↦ ((hf n).sub hg).eLpNorm_ne_top)
      ENNReal.zero_ne_top).mp
    simpa only [weakLpTerm, ENNReal.toReal_zero] using hlim
  obtain ⟨a, ha, h⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ht).exists_seq_tendsto_ae
  exact ⟨a, ha, hac.ae_le h⟩

/-- Fatou transfers the uniform physical bound, including actual L2 membership. -/
theorem memLp_and_bound (hac : ν ≪ ω)
    (hf : ∀ n, MemLp (f n) 2 ω) (hg : MemLp g 2 ω)
    (hlim : Tendsto (fun n ↦ weakLpTerm (f n - g) ω) atTop (𝓝 0))
    (hphysical : ∀ n, MemLp (f n) 2 ν) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ n, weakLpTerm (f n) ν ≤ B) :
    MemLp g 2 ν ∧ weakLpTerm g ν ≤ B := by
  obtain ⟨a, ha, h⟩ := exists_physical_ae_subseq hac hf hg hlim
  have hnorm : eLpNorm g 2 ν ≤ ENNReal.ofReal B := by
    apply Lp.eLpNorm_le_of_ae_tendsto _ (fun n ↦ (hphysical (a n)).aestronglyMeasurable)
      (hg.aestronglyMeasurable.mono_ac hac) h
    apply Eventually.of_forall
    intro n
    rw [← ENNReal.ofReal_toReal (hphysical (a n)).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hbound (a n))
  refine ⟨memLp_iff.mpr (hnorm.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
  simpa only [weakLpTerm, ENNReal.toReal_ofReal hB] using hr

/-- A common support is also retained a.e.; no closedness of the set is needed. -/
theorem ae_zero_off (hac : ν ≪ ω)
    (hf : ∀ n, MemLp (f n) 2 ω) (hg : MemLp g 2 ω)
    (hlim : Tendsto (fun n ↦ weakLpTerm (f n - g) ω) atTop (𝓝 0))
    {K : Set X} (hs : ∀ n, ∀ᵐ x ∂ν, x ∉ K → f n x = 0) :
    ∀ᵐ x ∂ν, x ∉ K → g x = 0 := by
  obtain ⟨a, ha, h⟩ := exists_physical_ae_subseq hac hf hg hlim
  filter_upwards [h, ae_all_iff.2 hs] with x hx hsx
  intro hK
  have hz : Tendsto (fun n ↦ f (a n) x) atTop (𝓝 0) := by
    simpa only [funext (fun n ↦ hsx (a n) hK)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hx hz

end SteklovLean.WeightedL2PhysicalLimit

section AxiomCheck

/-- info: 'SteklovLean.WeightedL2PhysicalLimit.exists_physical_ae_subseq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeightedL2PhysicalLimit.exists_physical_ae_subseq

/-- info: 'SteklovLean.WeightedL2PhysicalLimit.memLp_and_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeightedL2PhysicalLimit.memLp_and_bound

/-- info: 'SteklovLean.WeightedL2PhysicalLimit.ae_zero_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeightedL2PhysicalLimit.ae_zero_off

end AxiomCheck
