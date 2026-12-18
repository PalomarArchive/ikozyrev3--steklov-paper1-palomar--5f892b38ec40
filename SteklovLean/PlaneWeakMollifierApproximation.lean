module

public import SteklovLean.MeyersSerrin

@[expose] public section

/-!
# One global mollifier sequence for a finite weak first-order jet

The difference-quotient energy estimate takes a smooth `H¹` approximation as
input. This module constructs that input canonically from the weak derivative
relations, for arbitrary finitely many constant directions on `ℝ × ℝ`.
-/

noncomputable section

open MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Convolution ENNReal Topology

namespace SteklovLean.PlaneWeakMollifierApproximation

open Mollify WeakDeriv MeyersSerrin

set_option autoImplicit false
set_option linter.unusedSectionVars false

local notation "P" => ℝ × ℝ

local instance : (volume : Measure P).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)

/-- The standard positive-radius bump sequence on the product plane. -/
def bumpN (n : ℕ) : ContDiffBump (0 : P) :=
  stdBump ⟨1 / ((n : ℝ) + 1), Set.mem_Ioi.mpr (by positivity)⟩

@[simp] theorem bumpN_rOut (n : ℕ) : (bumpN n).rOut = 1 / ((n : ℝ) + 1) := rfl

theorem tendsto_bumpN_rOut : Tendsto (fun n ↦ (bumpN n).rOut) atTop (𝓝 0) := by
  simp only [bumpN_rOut]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Normalized mollifier kernel. -/
def kernel (n : ℕ) : P → ℝ := (bumpN n).normed (volume : Measure P)

theorem kernel_contDiff (n : ℕ) : ContDiff ℝ ∞ (kernel n) := (bumpN n).contDiff_normed

theorem kernel_hasCompactSupport (n : ℕ) : HasCompactSupport (kernel n) :=
  (bumpN n).hasCompactSupport_normed

/-- The fixed convolution sequence on the product plane. -/
def mollifierSeq (f : P → ℝ) (n : ℕ) : P → ℝ :=
  convolution f (kernel n) (lsmul ℝ ℝ) (volume : Measure P)

theorem mollifierSeq_contDiff {f : P → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    ContDiff ℝ ∞ (mollifierSeq f n) :=
  (kernel_hasCompactSupport n).contDiff_convolution_right (lsmul ℝ ℝ)
    (hf.locallyIntegrable one_le_two) (kernel_contDiff n)

theorem mollifierSeq_eq_left (f : P → ℝ) (n : ℕ) :
    mollifierSeq f n = (kernel n) ⋆[lsmul ℝ ℝ, (volume : Measure P)] f :=
  (convolution_comm_real f (kernel n)).symm

/-- The fixed mollifier sequence remains globally `L²`. -/
theorem value_memLp {f : P → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    MemLp (mollifierSeq f n) 2 volume := by
  apply memLp_iff.mpr
  rw [mollifierSeq_eq_left]
  exact (eLpNorm_convolution_two_le (bumpN n).continuous_normed.measurable
    (bumpN n).nonneg_normed (bumpN n).integrable_normed
    (bumpN n).integral_normed hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top

/-- Global `L²` convergence of the fixed mollifier sequence. -/
theorem value_tendsto {f : P → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n ↦
      (eLpNorm (fun x ↦ mollifierSeq f n x - f x) 2 volume).toReal)
      atTop (𝓝 0) := by
  have h := tendsto_eLpNorm_bump_convolution_sub
    (μ := (volume : Measure P)) tendsto_bumpN_rOut hf
  have h' : Tendsto (fun n ↦
      eLpNorm (fun x ↦ mollifierSeq f n x - f x) 2 volume)
      atTop (𝓝 0) := by
    refine h.congr (fun n ↦ ?_)
    apply congrArg (fun u ↦ eLpNorm u 2 volume)
    funext x
    simp only [Pi.sub_apply, mollifierSeq_eq_left, kernel]
  exact (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h'

/-- Differentiating the fixed mollifier gives the mollification of the genuine
weak derivative, in any constant direction. -/
theorem first_eq {f g : P → ℝ} (hf : MemLp f 2 volume)
    (v : P) (hw : HasWeakLineDerivAt volume f g v) (n : ℕ) :
    (fun x ↦ fderiv ℝ (mollifierSeq f n) x v) = mollifierSeq g n := by
  have h := MeyersSerrin.fderiv_convolution_eq_weakDeriv'
    (hf.locallyIntegrable one_le_two) hw
      (kernel_contDiff n) (kernel_hasCompactSupport n)
  rw [mollifierSeq]
  exact h

/-- Every classical first derivative of the mollifier sequence is `L²`. -/
theorem first_memLp {f g : P → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (v : P)
    (hw : HasWeakLineDerivAt volume f g v) (n : ℕ) :
    MemLp (fun x ↦ fderiv ℝ (mollifierSeq f n) x v) 2 volume := by
  rw [first_eq hf v hw n]
  exact value_memLp hg n

/-- Global `L²` convergence of the classical derivatives of the single fixed
mollifier sequence to the supplied weak derivative. -/
theorem first_tendsto {f g : P → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (v : P)
    (hw : HasWeakLineDerivAt volume f g v) :
    Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ fderiv ℝ (mollifierSeq f n) x v - g x) 2 volume).toReal)
      atTop (𝓝 0) := by
  have h := value_tendsto hg
  apply h.congr
  intro n
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    change mollifierSeq g n x - g x =
      fderiv ℝ (mollifierSeq f n) x v - g x
    exact congrArg (fun y ↦ y - g x) (congrFun (first_eq hf v hw n) x).symm

/-- One explicit smooth sequence simultaneously approximates an arbitrary
finite weak first-order jet in global plane `L²`. -/
theorem finite_jet
    {ι : Type*} [Finite ι]
    {f : P → ℝ} {G : ι → P → ℝ} {v : ι → P}
    (hf : MemLp f 2 volume) (hG : ∀ i, MemLp (G i) 2 volume)
    (hw : ∀ i, HasWeakLineDerivAt volume f (G i) (v i)) :
    let u := fun n ↦ mollifierSeq f n
    (∀ n, ContDiff ℝ 2 (u n)) ∧
      (∀ n, MemLp (u n) 2 volume) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 volume).toReal)
        atTop (𝓝 0) ∧
      (∀ n i, MemLp (fun x ↦ fderiv ℝ (u n) x (v i)) 2 volume) ∧
      ∀ i, Tendsto (fun n ↦ (eLpNorm
        (fun x ↦ fderiv ℝ (u n) x (v i) - G i x) 2 volume).toReal)
        atTop (𝓝 0) := by
  dsimp only
  refine ⟨fun n ↦ (mollifierSeq_contDiff hf n).of_le (by norm_num),
    fun n ↦ value_memLp hf n, value_tendsto hf, ?_, ?_⟩
  · intro n i
    exact first_memLp hf (hG i) (v i) (hw i) n
  · intro i
    exact first_tendsto hf (hG i) (v i) (hw i)

end SteklovLean.PlaneWeakMollifierApproximation

/-- info: 'SteklovLean.PlaneWeakMollifierApproximation.value_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakMollifierApproximation.value_tendsto

/-- info: 'SteklovLean.PlaneWeakMollifierApproximation.first_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakMollifierApproximation.first_eq

/-- info: 'SteklovLean.PlaneWeakMollifierApproximation.first_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakMollifierApproximation.first_tendsto

/-- info: 'SteklovLean.PlaneWeakMollifierApproximation.finite_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakMollifierApproximation.finite_jet
