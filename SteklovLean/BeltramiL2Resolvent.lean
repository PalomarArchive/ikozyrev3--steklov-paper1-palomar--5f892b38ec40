module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

/-! Actual plane Fourier multiplier and the L2 Beltrami resolvent.
No spatial primitive, smooth solution or nonzero Jacobian is asserted here. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter FourierTransform
open scoped Topology
namespace SteklovLean.BeltramiL2Resolvent

abbrev PlaneL2 := Lp ℂ 2 (volume : Measure ℂ)

def multiplier (m : ℂ → ℂ) (hm : MemLp m ⊤ volume) : PlaneL2 →L[ℂ] PlaneL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (hm.toLp m)

theorem multiplier_ae (m : ℂ → ℂ) (hm : MemLp m ⊤ volume) (f : PlaneL2) :
    (multiplier m hm f : ℂ → ℂ) =ᵐ[volume] (fun x ↦ m x*f x) := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (hm.toLp m) f (r := 2)
  filter_upwards [h,hm.coeFn_toLp] with x hx hmx
  exact hx.trans (by simp only [hmx,ContinuousLinearMap.mul_apply'])

theorem multiplier_bound (m : ℂ → ℂ) (hm : MemLp m ⊤ volume)
    {q : ℝ} (hq : 0 ≤ q) (hb : ∀ x, ‖m x‖ ≤ q) : ‖multiplier m hm‖ ≤ q := by
  apply ContinuousLinearMap.opNorm_le_bound _ hq
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplier_ae m hm f] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- The value at zero is chosen as 1; no singular value enters L2. -/
def symbol (ξ : ℂ) : ℂ := if ξ=0 then 1 else starRingEnd ℂ ξ / ξ

theorem symbol_measurable : Measurable symbol :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (Complex.continuous_conj.measurable.div measurable_id)

theorem norm_symbol (ξ : ℂ) : ‖symbol ξ‖=1 := by
  by_cases h : ξ=0
  · simp [symbol,h]
  · simp [symbol,h,norm_ne_zero_iff.mpr h]

theorem symbol_memLp : MemLp symbol ⊤ (volume : Measure ℂ) :=
  memLp_top_of_bound symbol_measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ (norm_symbol x).le)

/-- Actual Beurling Fourier multiplier, with the standard conjugate-frequency
symbol. Its identification with spatial Wirtinger derivatives is separate. -/
def beurling : PlaneL2 →L[ℂ] PlaneL2 :=
  ((Lp.fourierTransformₗᵢ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((multiplier symbol symbol_memLp).comp
      (Lp.fourierTransformₗᵢ ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Exact frequency reading for this actual operator. -/
theorem fourier_beurling (f : PlaneL2) :
    𝓕 (beurling f) = multiplier symbol symbol_memLp (𝓕 f) := by
  exact (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _

theorem beurling_bound : ‖beurling‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖(Lp.fourierTransformₗᵢ ℂ ℂ).symm
    (multiplier symbol symbol_memLp ((Lp.fourierTransformₗᵢ ℂ ℂ) f))‖ ≤ 1*‖f‖
  rw [(Lp.fourierTransformₗᵢ ℂ ℂ).symm.norm_map]
  calc
    _ ≤ ‖multiplier symbol symbol_memLp‖ * ‖(Lp.fourierTransformₗᵢ ℂ ℂ) f‖ :=
      (multiplier symbol symbol_memLp).le_opNorm _
    _ ≤ 1*‖f‖ := by
      rw [(Lp.fourierTransformₗᵢ ℂ ℂ).norm_map]
      exact mul_le_mul_of_nonneg_right
        (multiplier_bound symbol symbol_memLp zero_le_one (fun x ↦ (norm_symbol x).le))
        (norm_nonneg f)

/-- No abstract transform or inverse is an input: the actual Fourier multiplier
and strict physical coefficient bound yield the genuine L2 inverse. -/
theorem existsUnique_solution (m : ℂ → ℂ) (hm : MemLp m ⊤ volume)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : ∀ x, ‖m x‖ ≤ q)
    (g : PlaneL2) :
    ∃! h : PlaneL2, h - multiplier m hm (beurling h) = g := by
  let T : PlaneL2 →L[ℂ] PlaneL2 := (multiplier m hm).comp beurling
  have hT : ‖T‖ ≤ q := by
    calc
      _ ≤ ‖multiplier m hm‖*‖beurling‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ q*1 := mul_le_mul (multiplier_bound m hm hq0 hb) beurling_bound
        (norm_nonneg _) hq0
      _ = q := mul_one q
  have hi : IsUnit (1-T) := (Units.oneSub T (hT.trans_lt hq1)).isUnit
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hi
  obtain ⟨h,hh⟩ := hbij.2 g
  refine ⟨h,hh,?_⟩
  intro h' hh'
  exact hbij.1 (hh'.trans hh.symm)

/-- The inverse has the exact elementary resolvent estimate. -/
theorem solution_bound (m : ℂ → ℂ) (hm : MemLp m ⊤ volume)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : ∀ x, ‖m x‖ ≤ q)
    {h g : PlaneL2} (he : h-multiplier m hm (beurling h)=g) :
    ‖h‖ ≤ ‖g‖/(1-q) := by
  have hB : ‖beurling h‖ ≤ ‖h‖ := by
    simpa only [one_mul] using ((beurling.le_opNorm h).trans
      (mul_le_mul_of_nonneg_right beurling_bound (norm_nonneg h)))
  have hM : ‖multiplier m hm (beurling h)‖ ≤ q*‖h‖ :=
    ((multiplier m hm).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (multiplier_bound m hm hq0 hb) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hB hq0))
  have hh : h=g+multiplier m hm (beurling h) := (sub_eq_iff_eq_add.mp he)
  have hn : ‖h‖ ≤ ‖g‖+q*‖h‖ := by
    calc
      _ = ‖g+multiplier m hm (beurling h)‖ := congrArg norm hh
      _ ≤ ‖g‖+‖multiplier m hm (beurling h)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl hM
  apply (le_div_iff₀ (sub_pos.mpr hq1)).2
  nlinarith

/-- The class equation is exactly the normalized almost-everywhere plane
Beltrami equation h=m*(1+B h), not an unrelated abstract fixed point. -/
theorem equation_iff_ae (m : ℂ → ℂ) (hm : MemLp m ⊤ volume)
    (hm2 : MemLp m 2 volume) (h : PlaneL2) :
    h-multiplier m hm (beurling h)=hm2.toLp m ↔
      (h : ℂ → ℂ) =ᵐ[volume] (fun x ↦ m x*(1+beurling h x)) := by
  constructor
  · intro he
    have hg : ((h-multiplier m hm (beurling h) : PlaneL2) : ℂ → ℂ) =ᵐ[volume] m := by
      rw [he]
      exact hm2.coeFn_toLp
    filter_upwards [hg,Lp.coeFn_sub h (multiplier m hm (beurling h)),
      multiplier_ae m hm (beurling h)] with x hx hs hM
    change (h-multiplier m hm (beurling h)) x = h x-multiplier m hm (beurling h) x at hs
    rw [hM] at hs
    have hr : h x-m x*beurling h x=m x := hs.symm.trans hx
    linear_combination hr
  · intro he
    apply Lp.ext
    filter_upwards [he,Lp.coeFn_sub h (multiplier m hm (beurling h)),
      multiplier_ae m hm (beurling h),hm2.coeFn_toLp] with x hx hs hM hg
    change (h-multiplier m hm (beurling h)) x = h x-multiplier m hm (beurling h) x at hs
    rw [hs,hM,hg,hx]
    ring

/-- A genuine strict L-infinity coefficient which is also L2 has ONE normalized
L2 solution, with the explicit resolvent norm bound. -/
theorem existsUnique_normalized_solution (m : ℂ → ℂ)
    (hm : MemLp m ⊤ volume) (hm2 : MemLp m 2 volume)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : ∀ x, ‖m x‖ ≤ q) :
    ∃ h : PlaneL2,
      ((h : ℂ → ℂ) =ᵐ[volume] (fun x ↦ m x*(1+beurling h x))) ∧
      ‖h‖ ≤ ‖hm2.toLp m‖/(1-q) ∧
      ∀ h' : PlaneL2,
        ((h' : ℂ → ℂ) =ᵐ[volume] (fun x ↦ m x*(1+beurling h' x))) → h'=h := by
  obtain ⟨h,hh,hunique⟩ := existsUnique_solution m hm hq0 hq1 hb (hm2.toLp m)
  exact ⟨h,(equation_iff_ae m hm hm2 h).mp hh,
    solution_bound m hm hq0 hq1 hb hh,
    fun h' hh' ↦ hunique h' ((equation_iff_ae m hm hm2 h').mpr hh')⟩

/-- A compactly supported coefficient forces the normalized solution to be
zero off that SAME support almost everywhere and integrable on the whole plane.
This supplies an actual L1 datum for a future spatial Cauchy primitive. -/
theorem normalized_solution_integrable (m : ℂ → ℂ) (hmc : HasCompactSupport m)
    (h : PlaneL2)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z*(1+beurling h z))) :
    (∀ᵐ z ∂(volume : Measure ℂ),z ∉ tsupport m → h z=0) ∧
      Integrable (h : ℂ → ℂ) (volume : Measure ℂ) := by
  have hzero (z : ℂ) (hz : z ∉ tsupport m) : m z*(1+beurling h z)=0 := by
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  refine ⟨he.mono (fun z hz hzs ↦ hz.trans (hzero z hzs)),?_⟩
  have h2 : MemLp (fun z ↦ m z*(1+beurling h z)) 2 (volume : Measure ℂ) :=
    (memLp_congr_ae he).mp (Lp.memLp h)
  have h1 : MemLp (fun z ↦ m z*(1+beurling h z)) 1 (volume : Measure ℂ) :=
    h2.mono_exponent_of_measure_support_ne_top hzero hmc.measure_lt_top.ne (by norm_num)
  exact (memLp_one_iff_integrable.mp h1).congr he.symm

end SteklovLean.BeltramiL2Resolvent
/-- info: 'SteklovLean.BeltramiL2Resolvent.multiplier_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.multiplier_ae
/-- info: 'SteklovLean.BeltramiL2Resolvent.multiplier_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.multiplier_bound
/-- info: 'SteklovLean.BeltramiL2Resolvent.symbol_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.symbol_measurable
/-- info: 'SteklovLean.BeltramiL2Resolvent.norm_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.norm_symbol
/-- info: 'SteklovLean.BeltramiL2Resolvent.fourier_beurling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.fourier_beurling
/-- info: 'SteklovLean.BeltramiL2Resolvent.beurling_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.beurling_bound
/-- info: 'SteklovLean.BeltramiL2Resolvent.existsUnique_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.existsUnique_solution
/-- info: 'SteklovLean.BeltramiL2Resolvent.solution_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.solution_bound
/-- info: 'SteklovLean.BeltramiL2Resolvent.equation_iff_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.equation_iff_ae
/-- info: 'SteklovLean.BeltramiL2Resolvent.existsUnique_normalized_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.existsUnique_normalized_solution
/-- info: 'SteklovLean.BeltramiL2Resolvent.normalized_solution_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiL2Resolvent.normalized_solution_integrable
