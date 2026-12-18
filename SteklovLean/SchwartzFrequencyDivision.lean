module

public import SteklovLean.BeltramiL2Resolvent
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-! Regularized division of a plane Schwartz test by complex frequency.
The unit-ball subtraction removes the zero-frequency obstruction in L2. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped SchwartzMap Topology
namespace SteklovLean.SchwartzFrequencyDivision
open BeltramiL2Resolvent

def unitBall : Set ℂ := Metric.closedBall 0 1

def near (φ : 𝓢(ℂ,ℂ)) : ℂ → ℂ := unitBall.indicator (fun ξ ↦ (φ ξ-φ 0)/ξ)
def far (φ : 𝓢(ℂ,ℂ)) : ℂ → ℂ := unitBallᶜ.indicator (fun ξ ↦ φ ξ/ξ)
def divide (φ : 𝓢(ℂ,ℂ)) : ℂ → ℂ := near φ+far φ

private theorem unitBall_measurable : MeasurableSet unitBall := Metric.isClosed_closedBall.measurableSet

private theorem gradient_bound (φ : 𝓢(ℂ,ℂ)) (ξ : ℂ) :
    ‖fderiv ℝ φ ξ‖ ≤ SchwartzMap.seminorm ℂ 0 1 φ := by
  simpa only [norm_iteratedFDeriv_one] using
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ φ 1 ξ

private theorem difference_bound (φ : 𝓢(ℂ,ℂ)) (ξ : ℂ) :
    ‖φ ξ-φ 0‖ ≤ SchwartzMap.seminorm ℂ 0 1 φ*‖ξ‖ := by
  simpa only [sub_zero] using!
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ (univ : Set ℂ)) ↦ φ.smooth'.differentiable (by simp) z)
      (fun z _ ↦ gradient_bound φ z) convex_univ (mem_univ 0) (mem_univ ξ)

theorem near_bound (φ : 𝓢(ℂ,ℂ)) (ξ : ℂ) :
    ‖near φ ξ‖ ≤ SchwartzMap.seminorm ℂ 0 1 φ := by
  by_cases h : ξ ∈ unitBall
  · rw [near,indicator_of_mem h]
    by_cases hz : ξ=0
    · simp [hz]
    · rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hz)).2 (difference_bound φ ξ)
  · simp only [near,indicator_of_notMem h,norm_zero]
    exact apply_nonneg _ _

theorem far_bound (φ : 𝓢(ℂ,ℂ)) (ξ : ℂ) : ‖far φ ξ‖ ≤ ‖φ ξ‖ := by
  by_cases h : ξ ∈ unitBall
  · simp only [far,indicator_of_notMem (show ξ ∉ unitBallᶜ from by simpa only [mem_compl_iff,not_not] using h),norm_zero]
    exact norm_nonneg _
  · rw [far,indicator_of_mem h]
    have hn : 1 ≤ ‖ξ‖ := by
      have : ¬‖ξ‖≤1 := by simpa only [unitBall,Metric.mem_closedBall,dist_zero_right] using h
      exact (lt_of_not_ge this).le
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hn

private theorem near_measurable (φ : 𝓢(ℂ,ℂ)) : AEStronglyMeasurable (near φ) volume :=
  ((φ.continuous.measurable.sub measurable_const).div measurable_id).aestronglyMeasurable.indicator
    unitBall_measurable

private theorem far_measurable (φ : 𝓢(ℂ,ℂ)) : AEStronglyMeasurable (far φ) volume :=
  (φ.continuous.measurable.div measurable_id).aestronglyMeasurable.indicator
    unitBall_measurable.compl

private theorem near_memLp (φ : 𝓢(ℂ,ℂ)) : MemLp (near φ) 2 (volume : Measure ℂ) := by
  have hc : HasCompactSupport (near φ) := HasCompactSupport.intro
    (isCompact_closedBall (0:ℂ) 1) (fun ξ hξ ↦ indicator_of_notMem hξ _)
  exact hc.memLp_of_bound (near_measurable φ) _ (Eventually.of_forall (near_bound φ))

private theorem far_memLp (φ : 𝓢(ℂ,ℂ)) : MemLp (far φ) 2 (volume : Measure ℂ) :=
  (φ.memLp 2 volume).norm.mono' (far_measurable φ) (Eventually.of_forall (far_bound φ))

theorem divide_memLp (φ : 𝓢(ℂ,ℂ)) : MemLp (divide φ) 2 (volume : Measure ℂ) :=
  (near_memLp φ).add (far_memLp φ)

def divideL2 (φ : 𝓢(ℂ,ℂ)) : PlaneL2 := (divide_memLp φ).toLp (divide φ)

theorem divideL2_ae (φ : 𝓢(ℂ,ℂ)) :
    (divideL2 φ : ℂ → ℂ) =ᵐ[volume] divide φ := (divide_memLp φ).coeFn_toLp

public theorem ball_memLp : MemLp (unitBall.indicator (fun _ ↦ (1:ℂ))) 2 (volume : Measure ℂ) := by
  exact memLp_indicator_const 2 unitBall_measurable.nullMeasurableSet 1
    (Or.inr (isCompact_closedBall (0:ℂ) 1).measure_lt_top.ne)

def ballL2 : PlaneL2 := ball_memLp.toLp (unitBall.indicator (fun _ ↦ (1:ℂ)))

/-- A precise bound with only a first-derivative Schwartz seminorm and the
ordinary L2 norm of the original test; no singular-integral estimate is assumed. -/
theorem divideL2_bound (φ : 𝓢(ℂ,ℂ)) :
    ‖divideL2 φ‖ ≤ ‖ballL2‖*SchwartzMap.seminorm ℂ 0 1 φ + ‖φ.toLp 2 volume‖ := by
  have hnear : ‖(near_memLp φ).toLp (near φ)‖ ≤
      SchwartzMap.seminorm ℂ 0 1 φ*‖ballL2‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(near_memLp φ).coeFn_toLp,ball_memLp.coeFn_toLp] with ξ hn hb
    change ballL2 ξ = _ at hb
    rw [hn,hb]
    by_cases hξ : ξ ∈ unitBall
    · simpa only [indicator_of_mem hξ,norm_one,mul_one] using near_bound φ ξ
    · simp only [near,indicator_of_notMem hξ,norm_zero,mul_zero,le_refl]
  have hfar : ‖(far_memLp φ).toLp (far φ)‖ ≤ ‖φ.toLp 2 volume‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(far_memLp φ).coeFn_toLp,φ.coeFn_toLp 2 volume] with ξ hf hφ
    rw [hf,hφ]
    exact far_bound φ ξ
  have he : divideL2 φ = (near_memLp φ).toLp (near φ)+(far_memLp φ).toLp (far φ) := by
    exact MemLp.toLp_add (near_memLp φ) (far_memLp φ)
  rw [he]
  exact (norm_add_le _ _).trans (by simpa only [mul_comm] using add_le_add hnear hfar)

theorem divide_add (φ ψ : 𝓢(ℂ,ℂ)) : divide (φ+ψ)=divide φ+divide ψ := by
  funext ξ
  by_cases hξ : ξ ∈ unitBall <;>
    simp [divide,near,far,Set.indicator,hξ] <;> ring

theorem divide_smul (a : ℂ) (φ : 𝓢(ℂ,ℂ)) : divide (a • φ)=a • divide φ := by
  funext ξ
  by_cases hξ : ξ ∈ unitBall <;>
    simp [divide,near,far,Set.indicator,hξ,smul_eq_mul] <;> ring

public theorem divideL2_add (φ ψ : 𝓢(ℂ,ℂ)) : divideL2 (φ+ψ)=divideL2 φ+divideL2 ψ := by
  apply Lp.ext
  filter_upwards [divideL2_ae (φ+ψ),divideL2_ae φ,divideL2_ae ψ,
    Lp.coeFn_add (divideL2 φ) (divideL2 ψ)] with ξ h0 h1 h2 h3
  rw [h0,h3]
  simp only [Pi.add_apply,h1,h2]
  exact congrFun (divide_add φ ψ) ξ

public theorem divideL2_smul (a : ℂ) (φ : 𝓢(ℂ,ℂ)) : divideL2 (a • φ)=a • divideL2 φ := by
  apply Lp.ext
  filter_upwards [divideL2_ae (a • φ),divideL2_ae φ,
    Lp.coeFn_smul a (divideL2 φ)] with ξ h0 h1 h2
  rw [h0,h2]
  simp only [Pi.smul_apply,smul_eq_mul,h1]
  exact congrFun (divide_smul a φ) ξ

/-- Actual continuous regularized division from the Schwartz test topology
into plane L2. Its continuity is derived from the original seminorm bounds. -/
def divideCLM : 𝓢(ℂ,ℂ) →L[ℂ] PlaneL2 :=
  SchwartzMap.mkCLMtoNormedSpace divideL2 divideL2_add divideL2_smul (by
    obtain ⟨k,C,hC,hbound⟩ := SchwartzMap.norm_toLp_le_seminorm ℂ ℂ 2 (volume : Measure ℂ)
    let S : Finset (ℕ × ℕ) := insert (0,1) (Finset.Iic (k,0))
    refine ⟨S,‖ballL2‖+C,add_nonneg (norm_nonneg _) hC,?_⟩
    intro φ
    have hgrad : SchwartzMap.seminorm ℂ 0 1 φ ≤
        S.sup (schwartzSeminormFamily ℂ ℂ ℂ) φ := by
      have hp : schwartzSeminormFamily ℂ ℂ ℂ (0,1) ≤ S.sup (schwartzSeminormFamily ℂ ℂ ℂ) :=
        Finset.le_sup (f := schwartzSeminormFamily ℂ ℂ ℂ) (Finset.mem_insert_self _ _)
      exact Seminorm.le_def.mp hp φ
    have hsup : (Finset.Iic (k,0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) φ ≤
        S.sup (schwartzSeminormFamily ℂ ℂ ℂ) φ := by
      have hp : (Finset.Iic (k,0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) ≤
          S.sup (schwartzSeminormFamily ℂ ℂ ℂ) :=
        Finset.sup_mono (Finset.subset_insert _ _)
      exact Seminorm.le_def.mp hp φ
    calc
      _ ≤ ‖ballL2‖*SchwartzMap.seminorm ℂ 0 1 φ+‖φ.toLp 2 volume‖ := divideL2_bound φ
      _ ≤ ‖ballL2‖*(S.sup (schwartzSeminormFamily ℂ ℂ ℂ) φ)+
          C*(S.sup (schwartzSeminormFamily ℂ ℂ ℂ) φ) :=
        add_le_add (mul_le_mul_of_nonneg_left hgrad (norm_nonneg _))
          ((hbound φ).trans (mul_le_mul_of_nonneg_left hsup hC))
      _ = _ := by ring)

/-- Exact representative of the actual continuous operator. -/
theorem divideCLM_ae (φ : 𝓢(ℂ,ℂ)) :
    (divideCLM φ : ℂ → ℂ) =ᵐ[volume] divide φ := divideL2_ae φ

theorem divide_of_zero (φ : 𝓢(ℂ,ℂ)) (hφ : φ 0=0) (ξ : ℂ) :
    divide φ ξ=φ ξ/ξ := by
  by_cases hξ : ξ ∈ unitBall <;> simp [divide,near,far,Set.indicator,hξ,hφ]

theorem divide_frequency_test (φ : 𝓢(ℂ,ℂ)) :
    divide (SchwartzMap.smulLeftCLM ℂ (fun ξ : ℂ ↦ ξ) φ) =ᵐ[volume] (φ : ℂ → ℂ) := by
  have hid : (fun ξ : ℂ ↦ ξ).HasTemperateGrowth := by fun_prop
  have hz : ∀ᵐ ξ ∂(volume : Measure ℂ),ξ≠0 := ae_iff.mpr (by simp)
  filter_upwards [hz] with ξ hξ
  rw [divide_of_zero _ (by simp [hid])]
  simp only [SchwartzMap.smulLeftCLM_apply_apply hid,smul_eq_mul]
  exact mul_div_cancel_left₀ (φ ξ) hξ

theorem divide_conjugate_test (φ : 𝓢(ℂ,ℂ)) :
    divide (SchwartzMap.smulLeftCLM ℂ (fun ξ : ℂ ↦ starRingEnd ℂ ξ) φ) =ᵐ[volume]
      (fun ξ ↦ BeltramiL2Resolvent.symbol ξ*φ ξ) := by
  have hc : (fun ξ : ℂ ↦ starRingEnd ℂ ξ).HasTemperateGrowth := Complex.conjCLE.hasTemperateGrowth
  have hz : ∀ᵐ ξ ∂(volume : Measure ℂ),ξ≠0 := ae_iff.mpr (by simp)
  filter_upwards [hz] with ξ hξ
  rw [divide_of_zero _ (by simp [hc])]
  simp only [SchwartzMap.smulLeftCLM_apply_apply hc,smul_eq_mul]
  rw [BeltramiL2Resolvent.symbol,ite_eq_right_iff.mpr (fun h ↦ False.elim (hξ h))]
  ring

end SteklovLean.SchwartzFrequencyDivision
/-- info: 'SteklovLean.SchwartzFrequencyDivision.near_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.near_bound
/-- info: 'SteklovLean.SchwartzFrequencyDivision.far_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.far_bound
/-- info: 'SteklovLean.SchwartzFrequencyDivision.divide_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.divide_memLp
/-- info: 'SteklovLean.SchwartzFrequencyDivision.divideL2_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.divideL2_ae
/-- info: 'SteklovLean.SchwartzFrequencyDivision.divideL2_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.divideL2_bound
/-- info: 'SteklovLean.SchwartzFrequencyDivision.divide_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.divide_add
/-- info: 'SteklovLean.SchwartzFrequencyDivision.divide_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.divide_smul
/-- info: 'SteklovLean.SchwartzFrequencyDivision.divideCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.divideCLM
/-- info: 'SteklovLean.SchwartzFrequencyDivision.divideCLM_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.divideCLM_ae
/-- info: 'SteklovLean.SchwartzFrequencyDivision.divide_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.divide_of_zero
/-- info: 'SteklovLean.SchwartzFrequencyDivision.divide_frequency_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.divide_frequency_test
/-- info: 'SteklovLean.SchwartzFrequencyDivision.divide_conjugate_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SchwartzFrequencyDivision.divide_conjugate_test
