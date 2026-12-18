module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Order.Disjointed

@[expose] public section

/-!
# Bounded finite gluing of real L² classes

Restricting a local class to a measurable smaller piece and extending by zero
is a contraction. Summing over the disjoint refinement of a finite cover gives
a continuous linear gluing map. Compatible classes retain their readings on
every original cover member. If the measure is supported on the cover, those
readings determine the global class uniquely.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SteklovLean.FiniteL2Gluing

variable {A : Type*} [MeasurableSpace A] (μ : Measure A)
  {D U : Set A} (hD : MeasurableSet D) (hDU : D ⊆ U)

include hD hDU in
public theorem memLp_extend (v : Lp ℝ 2 (μ.restrict U)) :
    MemLp (D.indicator (v : A → ℝ)) 2 μ :=
  (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr
    ((Lp.memLp v).mono_measure (Measure.restrict_mono hDU le_rfl))

public def extendValue (v : Lp ℝ 2 (μ.restrict U)) : Lp ℝ 2 μ :=
  (memLp_extend μ hD hDU v).toLp _

private theorem extendValue_read (v : Lp ℝ 2 (μ.restrict U)) :
    (extendValue μ hD hDU v : A → ℝ) =ᵐ[μ] D.indicator (v : A → ℝ) :=
  (memLp_extend μ hD hDU v).coeFn_toLp

private theorem extendValue_norm (v : Lp ℝ 2 (μ.restrict U)) :
    ‖extendValue μ hD hDU v‖ ≤ ‖v‖ := by
  rw [extendValue, Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
  exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hDU le_rfl))

public def extendLinear : Lp ℝ 2 (μ.restrict U) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := extendValue μ hD hDU
  map_add' v w := by
    apply Lp.ext
    filter_upwards [extendValue_read μ hD hDU (v + w),
      Lp.coeFn_add (extendValue μ hD hDU v) (extendValue μ hD hDU w),
      extendValue_read μ hD hDU v, extendValue_read μ hD hDU w,
      ae_imp_of_ae_restrict (Lp.coeFn_add v w)] with a ha hs hv hw hadd
    by_cases hd : a ∈ D
    · simp only [ha, hs, hv, hw, indicator_of_mem hd, Pi.add_apply, hadd (hDU hd)]
    · simp only [ha, hs, hv, hw, indicator_of_notMem hd, Pi.add_apply, add_zero]
  map_smul' b v := by
    change extendValue μ hD hDU (b • v) = b • extendValue μ hD hDU v
    apply Lp.ext
    filter_upwards [extendValue_read μ hD hDU (b • v),
      Lp.coeFn_smul b (extendValue μ hD hDU v), extendValue_read μ hD hDU v,
      ae_imp_of_ae_restrict (Lp.coeFn_smul b v)] with a ha hs hv hsmul
    by_cases hd : a ∈ D
    · simp only [ha, hs, hv, indicator_of_mem hd, Pi.smul_apply, hsmul (hDU hd)]
    · simp only [ha, hs, hv, indicator_of_notMem hd, Pi.smul_apply, smul_zero]

/-- Restrict a local L² class to a smaller measurable piece and extend by zero. -/
def extend : Lp ℝ 2 (μ.restrict U) →L[ℝ] Lp ℝ 2 μ :=
  (extendLinear μ hD hDU).mkContinuous 1 (by
    intro v
    change ‖extendValue μ hD hDU v‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using extendValue_norm μ hD hDU v)

/-- Extension reads the actual local representative on the selected piece and zero outside. -/
theorem extend_coe_ae (v : Lp ℝ 2 (μ.restrict U)) :
    (extend μ hD hDU v : A → ℝ) =ᵐ[μ] D.indicator (v : A → ℝ) :=
  extendValue_read μ hD hDU v

/-- Zero extension after restriction is a contraction. -/
theorem norm_extend_le (v : Lp ℝ 2 (μ.restrict U)) : ‖extend μ hD hDU v‖ ≤ ‖v‖ :=
  extendValue_norm μ hD hDU v

variable {r : ℕ} (U : Fin r → Set A) (hU : ∀ i, MeasurableSet (U i))

include hU in
private theorem measurable_disjointed (i : Fin r) : MeasurableSet (disjointed U i) := by
  rw [disjointed_eq_inter_compl]
  exact (hU i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hU j).compl)

/-- A continuous linear gluing map on actual local L² classes for a finite cover. -/
def glue : (∀ i, Lp ℝ 2 (μ.restrict (U i))) →L[ℝ] Lp ℝ 2 μ :=
  ∑ i, (extend μ (by exact measurable_disjointed U hU i) (disjointed_subset U i)).comp
    (ContinuousLinearMap.proj i)

/-- The global norm is bounded by the sum of the original local norms. -/
theorem norm_glue_le (v : ∀ i, Lp ℝ 2 (μ.restrict (U i))) :
    ‖glue μ U hU v‖ ≤ ∑ i, ‖v i‖ := by
  simp only [glue, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_extend_le μ _ _ (v i))

private theorem glue_read (v : ∀ i, Lp ℝ 2 (μ.restrict (U i))) :
    (glue μ U hU v : A → ℝ) =ᵐ[μ] fun a ↦ ∑ i, (disjointed U i).indicator (v i : A → ℝ) a := by
  simp only [glue, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  have H : ∀ᵐ a ∂μ, ∀ i, (extend μ (measurable_disjointed U hU i) (disjointed_subset U i)
      (v i) : A → ℝ) a = (disjointed U i).indicator (v i : A → ℝ) a :=
    ae_all_iff.mpr fun i ↦ extend_coe_ae μ (measurable_disjointed U hU i) (disjointed_subset U i) (v i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i ↦ extend μ (measurable_disjointed U hU i) (disjointed_subset U i) (v i)), H] with a ha h
  rw [ha]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ ↦ h i)

/-- Pairwise agreement on real intersections recovers each original local class. -/
theorem glue_coe_ae (v : ∀ i, Lp ℝ 2 (μ.restrict (U i)))
    (hcompat : ∀ i j, (v i : A → ℝ) =ᵐ[μ.restrict (U i ∩ U j)] (v j : A → ℝ)) (j : Fin r) :
    (glue μ U hU v : A → ℝ) =ᵐ[μ.restrict (U j)] (v j : A → ℝ) := by
  classical
  have hc : ∀ᵐ a ∂μ, ∀ i, a ∈ U i ∩ U j → (v i : A → ℝ) a = (v j : A → ℝ) a :=
    ae_all_iff.mpr fun i ↦ ae_imp_of_ae_restrict (hcompat i j)
  apply (ae_restrict_iff' (hU j)).mpr
  filter_upwards [glue_read μ U hU v, hc] with a ha hc
  intro haj
  have hau : a ∈ ⋃ i, disjointed U i := by
    rw [iUnion_disjointed]
    exact mem_iUnion.mpr ⟨j, haj⟩
  obtain ⟨i, hai⟩ := mem_iUnion.mp hau
  rw [ha, Finset.sum_eq_single i]
  · rw [indicator_of_mem hai]
    exact hc i ⟨disjointed_subset U i hai, haj⟩
  · intro k _ hki
    apply indicator_of_notMem
    intro hak
    exact (Set.disjoint_left.mp (disjoint_disjointed U hki)) hak hai
  · simp

/-- Local readings determine a global L² class when the measure is supported on the cover. -/
theorem unique (hcover : μ.restrict (⋃ i, U i) = μ) (v w : Lp ℝ 2 μ)
    (heq : ∀ i, (v : A → ℝ) =ᵐ[μ.restrict (U i)] (w : A → ℝ)) : v = w := by
  apply Lp.ext
  have h := (ae_restrict_iUnion_iff U (fun a ↦ (v : A → ℝ) a = (w : A → ℝ) a)).mpr heq
  rwa [hcover] at h

end SteklovLean.FiniteL2Gluing

section AxiomCheck

/-- info: 'SteklovLean.FiniteL2Gluing.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteL2Gluing.extend

/-- info: 'SteklovLean.FiniteL2Gluing.extend_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteL2Gluing.extend_coe_ae

/-- info: 'SteklovLean.FiniteL2Gluing.norm_extend_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteL2Gluing.norm_extend_le

/-- info: 'SteklovLean.FiniteL2Gluing.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteL2Gluing.glue

/-- info: 'SteklovLean.FiniteL2Gluing.norm_glue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteL2Gluing.norm_glue_le

/-- info: 'SteklovLean.FiniteL2Gluing.glue_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteL2Gluing.glue_coe_ae

/-- info: 'SteklovLean.FiniteL2Gluing.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteL2Gluing.unique

end AxiomCheck
