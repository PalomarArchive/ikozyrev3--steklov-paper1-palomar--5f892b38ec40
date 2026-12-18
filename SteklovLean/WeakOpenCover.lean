module

public import SteklovLean.WeakSecondAE
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-!
# Gluing fixed weak derivative readings over an open cover

Compact L² control glues by local integrability. A finite smooth partition
of every compact test support glues the weak identities. All pairings are
proved integrable before summing them.
-/

noncomputable section

open MeasureTheory Set Filter Function Manifold
open scoped ENNReal Topology ContDiff BigOperators

namespace SteklovLean.WeakOpenCover

open WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {ι : Type*} {U : ι → Set E} {G : Set E}

omit [BorelSpace E] in
/-- Compact-local L² membership of a fixed scalar glues over arbitrary
open covers. No global measurability of that scalar is an input. -/
theorem memLp_on_compacts (hU : ∀ a, IsOpen (U a)) (hcover : G ⊆ ⋃ a, U a)
    {f : E → ℝ}
    (hf : ∀ a K, IsCompact K → K ⊆ U a → MemLp f 2 (μ.restrict K))
    {K : Set E} (hK : IsCompact K) (hKG : K ⊆ G) :
    MemLp f 2 (μ.restrict K) := by
  have hlocal (x : E) (hx : x ∈ K) :
      ∃ L ∈ 𝓝 x, IsCompact L ∧ MemLp f 2 (μ.restrict L) := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover (hKG hx))
    obtain ⟨L, hxL, hL, hLU⟩ :=
      exists_mem_nhds_isCompact_mapsTo continuous_id ((hU a).mem_nhds ha)
    exact ⟨L, hxL, hL, hf a L hL hLU⟩
  have hlf : LocallyIntegrableOn f K μ := by
    intro x hx
    obtain ⟨L, hxL, hL, hfL⟩ := hlocal x hx
    have : IsFiniteMeasure (μ.restrict L) := isFiniteMeasure_restrict.mpr hL.measure_lt_top.ne
    exact ⟨L, mem_nhdsWithin_of_mem_nhds hxL, hfL.integrable (by norm_num)⟩
  have hl2 : LocallyIntegrableOn (fun x ↦ f x ^ 2) K μ := by
    intro x hx
    obtain ⟨L, hxL, _, hfL⟩ := hlocal x hx
    exact ⟨L, mem_nhdsWithin_of_mem_nhds hxL, hfL.integrable_sq⟩
  exact (memLp_two_iff_integrable_sq (hlf.integrableOn_isCompact hK).aestronglyMeasurable).mpr
    (hl2.integrableOn_isCompact hK)

omit [BorelSpace E] in
/-- Compact L² readings on an open model domain have a measurable
representative on the entire domain. -/
theorem aestronglyMeasurable_on_open (hG : IsOpen G) {f : E → ℝ}
    (hf : ∀ K, IsCompact K → K ⊆ G → MemLp f 2 (μ.restrict K)) :
    AEStronglyMeasurable f (μ.restrict G) := by
  have hl : LocallyIntegrableOn f G μ := by
    intro x hx
    obtain ⟨K, hxK, hK, hKG⟩ :=
      exists_mem_nhds_isCompact_mapsTo continuous_id (hG.mem_nhds hx)
    have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact ⟨K, mem_nhdsWithin_of_mem_nhds hxK, (hf K hK hKG).integrable (by norm_num)⟩
  exact hl.aestronglyMeasurable

/-- A fixed first weak derivative glues over an open cover. Compact
partition functions are constructed for each test; no gluing predicate or
partition is supplied by the caller. -/
theorem weakLine (hU : ∀ a, IsOpen (U a)) (hcover : G ⊆ ⋃ a, U a)
    {f g : E → ℝ} {v : E}
    (H : ∀ a, HasWeakLineDerivAtOnLocallyL2 μ f g v (U a)) :
    HasWeakLineDerivAtOnLocallyL2 μ f g v G := by
  classical
  refine ⟨?_, fun K hK hKG ↦
    ⟨memLp_on_compacts hU hcover (fun a L hL hLU ↦ (H a).2 L hL hLU |>.1) hK hKG,
     memLp_on_compacts hU hcover (fun a L hL hLU ↦ (H a).2 L hL hLU |>.2) hK hKG⟩⟩
  intro φ hφ hφc hφG
  obtain ⟨t, ht⟩ := hφc.elim_finite_subcover U hU (hφG.trans hcover)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E))
    (isClosed_tsupport φ) (fun a : t ↦ U a.1) (fun a ↦ hU a.1) (by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩)
  let ψ (a : t) (x : E) := ρ a x * φ x
  have hs (a : t) : tsupport (ψ a) ⊆ U a.1 :=
    (tsupport_mul_subset_left (f := fun x ↦ ρ a x) (g := φ)).trans (hρ a)
  have hc (a : t) : HasCompactSupport (ψ a) := hφc.mul_left
  have hd (a : t) : ContDiff ℝ ∞ (ψ a) :=
    (contMDiff_iff_contDiff.mp (ρ a).contMDiff).mul hφ
  have heq : φ = fun x ↦ ∑ a : t, ψ a x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · change φ x = ∑ a : t, ρ a x * φ x
      rw [← Finset.sum_mul]
      have hone : ∑ a : t, ρ a x = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      rw [hone, one_mul]
    · have hz := image_eq_zero_of_notMem_tsupport hx
      simp only [ψ, hz, mul_zero, Finset.sum_const_zero]
  have hder (x : E) : fderiv ℝ φ x v = ∑ a : t, fderiv ℝ (ψ a) x v := by
    conv_lhs => rw [heq]
    rw [fderiv_fun_sum (fun a _ ↦ (hd a).differentiable (by simp) x)]
    simp only [sum_apply]
  have hIf (a : t) : Integrable (fun x ↦ f x * fderiv ℝ (ψ a) x v) μ :=
    integrable_mul_fderiv_test_of_memLp_restrict v
      ((H a.1).2 (tsupport (ψ a)) (hc a) (hs a)).1 (hd a) (hc a) Subset.rfl
  have hIg (a : t) : Integrable (fun x ↦ g x * ψ a x) μ :=
    integrable_mul_test_of_memLp_restrict
      ((H a.1).2 (tsupport (ψ a)) (hc a) (hs a)).2 (hd a).continuous (hc a) Subset.rfl
  calc
    (∫ x, f x * fderiv ℝ φ x v ∂μ) =
        ∑ a : t, ∫ x, f x * fderiv ℝ (ψ a) x v ∂μ := by
      simp_rw [hder, Finset.mul_sum]
      exact integral_finsetSum _ (fun a _ ↦ hIf a)
    _ = ∑ a : t, -(∫ x, g x * ψ a x ∂μ) :=
      Finset.sum_congr rfl (fun a _ ↦ (H a.1).1 (ψ a) (hd a) (hc a) (hs a))
    _ = -(∫ x, g x * φ x ∂μ) := by
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun a _ ↦ hIg a)]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.mul_sum, ← congrFun heq x]

/-- Both ordered weak derivative identities and all three compact L²
slots glue for the same fixed readings over the cover. -/
theorem weakSecond (hU : ∀ a, IsOpen (U a)) (hcover : G ⊆ ⋃ a, U a)
    {f g h : E → ℝ} {v w : E}
    (H : ∀ a, HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w (U a)) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w G := by
  have Hfg := weakLine hU hcover (fun a ↦
    show HasWeakLineDerivAtOnLocallyL2 μ f g v (U a) from
      ⟨(H a).1.1, fun K hK hKU ↦
        ⟨((H a).2 K hK hKU).1, ((H a).2 K hK hKU).2.1⟩⟩)
  have Hgh := weakLine hU hcover (fun a ↦
    show HasWeakLineDerivAtOnLocallyL2 μ g h w (U a) from
      ⟨(H a).1.2, fun K hK hKU ↦ ((H a).2 K hK hKU).2⟩)
  exact ⟨⟨Hfg.1, Hgh.1⟩, fun K hK hKG ↦
    ⟨(Hfg.2 K hK hKG).1, (Hgh.2 K hK hKG).1, (Hgh.2 K hK hKG).2⟩⟩

end SteklovLean.WeakOpenCover

/-- info: 'SteklovLean.WeakOpenCover.memLp_on_compacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakOpenCover.memLp_on_compacts

/-- info: 'SteklovLean.WeakOpenCover.weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakOpenCover.weakLine

/-- info: 'SteklovLean.WeakOpenCover.weakSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakOpenCover.weakSecond

/-- info: 'SteklovLean.WeakOpenCover.aestronglyMeasurable_on_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakOpenCover.aestronglyMeasurable_on_open
