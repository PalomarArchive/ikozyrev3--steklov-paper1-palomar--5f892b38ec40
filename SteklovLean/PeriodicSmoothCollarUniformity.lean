module

public import SteklovLean.CompactOneSidedCollar
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

/-! Local old-side smoothness along a periodic seam gives a positive uniform
smooth strip. Integer translations preserve the original map and old half-plane. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric Manifold
open scoped Topology ContDiff
namespace SteklovLean.PeriodicSmoothCollarUniformity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

/-- Smoothness is local relative to the SAME old half-plane; compactness of one
period and exact periodicity extend the radius to every real angular parameter. -/
theorem exists_uniform_smooth_strip {f : ℝ × ℝ → M} {T : ℝ} (hT : 0 < T)
    (hper : ∀ t : ℝ, Periodic (fun s => f (t,s)) T)
    (hloc : ∀ s : ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0,s) ∈ U ∧
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ f (U ∩ (Iic 0 ×ˢ univ))) :
    ∃ r : ℝ, 0 < r ∧ ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ f (Ioc (-r) 0 ×ˢ univ) := by
  classical
  choose U hU hsU hdU using hloc
  let W : Set (ℝ × ℝ) := ⋃ s : ℝ, U s
  have hW : IsOpen W := isOpen_iUnion hU
  have hsW : ({0} : Set ℝ) ×ˢ Icc 0 T ⊆ W := by
    rintro ⟨t,s⟩ ⟨ht,_⟩
    have ht' : t = 0 := ht
    subst t
    exact mem_iUnion.mpr ⟨s,hsU s⟩
  have hdW {q : ℝ × ℝ} (hq : q ∈ W) (ho : q ∈ Iic 0 ×ˢ (univ : Set ℝ)) :
      ContMDiffWithinAt 𝓘(ℝ,ℝ × ℝ) I ∞ f (Iic 0 ×ˢ univ) q := by
    obtain ⟨s,hqs⟩ := mem_iUnion.mp hq
    apply (hdU s q ⟨hqs,ho⟩).mono_of_mem_nhdsWithin
    exact inter_mem (mem_nhdsWithin_of_mem_nhds ((hU s).mem_nhds hqs)) self_mem_nhdsWithin
  obtain ⟨V,A,hV,hA,h0V,hKA,hVA⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hsW
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV 0 (h0V (by simp))
  refine ⟨r,hr,?_⟩
  intro q hq
  let n := toIcoDiv hT 0 q.2
  let R : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,p.2 - n • T)
  have hn : q.2 - n • T ∈ Ico 0 T := by
    simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hT 0 q.2
  have hRq : R q ∈ W := by
    apply hVA
    refine ⟨hrV ?_,hKA ⟨hn.1,le_of_lt hn.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨hq.1.1,lt_of_le_of_lt hq.1.2 hr⟩
  have hd := hdW hRq ⟨hq.1.2,mem_univ _⟩
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have hm : MapsTo R (Iic 0 ×ˢ (univ : Set ℝ)) (Iic 0 ×ˢ univ) :=
    fun p hp => ⟨hp.1,mem_univ _⟩
  have hh := hd.comp q hR.contMDiff.contMDiffAt.contMDiffWithinAt hm
  have he : f ∘ R = f := by
    funext p
    exact (hper p.1).sub_zsmul_eq n
  rw [he] at hh
  exact hh.mono (fun p hp => ⟨hp.1.2,mem_univ _⟩)

end SteklovLean.PeriodicSmoothCollarUniformity

/-- info: 'SteklovLean.PeriodicSmoothCollarUniformity.exists_uniform_smooth_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicSmoothCollarUniformity.exists_uniform_smooth_strip
