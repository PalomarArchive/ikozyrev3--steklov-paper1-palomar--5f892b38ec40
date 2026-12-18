module

public import SteklovLean.PeriodicSmoothCollarUniformity

@[expose] public section

/-! Uniform smooth positive coefficients from local old-side readings.
Periodicity is needed only on the already available old strip. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric Manifold
open scoped Topology ContDiff
namespace SteklovLean.PeriodicPositiveCollarUniformity

/-- Positivity near each seam point propagates uniformly around a periodic seam. -/
theorem exists_uniform_positive_strip {f : ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : ∀ t : ℝ, Periodic (fun s => f (t,s)) T)
    (hloc : ∀ s : ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0,s) ∈ U ∧
      ∀ q ∈ U, q.1 ≤ 0 → 0 < f q) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ), 0 < f q := by
  classical
  choose U hU hsU hpU using hloc
  let W : Set (ℝ × ℝ) := ⋃ s : ℝ, U s
  have hW : IsOpen W := isOpen_iUnion hU
  have hsW : ({0} : Set ℝ) ×ˢ Icc 0 T ⊆ W := by
    rintro ⟨t,s⟩ ⟨ht,_⟩
    have ht' : t = 0 := ht
    subst t
    exact mem_iUnion.mpr ⟨s,hsU s⟩
  obtain ⟨V,A,hV,hA,h0V,hKA,hVA⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hsW
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV 0 (h0V (by simp))
  refine ⟨r,hr,?_⟩
  intro q hq
  let n := toIcoDiv hT 0 q.2
  have hn : q.2 - n • T ∈ Ico 0 T := by
    simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hT 0 q.2
  have hRq : (q.1,q.2-n • T) ∈ W := by
    apply hVA
    refine ⟨hrV ?_,hKA ⟨hn.1,le_of_lt hn.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨hq.1.1,lt_of_le_of_lt hq.1.2 hr⟩
  obtain ⟨s,hs⟩ := mem_iUnion.mp hRq
  have hp := hpU s _ hs hq.1.2
  have he := (hper q.1).sub_zsmul_eq (x := q.2) n
  change f (q.1,q.2-n • T) = f q at he
  rwa [he] at hp

/-- Periodicity on one existing strip and smooth positive local half-rectangles
give a single smaller strip with both properties, for the ORIGINAL coefficient. -/
theorem exists_uniform_smooth_positive_strip {f : ℝ × ℝ → ℝ} {T R : ℝ}
    (hT : 0 < T) (hR : 0 < R)
    (hper : ∀ t ∈ Ioc (-R) 0, Periodic (fun s => f (t,s)) T)
    (hloc : ∀ s : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ContDiffOn ℝ ∞ f (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∧
      ∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), 0 < f q) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ContDiffOn ℝ ∞ f (Ioc (-r) 0 ×ˢ univ) ∧
      ∀ q ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ), 0 < f q := by
  classical
  let g : ℝ × ℝ → ℝ := fun q => if q.1 ∈ Ioc (-R) 0 then f q else 1
  have hgp : ∀ t : ℝ, Periodic (fun s => g (t,s)) T := by
    intro t s
    by_cases ht : t ∈ Ioc (-R) 0
    · simpa only [g,if_pos ht] using hper t ht s
    · simp only [g,if_neg ht]
  have hl : ∀ s : ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0,s) ∈ U ∧
      ContDiffOn ℝ ∞ g (U ∩ (Iic 0 ×ˢ univ)) ∧
      ∀ q ∈ U, q.1 ≤ 0 → 0 < g q := by
    intro s
    obtain ⟨δ,hδ,hd,hp⟩ := hloc s
    let U : Set (ℝ × ℝ) := Ioi (-min δ R) ×ˢ Ioo (s-δ) (s+δ)
    have hu : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
    have hs : ((0,s) : ℝ × ℝ) ∈ U := by
      have hmin := lt_min hδ hR
      exact ⟨by change -min δ R < (0 : ℝ); linarith,
        ⟨by linarith,by linarith⟩⟩
    have hm {q : ℝ × ℝ} (hq : q ∈ U) (ho : q.1 ≤ 0) :
        q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ) ∧ q.1 ∈ Ioc (-R) 0 := by
      have hlo : -min δ R < q.1 := hq.1
      have hδR := min_le_left δ R
      have hRδ := min_le_right δ R
      exact ⟨⟨⟨by linarith,ho⟩,hq.2⟩,⟨by linarith,ho⟩⟩
    refine ⟨U,hu,hs,?_,?_⟩
    · apply (hd.mono (fun q hq => (hm hq.1 hq.2.1).1)).congr
      intro q hq
      exact if_pos (hm hq.1 hq.2.1).2
    · intro q hq ho
      change 0 < if q.1 ∈ Ioc (-R) 0 then f q else 1
      rw [if_pos (hm hq ho).2]
      exact hp q (hm hq ho).1
  obtain ⟨a,ha,hda⟩ := PeriodicSmoothCollarUniformity.exists_uniform_smooth_strip hT hgp
    (fun s => by obtain ⟨U,hU,hs,hd,_⟩ := hl s; exact ⟨U,hU,hs,hd.contMDiffOn⟩)
  obtain ⟨b,hb,hpb⟩ := exists_uniform_positive_strip hT hgp
    (fun s => by obtain ⟨U,hU,hs,_,hp⟩ := hl s; exact ⟨U,hU,hs,hp⟩)
  let r := min R (min a b)
  have hr : 0 < r := lt_min hR (lt_min ha hb)
  have hrR : r ≤ R := min_le_left _ _
  have hra : r ≤ a := (min_le_right R (min a b)).trans (min_le_left a b)
  have hrb : r ≤ b := (min_le_right R (min a b)).trans (min_le_right a b)
  have hsub {d : ℝ} (hrd : r ≤ d) : Ioc (-r) 0 ×ˢ (univ : Set ℝ) ⊆ Ioc (-d) 0 ×ˢ univ :=
    fun q hq => ⟨⟨by linarith [hq.1.1],hq.1.2⟩,mem_univ _⟩
  have he : EqOn f g (Ioc (-r) 0 ×ˢ (univ : Set ℝ)) := by
    intro q hq
    exact (if_pos ((hsub hrR hq).1)).symm
  refine ⟨r,hr,hrR,(hda.contDiffOn.mono (hsub hra)).congr (fun q hq => he hq),?_⟩
  intro q hq
  rw [he hq]
  exact hpb q (hsub hrb hq)

end SteklovLean.PeriodicPositiveCollarUniformity

/-- info: 'SteklovLean.PeriodicPositiveCollarUniformity.exists_uniform_positive_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicPositiveCollarUniformity.exists_uniform_positive_strip

/-- info: 'SteklovLean.PeriodicPositiveCollarUniformity.exists_uniform_smooth_positive_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicPositiveCollarUniformity.exists_uniform_smooth_positive_strip
