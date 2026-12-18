module

public import SteklovLean.PeriodicPositiveCollarUniformity

@[expose] public section

/-! Uniform propagation of a periodic geometric property from local old-side
half-rectangles. No openness of the property itself is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function
namespace SteklovLean.PeriodicCollarProperty

theorem exists_uniform_property_strip {P : ℝ × ℝ → Prop} {T R : ℝ}
    (hT : 0 < T) (hR : 0 < R)
    (hper : ∀ t ∈ Ioc (-R) 0, ∀ s : ℝ, P (t,s+T) ↔ P (t,s))
    (hloc : ∀ s : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), P q) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ q ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ), P q := by
  classical
  let f : ℝ × ℝ → ℝ := fun q => if q.1 ∈ Ioc (-R) 0 then (if P q then 1 else -1) else 1
  have hf : ∀ t : ℝ, Periodic (fun s => f (t,s)) T := by
    intro t s
    by_cases ht : t ∈ Ioc (-R) 0
    · simp only [f,if_pos ht]
      rw [propext (hper t ht s)]
    · simp only [f,if_neg ht]
  have hl : ∀ s : ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0,s) ∈ U ∧
      ∀ q ∈ U, q.1 ≤ 0 → 0 < f q := by
    intro s
    obtain ⟨δ,hδ,hP⟩ := hloc s
    let U : Set (ℝ × ℝ) := Ioi (-min δ R) ×ˢ Ioo (s-δ) (s+δ)
    refine ⟨U,isOpen_Ioi.prod isOpen_Ioo,?_,?_⟩
    · have hm := lt_min hδ hR
      exact ⟨by change -min δ R < (0 : ℝ); linarith,⟨by linarith,by linarith⟩⟩
    · intro q hq ho
      have hlo : -min δ R < q.1 := hq.1
      have hd := min_le_left δ R
      have hRδ := min_le_right δ R
      have ht : q.1 ∈ Ioc (-R) 0 := ⟨by linarith,ho⟩
      have hqP := hP q ⟨⟨by linarith,ho⟩,hq.2⟩
      simp only [f,if_pos ht,if_pos hqP]
      norm_num
  obtain ⟨d,hd,hpos⟩ := PeriodicPositiveCollarUniformity.exists_uniform_positive_strip hT hf hl
  refine ⟨min d R,lt_min hd hR,min_le_right _ _,?_⟩
  intro q hq
  have hqd : q ∈ Ioc (-d) 0 ×ˢ (univ : Set ℝ) := by
    have hm := min_le_left d R
    exact ⟨⟨by linarith [hq.1.1],hq.1.2⟩,mem_univ _⟩
  have hqR : q.1 ∈ Ioc (-R) 0 := by
    have hm := min_le_right d R
    exact ⟨by linarith [hq.1.1],hq.1.2⟩
  have hh := hpos q hqd
  by_contra hn
  simp only [f,if_pos hqR,if_neg hn] at hh
  norm_num at hh

end SteklovLean.PeriodicCollarProperty

/-- info: 'SteklovLean.PeriodicCollarProperty.exists_uniform_property_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicCollarProperty.exists_uniform_property_strip
