module

public import SteklovLean.SmoothFieldOneSidedUniqueness

@[expose] public section

/-! Uniform ODE uniqueness for families defined only on the old time side.
Both continuity and derivatives are relative; no extension across the seam
is required, which permits application after a boundary chart change. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldRelativeUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform uniqueness with only relative continuity and derivatives on the
nonpositive time side, including the initial seam. -/
theorem exists_old_side_eq {P : Type*} [PseudoMetricSpace P]
    {f : E → E} {x₀ : P} {z₀ : E} {α β : P × ℝ → E} {W : Set (P × ℝ)}
    (hW : IsOpen W) (h0 : (x₀,0) ∈ W)
    (hf : ContDiffAt ℝ 1 f z₀)
    (hα : ContinuousOn α (W ∩ (univ ×ˢ Iic 0)))
    (hβ : ContinuousOn β (W ∩ (univ ×ˢ Iic 0)))
    (hα0 : α (x₀,0) = z₀) (hβ0 : β (x₀,0) = z₀)
    (hinit : ∀ x, (x,0) ∈ W → α (x,0) = β (x,0))
    (hdα : ∀ p ∈ W, p.2 ≤ 0 →
      HasDerivWithinAt (fun t => α (p.1,t)) (f (α p)) (Iic 0) p.2)
    (hdβ : ∀ p ∈ W, p.2 ≤ 0 →
      HasDerivWithinAt (fun t => β (p.1,t)) (f (β p)) (Iic 0) p.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc (-r) 0, α (x,t) = β (x,t) := by
  obtain ⟨K, S, hS, hLip⟩ := hf.exists_lipschitzOnWith
  let D := W ∩ (univ ×ˢ Iic (0 : ℝ))
  have hbase : (x₀, (0 : ℝ)) ∈ D := ⟨h0, mem_univ _, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have hmα : α ⁻¹' S ∈ 𝓝[D] (x₀, (0 : ℝ)) := by
    apply hα (x₀,0) hbase
    rwa [hα0]
  have hmβ : β ⁻¹' S ∈ 𝓝[D] (x₀, (0 : ℝ)) := by
    apply hβ (x₀,0) hbase
    rwa [hβ0]
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hmα hmβ)
  obtain ⟨ρ, hρ, hbW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0)
  let r := min δ ρ
  have hr : 0 < r := lt_min hδ hρ
  have hmem : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc (-r) 0,
      (x,t) ∈ D ∧ α (x,t) ∈ S ∧ β (x,t) ∈ S := by
    intro x hx t ht
    have hp : (x,t) ∈ ball (x₀, (0 : ℝ)) r := by
      rw [← ball_prod_same]
      refine ⟨hx, ?_⟩
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨ht.1, lt_of_le_of_lt ht.2 hr⟩
    have hpD : (x,t) ∈ D := ⟨hbW (ball_subset_ball (min_le_right _ _) hp), mem_univ _, ht.2⟩
    exact ⟨hpD, hb ⟨ball_subset_ball (min_le_left _ _) hp, hpD⟩⟩
  refine ⟨r, hr, ?_⟩
  intro x hx t ht
  have hsub : Icc t 0 ⊆ Ioc (-r) 0 := fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
  have hmaps : MapsTo (fun s : ℝ => (x,s)) (Icc t 0) D :=
    fun s hs => (hmem x hx s (hsub hs)).1
  have hca : ContinuousOn (fun s => α (x,s)) (Icc t 0) :=
    hα.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
  have hcb : ContinuousOn (fun s => β (x,s)) (Icc t 0) :=
    hβ.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
  have heq := ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => hLip) hca
    (fun s hs => (hdα (x,s) (hmem x hx s (hsub ⟨le_of_lt hs.1, hs.2⟩)).1.1 hs.2).mono
      (Iic_subset_Iic.mpr hs.2))
    (fun s hs => (hmem x hx s (hsub ⟨le_of_lt hs.1, hs.2⟩)).2.1) hcb
    (fun s hs => (hdβ (x,s) (hmem x hx s (hsub ⟨le_of_lt hs.1, hs.2⟩)).1.1 hs.2).mono
      (Iic_subset_Iic.mpr hs.2))
    (fun s hs => (hmem x hx s (hsub ⟨le_of_lt hs.1, hs.2⟩)).2.2)
    (hinit x (hmem x hx 0 ⟨by linarith, le_rfl⟩).1.1)
  exact heq ⟨le_rfl, ht.2⟩

/-- Different continuation fields may be compared using only their agreement
on retained old-side states, with all curve regularity still one-sided. -/
theorem exists_old_side_eq_of_eqOn {P : Type*} [PseudoMetricSpace P]
    {f g : E → E} {K : Set E} {x₀ : P} {z₀ : E} {α β : P × ℝ → E} {W : Set (P × ℝ)}
    (hW : IsOpen W) (h0 : (x₀,0) ∈ W) (hf : ContDiffAt ℝ 1 f z₀) (hfg : EqOn f g K)
    (hα : ContinuousOn α (W ∩ (univ ×ˢ Iic 0)))
    (hβ : ContinuousOn β (W ∩ (univ ×ˢ Iic 0)))
    (hα0 : α (x₀,0) = z₀) (hβ0 : β (x₀,0) = z₀)
    (hinit : ∀ x, (x,0) ∈ W → α (x,0) = β (x,0))
    (hdα : ∀ p ∈ W, p.2 ≤ 0 →
      HasDerivWithinAt (fun t => α (p.1,t)) (f (α p)) (Iic 0) p.2)
    (hdβ : ∀ p ∈ W, p.2 ≤ 0 →
      HasDerivWithinAt (fun t => β (p.1,t)) (g (β p)) (Iic 0) p.2)
    (hK : ∀ p ∈ W, p.2 ≤ 0 → β p ∈ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc (-r) 0, α (x,t) = β (x,t) := by
  apply exists_old_side_eq hW h0 hf hα hβ hα0 hβ0 hinit hdα
  intro p hp ht
  rw [hfg (hK p hp ht)]
  exact hdβ p hp ht

end SteklovLean.SmoothFieldRelativeUniqueness

/-- info: 'SteklovLean.SmoothFieldRelativeUniqueness.exists_old_side_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldRelativeUniqueness.exists_old_side_eq

/-- info: 'SteklovLean.SmoothFieldRelativeUniqueness.exists_old_side_eq_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldRelativeUniqueness.exists_old_side_eq_of_eqOn
