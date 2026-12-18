module

public import SteklovLean.SmoothFieldFamilyUniqueness

@[expose] public section

/-! Uniform uniqueness on the old side only. Continuations across a boundary
need not satisfy the same ODE on the other side. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldOneSidedUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nearby families with the same initial data agree for uniformly small
nonpositive times. The ODE hypotheses are only imposed for those times. -/
theorem exists_old_side_eq {P : Type*} [PseudoMetricSpace P]
    {f : E → E} {x₀ : P} {z₀ : E} {α β : P × ℝ → E}
    (hf : ContDiffAt ℝ 1 f z₀)
    (hα : ContinuousAt α (x₀, (0 : ℝ))) (hβ : ContinuousAt β (x₀, (0 : ℝ)))
    (hα0 : α (x₀, 0) = z₀) (hβ0 : β (x₀, 0) = z₀)
    (hinit : ∀ᶠ x in 𝓝 x₀, α (x, 0) = β (x, 0))
    (hdα : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.2 ≤ 0 →
      HasDerivAt (fun t => α (p.1, t)) (f (α p)) p.2)
    (hdβ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.2 ≤ 0 →
      HasDerivAt (fun t => β (p.1, t)) (f (β p)) p.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc (-r) 0, α (x,t) = β (x,t) := by
  obtain ⟨K, S, hS, hLip⟩ := hf.exists_lipschitzOnWith
  have hmα : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), α p ∈ S := by
    apply hα.preimage_mem_nhds
    rwa [hα0]
  have hmβ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), β p ∈ S := by
    apply hβ.preimage_mem_nhds
    rwa [hβ0]
  have hi : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), α (p.1,0) = β (p.1,0) :=
    (continuous_fst.continuousAt (x := (x₀, (0 : ℝ)))).tendsto.eventually hinit
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hdα.and (hdβ.and (hmα.and (hmβ.and hi))))
  have hprod : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc (-r) 0,
      HasDerivAt (fun s => α (x,s)) (f (α (x,t))) t ∧
      HasDerivAt (fun s => β (x,s)) (f (β (x,t))) t ∧
      α (x,t) ∈ S ∧ β (x,t) ∈ S ∧ α (x,0) = β (x,0) := by
    intro x hx t ht
    have hmem : (x,t) ∈ ball (x₀, (0 : ℝ)) r := by
      rw [← ball_prod_same]
      refine ⟨hx, ?_⟩
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨ht.1, lt_of_le_of_lt ht.2 hr⟩
    have hh := hb hmem
    exact ⟨hh.1 ht.2, hh.2.1 ht.2, hh.2.2⟩
  refine ⟨r, hr, ?_⟩
  intro x hx t ht
  have hsub : Icc t 0 ⊆ Ioc (-r) 0 := by
    intro s hs
    exact ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
  have heq := ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => hLip)
    (fun s hs => (hprod x hx s (hsub hs)).1.continuousAt.continuousWithinAt)
    (fun s hs => (hprod x hx s (hsub ⟨le_of_lt hs.1, hs.2⟩)).1.hasDerivWithinAt)
    (fun s hs => (hprod x hx s (hsub ⟨le_of_lt hs.1, hs.2⟩)).2.2.1)
    (fun s hs => (hprod x hx s (hsub hs)).2.1.continuousAt.continuousWithinAt)
    (fun s hs => (hprod x hx s (hsub ⟨le_of_lt hs.1, hs.2⟩)).2.1.hasDerivWithinAt)
    (fun s hs => (hprod x hx s (hsub ⟨le_of_lt hs.1, hs.2⟩)).2.2.2.1)
    (hprod x hx 0 ⟨by linarith, le_rfl⟩).2.2.2.2
  exact heq ⟨le_rfl, ht.2⟩

/-- Two different continuations give the same old-side trajectories whenever
their fields agree on the retained old-side states. No agreement outside K
and no equality of the two continuations near the seam is required. -/
theorem exists_old_side_eq_of_eqOn {P : Type*} [PseudoMetricSpace P]
    {f g : E → E} {K : Set E} {x₀ : P} {z₀ : E} {α β : P × ℝ → E}
    (hf : ContDiffAt ℝ 1 f z₀) (hfg : EqOn f g K)
    (hα : ContinuousAt α (x₀, (0 : ℝ))) (hβ : ContinuousAt β (x₀, (0 : ℝ)))
    (hα0 : α (x₀,0) = z₀) (hβ0 : β (x₀,0) = z₀)
    (hinit : ∀ᶠ x in 𝓝 x₀, α (x,0) = β (x,0))
    (hdα : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.2 ≤ 0 →
      HasDerivAt (fun t => α (p.1,t)) (f (α p)) p.2)
    (hdβ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.2 ≤ 0 →
      HasDerivAt (fun t => β (p.1,t)) (g (β p)) p.2)
    (hK : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.2 ≤ 0 → β p ∈ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc (-r) 0, α (x,t) = β (x,t) := by
  apply exists_old_side_eq hf hα hβ hα0 hβ0 hinit hdα
  filter_upwards [hdβ, hK] with p hp hmem
  intro ht
  rw [hfg (hmem ht)]
  exact hp ht

end SteklovLean.SmoothFieldOneSidedUniqueness

/-- info: 'SteklovLean.SmoothFieldOneSidedUniqueness.exists_old_side_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldOneSidedUniqueness.exists_old_side_eq

/-- info: 'SteklovLean.SmoothFieldOneSidedUniqueness.exists_old_side_eq_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldOneSidedUniqueness.exists_old_side_eq_of_eqOn
