module

public import SteklovLean.SmoothFieldJointC1

@[expose] public section

/-! Uniform local identification of solution families, rather than a
separate time germ for each initial point. This permits regularity transfer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldFamilyUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two continuous local solution families with the same nearby initial
data agree on one product neighborhood of the initial point and time. -/
theorem eventuallyEq_families {P : Type*} [PseudoMetricSpace P]
    {f : E → E} {x₀ : P} {z₀ : E} {α β : P × ℝ → E}
    (hf : ContDiffAt ℝ 1 f z₀)
    (hα : ContinuousAt α (x₀, (0 : ℝ))) (hβ : ContinuousAt β (x₀, (0 : ℝ)))
    (hα0 : α (x₀, 0) = z₀) (hβ0 : β (x₀, 0) = z₀)
    (hinit : ∀ᶠ x in 𝓝 x₀, α (x, 0) = β (x, 0))
    (hdα : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)),
      HasDerivAt (fun t => α (p.1, t)) (f (α p)) p.2)
    (hdβ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)),
      HasDerivAt (fun t => β (p.1, t)) (f (β p)) p.2) :
    α =ᶠ[𝓝 (x₀, (0 : ℝ))] β := by
  obtain ⟨K, S, hS, hLip⟩ := hf.exists_lipschitzOnWith
  have hmemα : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), α p ∈ S := by
    apply hα.preimage_mem_nhds
    rwa [hα0]
  have hmemβ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), β p ∈ S := by
    apply hβ.preimage_mem_nhds
    rwa [hβ0]
  have hi : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), α (p.1, 0) = β (p.1, 0) :=
    (continuous_fst.continuousAt (x := (x₀, (0 : ℝ)))).tendsto.eventually hinit
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hdα.and (hdβ.and (hmemα.and (hmemβ.and hi))))
  have hprod : ∀ x ∈ ball x₀ r, ∀ t ∈ ball (0 : ℝ) r,
      HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t ∧
      HasDerivAt (fun s => β (x, s)) (f (β (x, t))) t ∧
      α (x, t) ∈ S ∧ β (x, t) ∈ S ∧ α (x, 0) = β (x, 0) := by
    intro x hx t ht
    apply hball (a := (x, t))
    rw [← ball_prod_same]
    exact ⟨hx, ht⟩
  filter_upwards [ball_mem_nhds (x₀, (0 : ℝ)) hr] with p hp
  have hp' : p.1 ∈ ball x₀ r ∧ p.2 ∈ ball (0 : ℝ) r := by
    simpa only [← ball_prod_same, mem_prod] using hp
  have ht : ∀ t ∈ Ioo (-r) r, t ∈ ball (0 : ℝ) r := by
    intro t ht
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using ht
  have heq := ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => hLip) (show (0 : ℝ) ∈ Ioo (-r) r by constructor <;> linarith)
    (fun t h => ⟨(hprod p.1 hp'.1 t (ht t h)).1, (hprod p.1 hp'.1 t (ht t h)).2.2.1⟩)
    (fun t h => ⟨(hprod p.1 hp'.1 t (ht t h)).2.1, (hprod p.1 hp'.1 t (ht t h)).2.2.2.1⟩)
    (hprod p.1 hp'.1 0 (mem_ball_self hr)).2.2.2.2
  apply heq
  simpa only [mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hp'.2

/-- The smooth lifted field produces a jointly C1 pair consisting of a
trajectory and an operator solving the variational ODE. Identification
with the derivative of a previously chosen flow uses uniform uniqueness. -/
theorem exists_C1_variational_family [CompleteSpace E] {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)), 0 < δ ∧
      ContDiffOn ℝ 1 Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        (Φ (x, t)).1 ∈ U ∧
        HasDerivAt (fun s => Φ (x, s)) (SmoothFieldVariationalFlow.lift f (Φ (x, t))) t := by
  let idE := ContinuousLinearMap.id ℝ E
  have ho : IsOpen (U ×ˢ (univ : Set (E →L[ℝ] E))) := hU.prod isOpen_univ
  obtain ⟨δ, Ψ, hδ, hc, hC1, h0, hode⟩ :=
    SmoothFieldJointC1.exists_joint_C1_family (x₀ := (x₀, idE)) ho
      (SmoothFieldVariationalFlow.smooth_lift hU hf) ⟨hx, mem_univ idE⟩
  have hb : ∀ x ∈ ball x₀ δ, (x, idE) ∈ ball (x₀, idE) δ := by
    intro x hx
    simpa only [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hx
  refine ⟨δ, fun p => (Ψ ((p.1, idE), p.2)).1, hδ, ?_, ?_, ?_⟩
  · exact hC1.comp (by fun_prop) (fun p hp => ⟨hb p.1 hp.1, hp.2⟩)
  · intro x hx
    exact congrArg Prod.fst (h0 (x, idE) (hb x hx))
  · intro x hx t ht
    have h := hode (x, idE) (hb x hx) t ht
    exact ⟨h.2.1.1, h.2.2⟩

end SteklovLean.SmoothFieldFamilyUniqueness

/-- info: 'SteklovLean.SmoothFieldFamilyUniqueness.eventuallyEq_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldFamilyUniqueness.eventuallyEq_families

/-- info: 'SteklovLean.SmoothFieldFamilyUniqueness.exists_C1_variational_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldFamilyUniqueness.exists_C1_variational_family
