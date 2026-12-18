module

public import SteklovLean.FlatCapFullFermiMetric
public import SteklovLean.PeriodicSeamTransition

@[expose] public section

/-! Actual periodic seam transitions preserve the full Fermi metric tensor. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.SeamMetricTransition
open FlatCapFullFermiMetric PhysicalCapSeamMap

/-- Equality modulo the genuine angular period preserves the tensor value. -/
theorem tensor_eq_of_fibers (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hper : ∀ u θ, φ (u,θ+2*Real.pi) = φ (u,θ))
    {p q : ℝ × ℝ} (ht : p.1 = q.1)
    (hθ : (p.2 : AddCircle (2*Real.pi)) = q.2) : tensor φ c p = tensor φ c q := by
  have hκ : Function.Periodic (fun θ => SmoothFlatCapCoefficient.coefficient φ c (q.1,θ))
      (2*Real.pi) := fun θ => SmoothFlatCapCoefficient.periodic φ c (2*Real.pi) q.1 θ (hper q.1 θ)
  have he := congrArg hκ.lift hθ
  rw [hκ.lift_coe,hκ.lift_coe] at he
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [tensor_apply,tensor_apply]
  have hcoeff : SmoothFlatCapCoefficient.coefficient φ c p =
      SmoothFlatCapCoefficient.coefficient φ c q := by
    change SmoothFlatCapCoefficient.coefficient φ c (p.1,p.2) =
      SmoothFlatCapCoefficient.coefficient φ c (q.1,q.2)
    rw [ht]
    exact he
  rw [hcoeff]

/-- The local angular translation forced by periodic fibers has identity derivative. -/
theorem fderiv_eq_id {f : (ℝ × ℝ) → ℝ × ℝ} {p : ℝ × ℝ}
    (hc : ContinuousAt f p)
    (hf : ∀ᶠ q in 𝓝 p, (f q).1 = q.1 ∧ ((f q).2 : AddCircle (2*Real.pi)) = q.2) :
    fderiv ℝ f p = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [(PeriodicSeamTransition.eventually_translation hc hf).fderiv_eq]
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add_const ((f p).2-p.2))
  rw [hd.fderiv]
  ext v <;> rfl

/-- No transition derivative or metric agreement is assumed: both follow
from the literal common seam map and its already proved periodic fibers. -/
theorem preserves_tensor {Z : Type*} [TopologicalSpace Z] {r ε : ℝ}
    (Φ : Domain r ε → Z)
    (hf : ∀ p q : Domain r ε, Φ p = Φ q →
      p.val.1 = q.val.1 ∧ (p.val.2 : AddCircle (2*Real.pi)) = q.val.2)
    (e f : OpenPartialHomeomorph (ℝ × ℝ) Z)
    (heD : e.source ⊆ Domain r ε) (hfD : f.source ⊆ Domain r ε)
    (he : ∀ q : Domain r ε, q.val ∈ e.source → e q.val = Φ q)
    (hg : ∀ q : Domain r ε, q.val ∈ f.source → f q.val = Φ q)
    (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hper : ∀ u θ, φ (u,θ+2*Real.pi) = φ (u,θ))
    {p : ℝ × ℝ} (hp : p ∈ (e.trans f.symm).source) (v w : ℝ × ℝ) :
    tensor φ c (f.symm (e p))
      (fderiv ℝ (fun q => f.symm (e q)) p v)
      (fderiv ℝ (fun q => f.symm (e q)) p w) = tensor φ c p v w := by
  have hcont : ContinuousAt (fun q => f.symm (e q)) p := (e.trans f.symm).continuousAt hp
  have hlocal : ∀ᶠ q in 𝓝 p, (f.symm (e q)).1 = q.1 ∧
      ((f.symm (e q)).2 : AddCircle (2*Real.pi)) = q.2 := by
    filter_upwards [(e.trans f.symm).open_source.mem_nhds hp] with q hq
    have hqe : q ∈ e.source := hq.1
    have hqf : f.symm (e q) ∈ f.source := f.mapsTo_symm hq.2
    have hsame : Φ ⟨f.symm (e q),hfD hqf⟩ = Φ ⟨q,heD hqe⟩ := by
      rw [← hg _ hqf,← he _ hqe]
      exact f.right_inv hq.2
    exact hf _ _ hsame
  rw [fderiv_eq_id hcont hlocal]
  have hp' := hlocal.self_of_nhds
  exact congrArg (fun B => B v w) (tensor_eq_of_fibers φ c hper hp'.1 hp'.2)
end SteklovLean.SeamMetricTransition

/-- info: 'SteklovLean.SeamMetricTransition.preserves_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SeamMetricTransition.preserves_tensor
