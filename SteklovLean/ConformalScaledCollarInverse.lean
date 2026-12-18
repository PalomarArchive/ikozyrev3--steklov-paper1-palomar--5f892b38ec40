module

public import SteklovLean.ConformalScaledGaussForm

@[expose] public section

/-! # Exact transport of original collar inverses under angular normalization -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold Set Filter
open scoped ContDiff Topology
namespace SteklovLean.ConformalScaledCollarInverse
abbrev Plane := ℝ × ℝ

def angularScale (k : ℝ) (q : Plane) : Plane := (q.1,k*q.2)
def angularUnscale (k : ℝ) (q : Plane) : Plane := (q.1,q.2/k)

theorem scale_unscale {k : ℝ} (hk : k ≠ 0) (q : Plane) :
    angularScale k (angularUnscale k q) = q := by
  ext <;> dsimp [angularScale,angularUnscale] <;> field_simp

theorem unscale_scale {k : ℝ} (hk : k ≠ 0) (q : Plane) :
    angularUnscale k (angularScale k q) = q := by
  ext <;> dsimp [angularScale,angularUnscale] <;> field_simp

theorem contDiff_unscale (k : ℝ) : ContDiff ℝ ∞ (angularUnscale k) := by
  unfold angularUnscale
  fun_prop

/-- Normalizing the angular coordinate does not change the actual original
image when the coordinate domain is transformed by the same linear map. -/
theorem image_scaled {X : Type*} (C : Plane → X) (S : Set Plane)
    {k : ℝ} (hk : k ≠ 0) :
    (C ∘ angularScale k) '' (angularScale k ⁻¹' S) = C '' S := by
  apply Subset.antisymm
  · rintro y ⟨q,hq,rfl⟩
    exact ⟨_,hq,rfl⟩
  · rintro y ⟨q,hq,rfl⟩
    refine ⟨angularUnscale k q, ?_, ?_⟩
    · change angularScale k (angularUnscale k q) ∈ S
      rwa [scale_unscale hk]
    · simp only [Function.comp_apply,scale_unscale hk]

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace X] [ChartedSpace H X]

/-- The SAME original inverse becomes (J₁,J₂/k). Its smoothness, neighborhood
coverage and both inverse identities survive on the exactly rescaled domain. -/
theorem scaled_inverse {C : Plane → X} {J : X → Plane} {S : Set Plane}
    {x : X} {k : ℝ} (hk : k ≠ 0)
    (hJ : ContMDiffOn I 𝓘(ℝ,Plane) ∞ J (C '' S))
    (hn : C '' S ∈ 𝓝 x)
    (hl : ∀ q ∈ S, J (C q) = q)
    (hr : ∀ y ∈ C '' S, J y ∈ S ∧ C (J y) = y) :
    let D := angularScale k ⁻¹' S
    let Cn := C ∘ angularScale k
    let Jn := angularUnscale k ∘ J
    ContMDiffOn I 𝓘(ℝ,Plane) ∞ Jn (Cn '' D) ∧
    Cn '' D ∈ 𝓝 x ∧ ContMDiffAt I 𝓘(ℝ,Plane) ∞ Jn x ∧
    (∀ q ∈ D, Jn (Cn q) = q) ∧
    (∀ y ∈ Cn '' D, Jn y ∈ D ∧ Cn (Jn y) = y) := by
  dsimp only
  have he := image_scaled C S hk
  have hsm : ContMDiffOn I 𝓘(ℝ,Plane) ∞ (angularUnscale k ∘ J) (C '' S) := by
    intro y hy
    exact (contDiff_unscale k).contMDiff.contMDiffAt.comp_contMDiffWithinAt y (hJ y hy)
  refine ⟨by rwa [he],by rwa [he],hsm.contMDiffAt hn,?_,?_⟩
  · intro q hq
    change angularUnscale k (J (C (angularScale k q))) = q
    rw [hl _ hq,unscale_scale hk]
  · intro y hy
    rw [he] at hy
    obtain ⟨hyS,hyC⟩ := hr y hy
    constructor
    · change angularScale k (angularUnscale k (J y)) ∈ S
      rwa [scale_unscale hk]
    · change C (angularScale k (angularUnscale k (J y))) = y
      rwa [scale_unscale hk]
end SteklovLean.ConformalScaledCollarInverse

/-- info: 'SteklovLean.ConformalScaledCollarInverse.scaled_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalScaledCollarInverse.scaled_inverse
