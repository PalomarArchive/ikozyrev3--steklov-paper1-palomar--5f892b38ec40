module

public import SteklovLean.PlanarLocalInverse

@[expose] public section

/-! # Gluing genuine local inverses to an entire prescribed target

Injectivity and target image inclusion construct one inverse. The actual local
inverse theorem then proves its C2 regularity at each point. The resulting
open partial homeomorphism has exactly the prescribed target and literal forward map.
-/
noncomputable section
open Set
open scoped ContDiff Topology
namespace SteklovLean.GlobalInverseFromLocal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual invertible derivatives and the proved global injectivity and image
conditions construct a global C2 inverse on the entire chosen open target. -/
theorem exists_global_inverse {g : E → F} {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) (hg : ContDiffOn ℝ 2 g U)
    (hi : InjOn g U) (hs : V ⊆ g '' U)
    (hd : ∀ x ∈ U, ∃ L : E ≃L[ℝ] F, HasFDerivAt g (L : E →L[ℝ] F) x) :
    ∃ e : OpenPartialHomeomorph E F,
      (∀ x, e x = g x) ∧ e.source = U ∩ g ⁻¹' V ∧ e.target = V ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target := by
  let v := Function.invFunOn g U
  have hv (y : F) (hy : y ∈ V) : v y ∈ U ∧ g (v y) = y := Function.invFunOn_pos (hs hy)
  have hleft (x : E) (hx : x ∈ U) : v (g x) = x := hi.leftInvOn_invFunOn hx
  have hcv : ContDiffOn ℝ 2 v V := by
    intro y hy
    let x := v y
    have hx : x ∈ U := (hv y hy).1
    have hxy : g x = y := (hv y hy).2
    obtain ⟨L, hL⟩ := hd x hx
    have hcg := hg.contDiffAt (hU.mem_nhds hx)
    let e0 := hcg.toOpenPartialHomeomorph g hL (by norm_num)
    let e := e0.restrOpen U hU
    have hxe : x ∈ e.source := ⟨hcg.mem_toOpenPartialHomeomorph_source hL (by norm_num), hx⟩
    have he (z : E) : e z = g z := rfl
    have hye : y ∈ e.target := by
      have h := e.map_source hxe
      rw [he, hxy] at h
      exact h
    have hinv : ContDiffAt ℝ 2 e.symm y := by
      have hxinv : e.symm y = x := by rw [← hxy, ← he x]; exact e.left_inv hxe
      apply e.contDiffAt_symm hye
      · rw [hxinv]
        exact hL
      · rw [hxinv]
        exact hcg
    have heq : v =ᶠ[𝓝 y] e.symm := by
      filter_upwards [hV.mem_nhds hy, e.open_target.mem_nhds hye] with z hz hz'
      apply hi (hv z hz).1 (e.map_target hz').2
      rw [(hv z hz).2, ← he (e.symm z), e.right_inv hz']
    exact (hinv.congr_of_eventuallyEq heq).contDiffWithinAt
  let e : OpenPartialHomeomorph E F := {
    toFun := g
    invFun := v
    source := U ∩ g ⁻¹' V
    target := V
    map_source' := fun _ hx ↦ hx.2
    map_target' := fun y hy ↦ ⟨(hv y hy).1, by change g (v y) ∈ V; rw [(hv y hy).2]; exact hy⟩
    left_inv' := fun _ hx ↦ hleft _ hx.1
    right_inv' := fun y hy ↦ (hv y hy).2
    open_source := hg.continuousOn.isOpen_inter_preimage hU hV
    open_target := hV
    continuousOn_toFun := hg.continuousOn.mono inter_subset_left
    continuousOn_invFun := hcv.continuousOn }
  exact ⟨e, fun _ ↦ rfl, rfl, rfl, hg.mono inter_subset_left, hcv⟩

end SteklovLean.GlobalInverseFromLocal

/-- info: 'SteklovLean.GlobalInverseFromLocal.exists_global_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalInverseFromLocal.exists_global_inverse
