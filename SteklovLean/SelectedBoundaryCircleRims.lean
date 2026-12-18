module

public import SteklovLean.PhysicalBoundaryComponents
public import SteklovLean.PhysicalCapRimCircle

@[expose] public section

/-! # Assemble selected component circles without making new circle choices -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.SelectedBoundaryCircleRims
open PhysicalBoundaryComponents PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps
open PhysicalCapRimCircle
variable {B : Type*} [TopologicalSpace B]

def representative (c : ConnectedComponents B) : B :=
  (ConnectedComponents.surjective_coe c).choose

theorem representative_component (c : ConnectedComponents B) :
    ConnectedComponents.mk (representative c) = c :=
  (ConnectedComponents.surjective_coe c).choose_spec

def fiberHomeomorph (c : ConnectedComponents B) :
    componentFiber c ≃ₜ connectedComponent (representative c) :=
  Homeomorph.setCongr (by
    calc
      componentFiber c = componentFiber (ConnectedComponents.mk (representative c)) :=
        congrArg componentFiber (representative_component c).symm
      _ = connectedComponent (representative c) := connectedComponents_preimage_singleton)

variable [LocallyPathConnectedSpace B] {L : ℕ}
  (index : ConnectedComponents B ≃ Fin L) (T : ConnectedComponents B → ℝ)
  (hT : ∀ c, 0 < T c)
  (H : ∀ c, AddCircle (T c) ≃ₜ connectedComponent (representative c))
  (R : Fin L → ℝ) (hR : ∀ l, 0 < R l)

theorem componentRimHomeo_apply
    (rims : ∀ c : ConnectedComponents B, componentFiber c ≃ₜ CapRim (R (index c)))
    (c : ConnectedComponents B) (b : componentFiber c) :
    componentRimHomeo index R rims b.val = ⟨index c,rims c b⟩ := by
  obtain ⟨b,hb⟩ := b
  change ConnectedComponents.mk b = c at hb
  subst c
  rfl

/-- Assemble the supplied selected circles; no replacement circle is chosen. -/
def rimHomeomorph : B ≃ₜ RimFamily R :=
  componentRimHomeo index R (fun c =>
    (fiberHomeomorph c).trans (rimOfCircle (T c) (R (index c)) (hT c) (hR (index c)) (H c)))

/-- Exact finite seam formula, retaining both the component index and the
original arclength-to-angle normalization. -/
theorem rimHomeomorph_scaled (c : ConnectedComponents B) (θ : ℝ) :
    rimHomeomorph index T hT H R hR
      ((H c ((T c / (2 * Real.pi) * θ : ℝ) : AddCircle (T c))).val) =
      ⟨index c, ⟨RegularEndGraph.polarBase (R (index c)) θ, by
        rw [Metric.mem_sphere, dist_zero_right]
        exact RegularEndGraph.norm_polarBase _ _ (hR (index c))⟩⟩ := by
  let t : AddCircle (T c) := (T c / (2 * Real.pi) * θ : ℝ)
  let b : componentFiber c := (fiberHomeomorph c).symm (H c t)
  change rimHomeomorph index T hT H R hR b.val = _
  rw [rimHomeomorph, componentRimHomeo_apply]
  apply congrArg (Sigma.mk (index c))
  apply Subtype.ext
  change (rimOfCircle (T c) (R (index c)) (hT c) (hR (index c)) (H c) ((fiberHomeomorph c) b)).val = _
  dsimp only [b]
  rw [Homeomorph.apply_symm_apply]
  exact rimOfCircle_scaled (T c) (R (index c)) (hT c) (hR (index c)) (H c) θ
end SteklovLean.SelectedBoundaryCircleRims

/-- info: 'SteklovLean.SelectedBoundaryCircleRims.rimHomeomorph_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SelectedBoundaryCircleRims.rimHomeomorph_scaled
