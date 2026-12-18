module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

/-!
# Graph closures and cores under bounded perturbations

The continuous linear shear `(x,y) ↦ (x,Bx+y)` carries the original graph
to the perturbed graph and commutes with taking its closure. Consequently
every core of a closed operator is a core of its bounded perturbation.
No self-adjointness or compactness assumption is needed for this fact.
-/

noncomputable section

set_option autoImplicit false

open scoped LinearPMap

namespace SteklovLean.BoundedPerturbationCore

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- A bounded perturbation acts on graphs by a homeomorphism. -/
def graphShift (B : H →L[𝕜] H) : (H × H) ≃L[𝕜] (H × H) where
  toFun p := (p.1, B p.1 + p.2)
  invFun p := (p.1, p.2 - B p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by
    apply Prod.ext
    · rfl
    · change B (p.1 + q.1) + (p.2 + q.2) = (B p.1 + p.2) + (B q.1 + q.2)
      rw [map_add]
      abel
  map_smul' a p := by
    apply Prod.ext
    · rfl
    · change B (a • p.1) + a • p.2 = a • (B p.1 + p.2)
      rw [map_smul, smul_add]
  continuous_toFun := continuous_fst.prodMk ((B.continuous.comp continuous_fst).add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (B.continuous.comp continuous_fst))

theorem graph_vadd (S : H →ₗ.[𝕜] H) (B : H →L[𝕜] H) :
    ((B.toLinearMap +ᵥ S).graph : Set (H × H)) = graphShift B '' (S.graph : Set (H × H)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp hp
    refine ⟨((x : H), S x), (LinearPMap.mem_graph_iff _).mpr ⟨x, rfl, rfl⟩, ?_⟩
    exact Prod.ext h1 h2
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp hp
    refine (LinearPMap.mem_graph_iff _).mpr ⟨x, h1, ?_⟩
    change B (x : H) + S x = B p.1 + p.2
    rw [h1, h2]

/-- The closure of the perturbed graph is the perturbed graph of the closure. -/
theorem graph_closure_vadd (S : H →ₗ.[𝕜] H) (hS : S.IsClosable) (B : H →L[𝕜] H) :
    (B.toLinearMap +ᵥ S).graph.topologicalClosure = (B.toLinearMap +ᵥ S.closure).graph := by
  have hg : _root_.closure (S.graph : Set (H × H)) = (S.closure.graph : Set (H × H)) :=
    congrArg (fun P : Submodule 𝕜 (H × H) ↦ (P : Set (H × H)))
      hS.graph_closure_eq_closure_graph
  apply SetLike.ext'
  change _root_.closure ((B.toLinearMap +ᵥ S).graph : Set (H × H)) = _
  rw [graph_vadd]
  calc
    _ = graphShift B '' _root_.closure (S.graph : Set (H × H)) :=
      ((graphShift B).toHomeomorph.image_closure _).symm
    _ = _ := by rw [hg, ← graph_vadd]

theorem isClosable_vadd (S : H →ₗ.[𝕜] H) (hS : S.IsClosable) (B : H →L[𝕜] H) :
    (B.toLinearMap +ᵥ S).IsClosable :=
  ⟨B.toLinearMap +ᵥ S.closure, graph_closure_vadd S hS B⟩

theorem closure_vadd (S : H →ₗ.[𝕜] H) (hS : S.IsClosable) (B : H →L[𝕜] H) :
    (B.toLinearMap +ᵥ S).closure = B.toLinearMap +ᵥ S.closure :=
  LinearPMap.eq_of_eq_graph ((isClosable_vadd S hS B).graph_closure_eq_closure_graph.symm.trans
    (graph_closure_vadd S hS B))

theorem vadd_domRestrict (S : H →ₗ.[𝕜] H) (B : H →L[𝕜] H) (P : Submodule 𝕜 H) :
    (B.toLinearMap +ᵥ S).domRestrict P = B.toLinearMap +ᵥ S.domRestrict P := by
  apply LinearPMap.ext rfl
  intro x hx hy
  rfl

/-- A core of a closed operator remains a core on the unchanged domain. -/
theorem hasCore_vadd (S : H →ₗ.[𝕜] H) (hS : S.IsClosed) (B : H →L[𝕜] H)
    (P : Submodule 𝕜 H) (hP : S.HasCore P) : (B.toLinearMap +ᵥ S).HasCore P := by
  refine ⟨hP.le_domain, ?_⟩
  rw [vadd_domRestrict, closure_vadd _ (hS.isClosable.leIsClosable LinearPMap.domRestrict_le) B,
    hP.closure_eq]

end SteklovLean.BoundedPerturbationCore

/-- info: 'SteklovLean.BoundedPerturbationCore.closure_vadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundedPerturbationCore.closure_vadd

/-- info: 'SteklovLean.BoundedPerturbationCore.hasCore_vadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundedPerturbationCore.hasCore_vadd
