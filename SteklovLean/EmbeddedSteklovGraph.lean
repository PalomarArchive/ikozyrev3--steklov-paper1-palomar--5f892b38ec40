module

public import SteklovLean.Peetre
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

/-! # Closing an embedded operator from its elliptic estimate

The partial operator uses the range of the given faithful embedding as its
actual domain. A shifted graph estimate proves closedness before any
resolvent or dense-range theorem. A compatible dense core has this exact
operator as its closure.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function Set
open scoped LinearPMap

namespace SteklovLean.EmbeddedSteklovGraph

variable {V H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (emb S : V →L[ℝ] H) (hinj : Injective emb)

/-- The unbounded realization on the exact range of the given embedding. -/
def operator : H →ₗ.[ℝ] H where
  domain := LinearMap.range emb.toLinearMap
  toFun := S.toLinearMap.comp
    (LinearEquiv.ofInjective emb.toLinearMap hinj).symm.toLinearMap

/-- The domain consists exactly of the embedded original domain vectors. -/
theorem mem_domain (x : H) :
    x ∈ (operator emb S hinj).domain ↔ ∃ v : V, emb v = x := Iff.rfl

/-- The realization evaluates to the same operator on every embedded input. -/
theorem apply_emb (v : V) (hv : emb v ∈ (operator emb S hinj).domain) :
    operator emb S hinj ⟨emb v, hv⟩ = S v := by
  have hpre : (LinearEquiv.ofInjective emb.toLinearMap hinj).symm ⟨emb v, hv⟩ = v :=
    hinj (LinearEquiv.ofInjective_symm_apply emb.toLinearMap ⟨emb v, hv⟩)
  exact congrArg S hpre

/-- The graph is the range of the original joint value/operator map. -/
theorem graph_eq_range :
    ((operator emb S hinj).graph : Set (H × H)) = range (emb.prod S) := by
  ext p
  change p ∈ (operator emb S hinj).graph ↔ p ∈ range (emb.prod S)
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x, hx, hS⟩
    refine ⟨(LinearEquiv.ofInjective emb.toLinearMap hinj).symm x, ?_⟩
    exact Prod.ext ((LinearEquiv.ofInjective_symm_apply emb.toLinearMap x).trans hx) hS
  · rintro ⟨v, rfl⟩
    exact ⟨⟨emb v, ⟨v, rfl⟩⟩, rfl, apply_emb emb S hinj v _⟩

variable [CompleteSpace V]

/-- A shifted elliptic estimate makes the actual unbounded graph closed. -/
theorem isClosed_of_shifted_estimate {c s : ℝ} (hc : 0 ≤ c)
    (hest : Peetre.APriori (S + s • emb) emb c) :
    (operator emb S hinj).IsClosed := by
  let G := emb.prod S
  have hbound (v : V) : ‖v‖ ≤ (c * (2 + |s|)) * ‖G v‖ := by
    have hv : ‖emb v‖ ≤ ‖G v‖ := norm_fst_le (G v)
    have hs : ‖S v‖ ≤ ‖G v‖ := norm_snd_le (G v)
    have hshift : ‖(S + s • emb) v‖ ≤ ‖S v‖ + |s| * ‖emb v‖ := by
      simpa only [add_apply, smul_apply,
        norm_smul, Real.norm_eq_abs] using norm_add_le (S v) (s • emb v)
    have hsmul := mul_le_mul_of_nonneg_left hv (abs_nonneg s)
    have ht : ‖(S + s • emb) v‖ + ‖emb v‖ ≤ (2 + |s|) * ‖G v‖ := by
      nlinarith only [hv, hs, hshift, hsmul]
    exact (hest v).trans ((mul_le_mul_of_nonneg_left ht hc).trans_eq (by ring))
  have hD : 0 ≤ c * (2 + |s|) := by positivity
  have hanti : AntilipschitzWith (Real.toNNReal (c * (2 + |s|))) G := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro v
    simpa only [Real.coe_toNNReal _ hD] using hbound v
  change IsClosed ((operator emb S hinj).graph : Set (H × H))
  rw [graph_eq_range]
  exact hanti.isClosed_range G.uniformContinuous

omit [CompleteSpace V] in
/-- A compatible core dense in the original domain closes to this exact
operator and is a core in Mathlib's unbounded-operator sense. -/
theorem closure_eq_of_dense
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (embB SB : B →L[ℝ] H) (hinjB : Injective embB) (i : B →L[ℝ] V)
    (hdense : DenseRange i)
    (hvalue : ∀ f, embB f = emb (i f)) (hoperator : ∀ f, SB f = S (i f))
    (hclosed : (operator emb S hinj).IsClosed) :
    (operator embB SB hinjB).IsClosable ∧
      (operator embB SB hinjB).closure = operator emb S hinj ∧
      (operator emb S hinj).HasCore (LinearMap.range embB.toLinearMap) := by
  let G := emb.prod S
  have hcore : ((operator embB SB hinjB).graph : Set (H × H)) = G '' range i := by
    rw [graph_eq_range, ← range_comp]
    congr 1
    funext f
    exact Prod.ext (hvalue f) (hoperator f)
  have hsub : ((operator embB SB hinjB).graph : Set (H × H)) ⊆
      ((operator emb S hinj).graph : Set (H × H)) := by
    rw [hcore, graph_eq_range]
    exact image_subset_range _ _
  have heq : closure ((operator embB SB hinjB).graph : Set (H × H)) =
      ((operator emb S hinj).graph : Set (H × H)) := by
    apply Subset.antisymm (closure_minimal hsub hclosed)
    rw [graph_eq_range, hcore]
    exact G.continuous.range_subset_closure_image_dense hdense
  have hgraphs : (operator embB SB hinjB).graph.topologicalClosure =
      (operator emb S hinj).graph := SetLike.ext' heq
  have hclosable : (operator embB SB hinjB).IsClosable := ⟨operator emb S hinj, hgraphs⟩
  have hclosure : (operator embB SB hinjB).closure = operator emb S hinj :=
    LinearPMap.eq_of_eq_graph (hclosable.graph_closure_eq_closure_graph.symm.trans hgraphs)
  refine ⟨hclosable, hclosure, ?_⟩
  have h := LinearPMap.closureHasCore (operator embB SB hinjB)
  rw [hclosure] at h
  exact h

omit [CompleteSpace V] in
/-- Symmetry of the original bounded realization is symmetry on the actual
unbounded domain, without a resolvent or a self-adjointness assumption. -/
theorem formalAdjoint
    (hsym : ∀ u v, inner ℝ (emb u) (S v) = inner ℝ (S u) (emb v)) :
    (operator emb S hinj).IsFormalAdjoint (operator emb S hinj) := by
  intro x y
  let u := (LinearEquiv.ofInjective emb.toLinearMap hinj).symm x
  let v := (LinearEquiv.ofInjective emb.toLinearMap hinj).symm y
  have hu : emb u = (x : H) := LinearEquiv.ofInjective_symm_apply emb.toLinearMap x
  have hv : emb v = (y : H) := LinearEquiv.ofInjective_symm_apply emb.toLinearMap y
  change inner ℝ (S u) (y : H) = inner ℝ (x : H) (S v)
  rw [← hu, ← hv]
  exact (hsym u v).symm

omit [CompleteSpace V] in
/-- The original lower bound holds on the exact unbounded domain. -/
theorem lower_bound {b : ℝ}
    (hbound : ∀ v, -b * ‖emb v‖ ^ 2 ≤ inner ℝ (S v) (emb v)) :
    ∀ x : (operator emb S hinj).domain,
      -b * ‖(x : H)‖ ^ 2 ≤ inner ℝ (operator emb S hinj x) (x : H) := by
  intro x
  let v := (LinearEquiv.ofInjective emb.toLinearMap hinj).symm x
  have hv : emb v = (x : H) := LinearEquiv.ofInjective_symm_apply emb.toLinearMap x
  change -b * ‖(x : H)‖ ^ 2 ≤ inner ℝ (S v) (x : H)
  rw [← hv]
  exact hbound v

end SteklovLean.EmbeddedSteklovGraph

/-- info: 'SteklovLean.EmbeddedSteklovGraph.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EmbeddedSteklovGraph.operator

/-- info: 'SteklovLean.EmbeddedSteklovGraph.mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EmbeddedSteklovGraph.mem_domain

/-- info: 'SteklovLean.EmbeddedSteklovGraph.apply_emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EmbeddedSteklovGraph.apply_emb

/-- info: 'SteklovLean.EmbeddedSteklovGraph.graph_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EmbeddedSteklovGraph.graph_eq_range

/-- info: 'SteklovLean.EmbeddedSteklovGraph.isClosed_of_shifted_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EmbeddedSteklovGraph.isClosed_of_shifted_estimate

/-- info: 'SteklovLean.EmbeddedSteklovGraph.closure_eq_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EmbeddedSteklovGraph.closure_eq_of_dense

/-- info: 'SteklovLean.EmbeddedSteklovGraph.formalAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EmbeddedSteklovGraph.formalAdjoint

/-- info: 'SteklovLean.EmbeddedSteklovGraph.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EmbeddedSteklovGraph.lower_bound
