module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

/-! # Actual coordinate vector fields of a C² open partial homeomorphism

The fields are genuine pullbacks of constant vectors through the actual chart differential.
Their differentiability and commuting brackets are derived from the chart, not assumed.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace SteklovLean.ChartConstantFields

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

def field (e : OpenPartialHomeomorph M G) (v : G) : ∀ p : M, TangentSpace I p :=
  mpullback I 𝓘(ℝ, G) e (fun q : G ↦ (v : TangentSpace 𝓘(ℝ, G) q))

theorem field_eq_inverse (e : OpenPartialHomeomorph M G)
    (he : e.MDifferentiable I 𝓘(ℝ, G)) {p : M} (hp : p ∈ e.source) (v : G) :
    field I e v p = (he.mfderiv hp).symm v := by
  change (mfderiv I 𝓘(ℝ, G) e p).inverse v = _
  change (he.mfderiv hp).toContinuousLinearMap.inverse v = _
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

theorem derivative_field (e : OpenPartialHomeomorph M G)
    (he : e.MDifferentiable I 𝓘(ℝ, G)) {p : M} (hp : p ∈ e.source) (v : G) :
    mfderiv I 𝓘(ℝ, G) e p (field I e v p) = v := by
  rw [field_eq_inverse I e he hp]
  exact (he.mfderiv hp).apply_symm_apply v

private theorem constant_mdifferentiable (v x : G) :
    MDifferentiableAt 𝓘(ℝ, G) (𝓘(ℝ, G)).tangent (fun q : G ↦ (⟨q, v⟩ : TangentBundle 𝓘(ℝ, G) G)) x := by
  have h : ContMDiffAt 𝓘(ℝ, G) (𝓘(ℝ, G)).tangent 1
      (fun q : G ↦ (⟨q, v⟩ : TangentBundle 𝓘(ℝ, G) G)) x :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (E := G)
      (V := fun q ↦ (v : TangentSpace 𝓘(ℝ, G) q))).mpr contDiffAt_const
  exact h.mdifferentiableAt one_ne_zero

theorem field_mdifferentiable (e : OpenPartialHomeomorph M G)
    (he : ContMDiffOn I 𝓘(ℝ, G) 2 e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, G) I 2 e.symm e.target)
    {p : M} (hp : p ∈ e.source) (v : G) :
    MDifferentiableAt I I.tangent (T% (field I e v)) p := by
  have hd : e.MDifferentiable I 𝓘(ℝ, G) :=
    ⟨he.mdifferentiableOn (by norm_num), hi.mdifferentiableOn (by norm_num)⟩
  have hinv : (mfderiv I 𝓘(ℝ, G) e p).IsInvertible :=
    ⟨hd.mfderiv hp, rfl⟩
  convert! (constant_mdifferentiable v (e p)).mpullback_vectorField
    (he.contMDiffAt (e.open_source.mem_nhds hp)) hinv (by norm_num)

theorem bracket_zero (e : OpenPartialHomeomorph M G)
    (he : ContMDiffOn I 𝓘(ℝ, G) 2 e e.source)
    {p : M} (hp : p ∈ e.source) (v w : G) :
    mlieBracket I (field I e v) (field I e w) p = 0 := by
  letI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  rw [field, field, ← mpullback_mlieBracket
    (constant_mdifferentiable v (e p)) (constant_mdifferentiable w (e p))
    (he.contMDiffAt (e.open_source.mem_nhds hp)) (by norm_num)]
  have hz : mlieBracket 𝓘(ℝ, G) (fun q : G ↦ (v : TangentSpace 𝓘(ℝ, G) q)) (fun q : G ↦ (w : TangentSpace 𝓘(ℝ, G) q)) = 0 := by
    have hflat : lieBracketWithin ℝ (fun _ : G ↦ v) (fun _ : G ↦ w) Set.univ = 0 := by
      ext x
      simp [lieBracketWithin]
    simpa only [mlieBracketWithin_univ] using (mlieBracketWithin_eq_lieBracketWithin.trans hflat)
  rw [hz, mpullback_zero]
  rfl

end SteklovLean.ChartConstantFields

/-- info: 'SteklovLean.ChartConstantFields.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConstantFields.field

/-- info: 'SteklovLean.ChartConstantFields.field_eq_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConstantFields.field_eq_inverse

/-- info: 'SteklovLean.ChartConstantFields.derivative_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConstantFields.derivative_field

/-- info: 'SteklovLean.ChartConstantFields.field_mdifferentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConstantFields.field_mdifferentiable

/-- info: 'SteklovLean.ChartConstantFields.bracket_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartConstantFields.bracket_zero
