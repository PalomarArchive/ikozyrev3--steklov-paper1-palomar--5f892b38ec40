module

public import SteklovLean.PMapSpectral
public import SteklovLean.IsometricOperatorGraphTransport

@[expose] public section

/-! Genuine conjugation of a partially defined operator, including its domain and resolvent. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped LinearPMap
namespace Palomar.Paper1.Bridge
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

def conjugatePartial (U : H ≃ₗᵢ[ℝ] G) (A : H →ₗ.[ℝ] H) : G →ₗ.[ℝ] G where
  domain := A.domain.comap U.symm.toLinearEquiv.toLinearMap
  toFun := {
    toFun := fun x ↦ U (A ⟨U.symm x, x.property⟩)
    map_add' := by
      intro x y
      have he : (⟨U.symm (x + y), (x + y).property⟩ : A.domain) =
          ⟨U.symm x, x.property⟩ + ⟨U.symm y, y.property⟩ := Subtype.ext (U.symm.map_add _ _)
      exact (congrArg U ((congrArg A.toFun he).trans (A.toFun.map_add _ _))).trans (U.map_add _ _)
    map_smul' := by
      intro c x
      have he : (⟨U.symm (c • x), (c • x).property⟩ : A.domain) =
          c • ⟨U.symm x, x.property⟩ := Subtype.ext (U.symm.map_smul _ _)
      exact (congrArg U ((congrArg A.toFun he).trans (A.toFun.map_smul c _))).trans (U.map_smul c _) }

theorem conjugatePartial_apply (U : H ≃ₗᵢ[ℝ] G) (A : H →ₗ.[ℝ] H)
    (x : (conjugatePartial U A).domain) :
    conjugatePartial U A x = U (A ⟨U.symm x, x.property⟩) := rfl

theorem conjugatePartial_graph (U : H ≃ₗᵢ[ℝ] G) (A : H →ₗ.[ℝ] H) :
    ((conjugatePartial U A).graph : Set (G × G)) =
      (U.toContinuousLinearEquiv.prodCongr U.toContinuousLinearEquiv) '' (A.graph : Set (H × H)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, hy⟩ := (LinearPMap.mem_graph_iff _).mp hz
    refine ⟨(U.symm x, A ⟨U.symm x, x.property⟩), ?_, ?_⟩
    · exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨U.symm x, x.property⟩, rfl, rfl⟩
    · exact Prod.ext ((U.apply_symm_apply _).trans hx) hy
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hy⟩ := (LinearPMap.mem_graph_iff _).mp hz
    have hz : z = ((x : H), A x) := Prod.ext hx.symm hy.symm
    rw [hz]
    exact (LinearPMap.mem_graph_iff _).mpr
      ⟨⟨U x, by change U.symm (U x) ∈ A.domain; simpa using x.property⟩, rfl, by
        simp [conjugatePartial_apply]⟩

def conjugateSteklov (U : H ≃ₗᵢ[ℝ] G) (D : SteklovLean.PMapSpectral.SteklovOperator H) :
    SteklovLean.PMapSpectral.SteklovOperator G where
  S := conjugatePartial U D.S
  dense_domain := by
    have he : ((conjugatePartial U D.S).domain : Set G) = U '' (D.S.domain : Set H) := by
      ext x
      constructor
      · intro hx; exact ⟨U.symm x, hx, U.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩; change U.symm (U y) ∈ D.S.domain; simpa using hy
    rw [he]
    exact U.surjective.denseRange.dense_image U.continuous D.dense_domain
  symm := by
    intro x y
    change inner ℝ (U (D.S ⟨U.symm x, x.property⟩)) (y : G) =
      inner ℝ (x : G) (U (D.S ⟨U.symm y, y.property⟩))
    calc
      _ = inner ℝ (D.S ⟨U.symm x, x.property⟩) (U.symm y) := by
        simpa only [U.apply_symm_apply] using
          (U.inner_map_map (D.S ⟨U.symm x, x.property⟩) (U.symm y))
      _ = inner ℝ (U.symm x) (D.S ⟨U.symm y, y.property⟩) := D.symm ⟨U.symm x, x.property⟩ ⟨U.symm y, y.property⟩
      _ = _ := by
        simpa only [U.apply_symm_apply] using
          (U.inner_map_map (U.symm x) (D.S ⟨U.symm y, y.property⟩)).symm
  lam := D.lam
  R := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.R.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  R_compact := (D.R_compact.comp_clm U.symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    U.toContinuousLinearEquiv.toContinuousLinearMap
  R_mem := by
    intro x
    change U.symm (U (D.R (U.symm x))) ∈ D.S.domain
    simpa using D.R_mem (U.symm x)
  R_right := by
    intro x
    change U (D.S ⟨U.symm (U (D.R (U.symm x))), _⟩) + D.lam • U (D.R (U.symm x)) = x
    simpa [LinearMap.comp_apply, LinearMap.codRestrict_apply] using congrArg U (D.R_right (U.symm x))
  R_left := by
    intro x
    change U (D.R (U.symm (U (D.S ⟨U.symm x, x.property⟩) + D.lam • (x : G)))) = (x : G)
    have h := D.R_left ⟨U.symm x, x.property⟩
    simpa [LinearMap.comp_apply, LinearMap.codRestrict_apply] using congrArg U h

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.conjugateSteklov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.conjugateSteklov
