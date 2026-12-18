module

public import SteklovLean.RegularEndSectionCylinder

@[expose] public section

/-! # Actual polar Gram determinant and the radius-gradient factor
The radial and angular tangents span the original tangent plane. The Riesz
identity for the true radius covector then gives the area-to-length Gram
factor without assuming that the polar tangents are orthogonal.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.RegularEndSectionGram
open ImmersionCoordinates ImmersionPullbackMetric RegularEndCompactCore RegularEndClosedTail
open RegularEndSmoothParametrization RegularEndTangentFrame RegularEndSectionConormal
open RegularEndSectionCurve

private theorem planar_span (x v : WithLp 2 (ℝ × ℝ)) (hx : x ≠ 0) :
    ∃ a b : ℝ, v = a • (‖x‖⁻¹ • x) + b • quarterTurn x := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hs : ‖x‖ ^ 2 = (WithLp.ofLp x).1 ^ 2 + (WithLp.ofLp x).2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [WithLp.prod_inner_apply, Real.inner_apply]
    ring
  have h : ‖x‖ ^ 2 • v = inner ℝ x v • x + inner ℝ (quarterTurn x) v • quarterTurn x := by
    apply e.injective
    ext <;> simp [e, quarterTurn, WithLp.prod_inner_apply, hs] <;> ring
  have h' := congrArg (fun w : WithLp 2 (ℝ × ℝ) ↦ (‖x‖ ^ 2)⁻¹ • w) h
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hn), one_smul] at h'
  refine ⟨‖x‖⁻¹ * inner ℝ x v, (‖x‖ ^ 2)⁻¹ * inner ℝ (quarterTurn x) v, ?_⟩
  apply h'.trans
  rw [smul_add, smul_smul, smul_smul, smul_smul]
  congr 2
  rw [← inv_pow]
  ring

private theorem gram_covector_factor {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (R A : V) (α : V →L[ℝ] ℝ) (hR : α R = 1) (hA : α A = 0)
    (hA0 : A ≠ 0) (hspan : ∀ w : V, ∃ a b : ℝ, w = a • R + b • A) :
    let G := inner ℝ R R * inner ℝ A A - inner ℝ R A ^ 2
    0 < G ∧ Real.sqrt G * ‖α‖ = ‖A‖ := by
  let z := (InnerProductSpace.toDual ℝ V).symm α
  obtain ⟨a, b, hz⟩ := hspan z
  have hi (w : V) : inner ℝ z w = α w := InnerProductSpace.toDual_symm_apply
  have hnorm : ‖z‖ = ‖α‖ := (InnerProductSpace.toDual ℝ V).symm.norm_map α
  have ha : a = ‖α‖ ^ 2 := by
    have h := hi z
    rw [real_inner_self_eq_norm_sq, hnorm, hz, map_add, map_smul, map_smul,
      hR, hA, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at h
    exact h.symm
  have h₀ : a * inner ℝ R R + b * inner ℝ R A = 1 := by
    have h := hi R
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← real_inner_comm A R, hR] at h
    exact h
  have h₁ : a * inner ℝ R A + b * inner ℝ A A = 0 := by
    have h := hi A
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left, hA] at h
    exact h
  let G := inner ℝ R R * inner ℝ A A - inner ℝ R A ^ 2
  have hsq : G * ‖α‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← ha, ← real_inner_self_eq_norm_sq]
    calc
      G * a = (a * inner ℝ R R + b * inner ℝ R A) * inner ℝ A A -
          (a * inner ℝ R A + b * inner ℝ A A) * inner ℝ R A := by dsimp [G]; ring
      _ = inner ℝ A A := by rw [h₀, h₁]; ring
  have hα : α ≠ 0 := by
    intro h
    rw [h, zero_apply] at hR
    exact zero_ne_one hR
  have hαp : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  have hGp : 0 < G := (mul_pos_iff_of_pos_right hαp).mp
    (hsq.symm ▸ sq_pos_of_pos (norm_pos_iff.mpr hA0))
  refine ⟨hGp, ?_⟩
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hGp.le]
  exact hsq

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The actual radial and angular tangents span the whole original tangent plane. -/
theorem tangent_spanning (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R)
    (w : TangentSpace I (D.chart x : M)) :
    ∃ a b : ℝ, w = a • radialTangent D x + b • angularTangent D x := by
  obtain ⟨a, b, h⟩ := planar_span x.1 ((tangentFrame D x).symm w)
    (norm_pos_iff.mp (zero_lt_one.trans x.2.2))
  refine ⟨a, b, ?_⟩
  have h' := congrArg (tangentFrame D x) h
  simpa only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    radialTangent, angularTangent] using h'

variable [IsManifold I 2 M]

/-- The Gram determinant of the actual original radial/angular tangent frame. -/
def sectionGramDet (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) : ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  inner ℝ (radialTangent D x) (radialTangent D x) *
    inner ℝ (angularTangent D x) (angularTangent D x) -
      inner ℝ (radialTangent D x) (angularTangent D x) ^ 2

/-- The original polar Gram factor converts the true radius gradient norm to angular speed. -/
theorem sectionGramDet_spec (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    0 < sectionGramDet D x ∧
      Real.sqrt (sectionGramDet D x) * ‖mvfderiv I (frameRadius D) (D.chart x : M)‖ =
        ‖angularTangent D x‖ := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I (D.chart x : M)) :=
    inferInstanceAs (FiniteDimensional ℝ (WithLp 2 (ℝ × ℝ)))
  have : CompleteSpace (TangentSpace I (D.chart x : M)) := FiniteDimensional.complete ℝ _
  exact gram_covector_factor (radialTangent D x) (angularTangent D x)
    (mvfderiv I (frameRadius D) (D.chart x : M)) (radius_radialTangent D x)
      (radius_angularTangent D x) (angularTangent_ne_zero D x) (tangent_spanning D x)

/-- In the true section curve the Gram factor gives the already constructed physical speed. -/
theorem sqrt_sectionGramDet_mul_radiusNorm (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    Real.sqrt (sectionGramDet D (circleBase hRr hr θ)) *
      ‖mvfderiv I (frameRadius D) (circlePoint D hRr hr θ)‖ = sectionSpeed D hRr hr θ :=
  (sectionGramDet_spec D (circleBase hRr hr θ)).2

end SteklovLean.RegularEndSectionGram

/-- info: 'SteklovLean.RegularEndSectionGram.tangent_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionGram.tangent_spanning

/-- info: 'SteklovLean.RegularEndSectionGram.sectionGramDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionGram.sectionGramDet

/-- info: 'SteklovLean.RegularEndSectionGram.sectionGramDet_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionGram.sectionGramDet_spec

/-- info: 'SteklovLean.RegularEndSectionGram.sqrt_sectionGramDet_mul_radiusNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionGram.sqrt_sectionGramDet_mul_radiusNorm
