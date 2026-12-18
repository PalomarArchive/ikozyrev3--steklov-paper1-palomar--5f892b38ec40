module

public import SteklovLean.RegularEndOrdinaryFluxIdentification

@[expose] public section

/-! # The true conormal times the true angular length density
The adjugate of the original polar Gram matrix gives the exact density for
every covector, with the mixed radial/angular term retained. The original
F-induced metric, end chart and section speed are used throughout.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.RegularEndConormalDensity
open ImmersionCoordinates ImmersionPullbackMetric RegularEndCompactCore RegularEndClosedTail
open RegularEndSmoothParametrization RegularEndTangentFrame RegularEndSectionConormal
open RegularEndSectionCurve RegularEndSectionGram RegularEndSectionMetric RegularEndGraph

private theorem gram_dual_eval {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (R A : V) (α β : V →L[ℝ] ℝ) (hR : α R = 1) (hA : α A = 0)
    (hspan : ∀ w : V, ∃ a b : ℝ, w = a • R + b • A)
    (hG : 0 < inner ℝ R R * inner ℝ A A - inner ℝ R A ^ 2) :
    Real.sqrt (inner ℝ R R * inner ℝ A A - inner ℝ R A ^ 2) *
        β ((InnerProductSpace.toDual ℝ V).symm α) =
      (inner ℝ A A * β R - inner ℝ R A * β A) /
        Real.sqrt (inner ℝ R R * inner ℝ A A - inner ℝ R A ^ 2) := by
  let z := (InnerProductSpace.toDual ℝ V).symm α
  let G := inner ℝ R R * inner ℝ A A - inner ℝ R A ^ 2
  obtain ⟨a, b, hz⟩ := hspan z
  have hi (w : V) : inner ℝ z w = α w := InnerProductSpace.toDual_symm_apply
  have h₀ : a * inner ℝ R R + b * inner ℝ R A = 1 := by
    have h := hi R
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← real_inner_comm A R, hR] at h
    exact h
  have h₁ : a * inner ℝ R A + b * inner ℝ A A = 0 := by
    have h := hi A
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left, hA] at h
    exact h
  have he : G * β z = inner ℝ A A * β R - inner ℝ R A * β A := by
    rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      _ = ((a * inner ℝ R R + b * inner ℝ R A) * inner ℝ A A -
            (a * inner ℝ R A + b * inner ℝ A A) * inner ℝ R A) * β R +
          ((a * inner ℝ R A + b * inner ℝ A A) * inner ℝ R R -
            (a * inner ℝ R R + b * inner ℝ R A) * inner ℝ R A) * β A := by dsimp [G]; ring
      _ = _ := by rw [h₀, h₁]; ring
  change Real.sqrt G * β z = _ / Real.sqrt G
  apply (eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr hG))).mpr
  calc
    _ = (Real.sqrt G) ^ 2 * β z := by ring
    _ = _ := by rw [Real.sq_sqrt hG.le]; exact he

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I} [IsManifold I 2 M]

/-- The actual conormal evaluated by any covector, multiplied by actual angular speed. -/
theorem angularNorm_mul_conormal (D : ExteriorRegularGraphEnd F)
    (x : positiveExteriorBase D.R) (β : TangentSpace I (D.chart x : M) →L[ℝ] ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ‖angularTangent D x‖ * β (outwardConormal D (D.chart x : M)) =
      (inner ℝ (angularTangent D x) (angularTangent D x) * β (radialTangent D x) -
        inner ℝ (radialTangent D x) (angularTangent D x) * β (angularTangent D x)) /
          Real.sqrt (sectionGramDet D x) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I (D.chart x : M)) :=
    inferInstanceAs (FiniteDimensional ℝ (WithLp 2 (ℝ × ℝ)))
  have : CompleteSpace (TangentSpace I (D.chart x : M)) := FiniteDimensional.complete ℝ _
  dsimp only
  have hg := sectionGramDet_spec D x
  have hn := (outwardConormal_spec D (D.chart x).2).2.2.2.2 β
  calc
    _ = Real.sqrt (sectionGramDet D x) *
        WeakCovectorPairing.pair I (D.chart x : M) β
          (mvfderiv I (frameRadius D) (D.chart x : M)) := by
      rw [hn, ← mul_assoc, hg.2]
    _ = _ := gram_dual_eval (radialTangent D x) (angularTangent D x)
      (mvfderiv I (frameRadius D) (D.chart x : M)) β
      (radius_radialTangent D x) (radius_angularTangent D x) (tangent_spanning D x) hg.1

private theorem normalized_polarBase {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖polarBase r θ‖⁻¹ • polarBase r θ = polarRadial θ := by
  rw [norm_polarBase r θ hr]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
  ext <;> simp [polarBase, polarRadial, polarCoord_symm_apply, ne_of_gt hr]

/-- The physical conormal-length density in the original polar directions, with exact graph coefficients. -/
theorem sectionSpeed_mul_conormal (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ)
    (β : TangentSpace I (circlePoint D hRr hr θ) →L[ℝ] ℝ) :
    sectionSpeed D hRr hr θ * β (outwardConormal D (circlePoint D hRr hr θ)) =
      ((r ^ 2 + (fderiv ℝ D.f (polarBase r θ) (polarAngular r θ)) ^ 2) *
          β (radialTangent D (circleBase hRr hr θ)) -
        (fderiv ℝ D.f (polarBase r θ) (polarRadial θ) *
          fderiv ℝ D.f (polarBase r θ) (polarAngular r θ)) *
            β (angularTangent D (circleBase hRr hr θ))) /
        Real.sqrt (polarGraphMetricDet (fderiv ℝ D.f (polarBase r θ)) r θ) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  change TangentSpace I (D.chart (circleBase hRr hr θ) : M) →L[ℝ] ℝ at β
  have h := angularNorm_mul_conormal D (circleBase hRr hr θ) β
  dsimp only at h
  rw [sectionGramDet_eq_polarGraphMetricDet] at h
  have hAA :
      inner ℝ (angularTangent D (circleBase hRr hr θ)) (angularTangent D (circleBase hRr hr θ)) =
        r ^ 2 + (fderiv ℝ D.f (polarBase r θ) (polarAngular r θ)) ^ 2 := by
    rw [angularTangent, inner_tangentFrame]
    change graphPullbackMetric _ (quarterTurn (polarBase r θ)) (quarterTurn (polarBase r θ)) = _
    rw [quarterTurn_polarBase, graphPullbackMetric_polar_θθ]
    rfl
  have hRA :
      inner ℝ (radialTangent D (circleBase hRr hr θ)) (angularTangent D (circleBase hRr hr θ)) =
        fderiv ℝ D.f (polarBase r θ) (polarRadial θ) *
          fderiv ℝ D.f (polarBase r θ) (polarAngular r θ) := by
    rw [radialTangent, angularTangent, inner_tangentFrame]
    change graphPullbackMetric _ (‖polarBase r θ‖⁻¹ • polarBase r θ)
      (quarterTurn (polarBase r θ)) = _
    rw [normalized_polarBase (zero_lt_one.trans hr), quarterTurn_polarBase,
      graphPullbackMetric_polar_rθ]
    rfl
  rw [hAA, hRA] at h
  exact h

end SteklovLean.RegularEndConormalDensity

/-- info: 'SteklovLean.RegularEndConormalDensity.angularNorm_mul_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConormalDensity.angularNorm_mul_conormal

/-- info: 'SteklovLean.RegularEndConormalDensity.sectionSpeed_mul_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConormalDensity.sectionSpeed_mul_conormal
