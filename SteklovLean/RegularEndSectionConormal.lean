module

public import SteklovLean.RegularEndTangentFrame
public import SteklovLean.RegularEndRadialAreaGreen

@[expose] public section

/-! # The actual outward conormal of the original radius levels
The original end radius is a submersion. Its normalized metric dual is a
unit tangent vector orthogonal to its level directions and pointing toward
increasing radius. Its pairing reads every original weak covector literally.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.RegularEndSectionConormal
open ImmersionCoordinates ImmersionPullbackMetric RegularEndCompactCore RegularEndClosedTail
open RegularEndSmoothParametrization RegularEndTangentFrame WeakCovectorPairing
open RegularEndFramedConstruction RegularEndPhysicalArea RegularEndCoordinateGrowth
open RegularEndRadialAreaGreen CutoffInfinity.Witness

private theorem unit_dual_spec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (α : V →L[ℝ] ℝ) (hα : α ≠ 0) :
    let n := ‖α‖⁻¹ • (InnerProductSpace.toDual ℝ V).symm α
    ‖n‖ = 1 ∧ 0 < α n ∧ α n = ‖α‖ ∧
      (∀ w : V, α w = 0 → inner ℝ n w = 0) ∧
      ∀ β : V →L[ℝ] ℝ, β ((InnerProductSpace.toDual ℝ V).symm α) = ‖α‖ * β n := by
  let n := ‖α‖⁻¹ • (InnerProductSpace.toDual ℝ V).symm α
  have hn : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα
  have hnorm := (InnerProductSpace.toDual ℝ V).symm.norm_map α
  have hi : α ((InnerProductSpace.toDual ℝ V).symm α) = ‖α‖ ^ 2 := by
    calc
      _ = inner ℝ ((InnerProductSpace.toDual ℝ V).symm α)
          ((InnerProductSpace.toDual ℝ V).symm α) := InnerProductSpace.toDual_symm_apply.symm
      _ = _ := by rw [real_inner_self_eq_norm_sq, hnorm]
  have ha : α n = ‖α‖ := by
    change α (‖α‖⁻¹ • (InnerProductSpace.toDual ℝ V).symm α) = _
    rw [map_smul, smul_eq_mul, hi]
    field_simp
  refine ⟨?_, ?_, ha, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      hnorm, inv_mul_cancel₀ hn]
  · rw [ha]
    exact norm_pos_iff.mpr hα
  · intro w hw
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, hw, mul_zero]
  · intro β
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- The angular coordinate direction at a Cartesian point is its quarter turn. -/
def quarterTurn (x : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (-(WithLp.ofLp x).2, (WithLp.ofLp x).1)

theorem inner_quarterTurn (x : WithLp 2 (ℝ × ℝ)) : inner ℝ x (quarterTurn x) = 0 := by
  simp only [quarterTurn, WithLp.prod_inner_apply, Real.inner_apply]
  ring

theorem norm_quarterTurn (x : WithLp 2 (ℝ × ℝ)) : ‖quarterTurn x‖ = ‖x‖ := by
  simp [quarterTurn, WithLp.prod_norm_eq_of_L2, add_comm]

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The original chart sends the angular coordinate direction into the actual tangent plane. -/
def angularTangent (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) :
    TangentSpace I (D.chart x : M) := tangentFrame D x (quarterTurn x.1)

/-- This nonzero original tangent direction is tangent to the actual radius level. -/
theorem angularTangent_ne_zero (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) :
    angularTangent D x ≠ 0 := by
  intro hz
  have hq : quarterTurn (x : WithLp 2 (ℝ × ℝ)) = 0 :=
    (tangentFrame D x).injective (by simpa [angularTangent] using hz)
  have hn := norm_quarterTurn (x : WithLp 2 (ℝ × ℝ))
  rw [hq, norm_zero] at hn
  exact (ne_of_gt (zero_lt_one.trans x.2.2)) hn.symm

theorem radius_angularTangent (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) :
    mvfderiv I (frameRadius D) (D.chart x : M) (angularTangent D x) = 0 := by
  rw [angularTangent, mvfderiv_frameRadius_tangentFrame, inner_quarterTurn, mul_zero]

variable [IsManifold I 2 M]

/-- The normalized dual of the actual radius differential in the original F-induced metric. -/
def outwardConormal (D : ExteriorRegularGraphEnd F) (p : M) : TangentSpace I p :=
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  ‖mvfderiv I (frameRadius D) p‖⁻¹ • dual I p (mvfderiv I (frameRadius D) p)

/-- The actual radius-level conormal is unit, outward, orthogonal to every level direction,
and converts the original covector pairing to literal directional evaluation. -/
theorem outwardConormal_spec (D : ExteriorRegularGraphEnd F) {p : M} (hp : p ∈ D.endSet) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let dr := mvfderiv I (frameRadius D) p
    ‖outwardConormal D p‖ = 1 ∧ 0 < dr (outwardConormal D p) ∧
      dr (outwardConormal D p) = ‖dr‖ ∧
      (∀ w : TangentSpace I p, dr w = 0 → inner ℝ (outwardConormal D p) w = 0) ∧
      ∀ β : TangentSpace I p →L[ℝ] ℝ,
        pair I p β dr = ‖dr‖ * β (outwardConormal D p) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I p) :=
    inferInstanceAs (FiniteDimensional ℝ (WithLp 2 (ℝ × ℝ)))
  have : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ (TangentSpace I p)
  exact unit_dual_spec (mvfderiv I (frameRadius D) p) (radius_covector_ne_zero D hp)

/-- Orthogonality holds for the actual nonzero angular tangent of the original chart. -/
theorem outwardConormal_angularTangent (D : ExteriorRegularGraphEnd F)
    (x : positiveExteriorBase D.R) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    inner ℝ (outwardConormal D (D.chart x : M)) (angularTangent D x) = 0 := by
  exact (outwardConormal_spec D (D.chart x).2).2.2.2.1 _ (radius_angularTangent D x)

/-- The actual cylinder area density reads the genuine outward conormal, with its
required radius-gradient factor. No cut-length or coarea identity is assumed. -/
theorem cylinderDensity_eq_conormal (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (n : ℕ) (fu fv : M → ℝ)
    (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (p : positiveExteriorCylinderDomain (framedDatum D hRS).R) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let z := cylinderPoint D hRS p
    cylinderDensity D hRS n fu fv du dv p =
      (deriv (psiB : ℝ → ℝ) ((p.1.1 : ℝ) / ((n : ℝ) + 1)) /
        (((n : ℝ) + 1) * Real.exp (p.1.1 : ℝ))) * ‖mvfderiv I (frameRadius D) z‖ *
          (fu z * dv z (outwardConormal D z) - fv z * du z (outwardConormal D z)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  dsimp only
  have h := (outwardConormal_spec D (cylinderPoint_mem_radiusTail D hRS p).1).2.2.2.2
  unfold cylinderDensity
  dsimp only
  rw [h (dv _), h (du _)]
  ring

end SteklovLean.RegularEndSectionConormal

/-- info: 'SteklovLean.RegularEndSectionConormal.quarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionConormal.quarterTurn

/-- info: 'SteklovLean.RegularEndSectionConormal.inner_quarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionConormal.inner_quarterTurn

/-- info: 'SteklovLean.RegularEndSectionConormal.norm_quarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionConormal.norm_quarterTurn

/-- info: 'SteklovLean.RegularEndSectionConormal.angularTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionConormal.angularTangent

/-- info: 'SteklovLean.RegularEndSectionConormal.angularTangent_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionConormal.angularTangent_ne_zero

/-- info: 'SteklovLean.RegularEndSectionConormal.radius_angularTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionConormal.radius_angularTangent

/-- info: 'SteklovLean.RegularEndSectionConormal.outwardConormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionConormal.outwardConormal

/-- info: 'SteklovLean.RegularEndSectionConormal.outwardConormal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionConormal.outwardConormal_spec

/-- info: 'SteklovLean.RegularEndSectionConormal.outwardConormal_angularTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionConormal.outwardConormal_angularTangent

/-- info: 'SteklovLean.RegularEndSectionConormal.cylinderDensity_eq_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionConormal.cylinderDensity_eq_conormal
