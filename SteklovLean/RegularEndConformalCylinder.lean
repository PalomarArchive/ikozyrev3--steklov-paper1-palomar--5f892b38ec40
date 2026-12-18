module

public import SteklovLean.RegularEndGlobalConformalChart
public import SteklovLean.RegularEndConformalFactor
public import SteklovLean.RegularEndCartesianParametrization
public import SteklovLean.ExteriorCylinderCover
public import SteklovLean.NearIdentityRadius

@[expose] public section

/-! # The original end's conformal cylinder and growing metric factor

Original minimal end geometry constructs a C2 covering of its whole conformal
tail. The differential of its literal parametrization into the original surface
has metric lambda times the Euclidean cylinder metric, with explicit bounds
exp(2t) <= lambda <= 2 exp(2t) and comparison with the original frame radius.
-/
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.RegularEndConformalCylinder
open ImmersionCoordinates ImmersionMinimalCoordinates ImmersionPullbackMetric
open RegularEndCompactCore RegularEndSmoothParametrization RegularEndClosedTail
open RegularEndGraph HorizontalConjugateMetric RegularEndConjugateAsymptotics
open RegularEndConformalEmbedding RegularEndGlobalConformalChart
open RegularEndConformalFactor RegularEndCartesianParametrization ExteriorCylinderCover

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The explicit factor of the original graph metric in the constructed cylinder. -/
def cylinderFactor (D : ExteriorRegularGraphEnd F)
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  Real.exp (2 * (WithLp.ofLp p).1) / metricFactor D.f (coverMap e p)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M]

/-- Construct the growing physical cylinder metric for a fixed exterior conformal chart.
The supplied data are its already proved source, differential metric and value estimates. -/
theorem cylinder_for_chart (D : ExteriorRegularGraphEnd F)
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (het : e.target = {y | targetRadius D < ‖y‖})
    (hce : ContDiffOn ℝ 2 e e.source) (hci : ContDiffOn ℝ 2 e.symm e.target)
    (hsource : e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖})
    (hsourceRadius : ∀ x ∈ e.source, sourceRadius D < ‖x‖)
    (herror : ∀ x ∈ e.source, ‖e x - x‖ ≤ valueConstant D / ‖x‖)
    (hconformal : ∀ x ∈ e.source, ∀ a b : WithLp 2 (ℝ × ℝ),
      inner ℝ (fderiv ℝ e x a) (fderiv ℝ e x b) =
        metricFactor D.f x * graphPullbackMetric (fderiv ℝ D.f x) a b) :
    0 < targetRadius D ∧
      (let U := {p : WithLp 2 (ℝ × ℝ) | Real.log (targetRadius D) < (WithLp.ofLp p).1}
       ContDiffOn ℝ 2 (coverMap e) U ∧
       ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 (cartesianParam D ∘ coverMap e) U ∧
       ContDiffOn ℝ 1 (cylinderFactor D e) U ∧
       (coverMap e) '' U = e.source ∧
       (∀ t θ : ℝ,
         (cartesianParam D ∘ coverMap e) (WithLp.toLp 2 (t, θ + 2 * Real.pi)) =
           (cartesianParam D ∘ coverMap e) (WithLp.toLp 2 (t, θ))) ∧
       (∀ p ∈ U,
         (cartesianParam D ∘ coverMap e) p ∈ D.endSet ∧
         Real.exp (2 * (WithLp.ofLp p).1) ≤ cylinderFactor D e p ∧
         cylinderFactor D e p ≤ 2 * Real.exp (2 * (WithLp.ofLp p).1) ∧
         0 < cylinderFactor D e p ∧
         frameRadius D ((cartesianParam D ∘ coverMap e) p) / 2 ≤ Real.exp (WithLp.ofLp p).1 ∧
         Real.exp (WithLp.ofLp p).1 ≤ 3 * frameRadius D ((cartesianParam D ∘ coverMap e) p) / 2 ∧
         |(WithLp.ofLp p).1 - Real.log (frameRadius D ((cartesianParam D ∘ coverMap e) p))| ≤
           2 * valueConstant D / (frameRadius D ((cartesianParam D ∘ coverMap e) p)) ^ 2 ∧
         ∀ a b : WithLp 2 (ℝ × ℝ),
           graphPullbackMetric (fderiv ℝ D.f (coverMap e p))
             (fderiv ℝ (coverMap e) p a) (fderiv ℝ (coverMap e) p b) =
               cylinderFactor D e p * inner ℝ a b) ∧
       (let metric := pullbackContMDiffRiemannianMetric F
        letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨metric.toRiemannianMetric⟩
        ∀ p ∈ U, ∀ a b : WithLp 2 (ℝ × ℝ),
          inner ℝ
            (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I (cartesianParam D ∘ coverMap e) p a)
            (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I (cartesianParam D ∘ coverMap e) p b) =
              cylinderFactor D e p * inner ℝ a b)) := by
  have hK := valueConstant_nonneg D
  have hC := HorizontalConjugateError.errorConstant_nonneg D
  have hR : 2 ≤ derivativeRadius D := by
    have h := le_max_right (max (2 * D.R) 1) (2 * HorizontalConjugateError.errorConstant D + 2)
    change 2 ≤ max (max (2 * D.R) 1) (2 * HorizontalConjugateError.errorConstant D + 2)
    linarith
  have hT : 0 < targetRadius D := by dsimp only [targetRadius]; linarith
  let U := {p : WithLp 2 (ℝ × ℝ) | Real.log (targetRadius D) < (WithLp.ofLp p).1}
  have hU : IsOpen U := isOpen_lt continuous_const
    (continuous_fst.comp (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap.continuous)
  have htarget {p : WithLp 2 (ℝ × ℝ)} (hp : p ∈ U) : poleBase p ∈ e.target := by
    rw [het]
    change targetRadius D < ‖poleBase p‖
    rw [norm_poleBase]
    exact (Real.log_lt_iff_lt_exp hT).mp hp
  have hpoint {p : WithLp 2 (ℝ × ℝ)} (hp : p ∈ U) : coverMap e p ∈ e.source :=
    e.symm.map_source (htarget hp)
  have hfar {x : WithLp 2 (ℝ × ℝ)} (hx : x ∈ e.source) :
      derivativeRadius D < ‖x‖ ∧ 2 * valueConstant D ≤ ‖x‖ ^ 2 := by
    have hs : sourceRadius D < ‖x‖ := hsourceRadius x hx
    dsimp only [sourceRadius] at hs
    exact ⟨by linarith, by nlinarith [sq_nonneg (‖x‖ - 1)]⟩
  have hcover : ContDiffOn ℝ 2 (coverMap e) U :=
    (contDiffOn_coverMap hci).mono (fun _ hp ↦ htarget hp)
  have hphys : ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 (cartesianParam D ∘ coverMap e) U :=
    (contMDiffOn_cartesianParam D).comp hcover.contMDiffOn (fun _ hp ↦ hsource (hpoint hp))
  have hfactorC : ContDiffOn ℝ 1 (cylinderFactor D e) U := by
    have hmf := contDiffOn_metricFactor (isOpen_lt continuous_const continuous_norm) D.hf
    have hcomp := hmf.comp (hcover.of_le (by norm_num)) (fun _ hp ↦ (hsource (hpoint hp)).1)
    have ht : ContDiff ℝ 1 (fun p : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp p).1) :=
      contDiff_fst.comp (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap.contDiff
    exact ((contDiff_const.mul ht).exp).contDiffOn.div hcomp
      (fun p _ ↦ ne_of_gt (metricFactor_pos D.f (coverMap e p)))
  have hmetric {p : WithLp 2 (ℝ × ℝ)} (hp : p ∈ U) (a b : WithLp 2 (ℝ × ℝ)) :
      graphPullbackMetric (fderiv ℝ D.f (coverMap e p))
        (fderiv ℝ (coverMap e) p a) (fderiv ℝ (coverMap e) p b) =
          cylinderFactor D e p * inner ℝ a b :=
    graph_metric_coverMap hce hci (htarget hp) (ne_of_gt (metricFactor_pos D.f _))
      (hconformal _ (hpoint hp)) a b
  refine ⟨hT, hcover, hphys, hfactorC, ?_, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact hpoint hp
    · intro x hx
      have hy : targetRadius D < ‖e x‖ := by have h := e.map_source hx; rwa [het] at h
      obtain ⟨p, hpole, hheight⟩ := exists_poleBase (norm_pos_iff.mp (hT.trans hy))
      refine ⟨p, ?_, ?_⟩
      · change Real.log (targetRadius D) < (WithLp.ofLp p).1
        rw [hheight]
        exact (Real.log_lt_log_iff hT (hT.trans hy)).mpr hy
      · change e.symm (poleBase p) = x
        rw [hpole, e.left_inv hx]
  · intro t θ
    dsimp only [Function.comp_apply]
    rw [coverMap_add_two_pi]
  · intro p hp
    have hx := hsource (hpoint hp)
    have hxp : 0 < ‖coverMap e p‖ := zero_lt_one.trans hx.2
    have hfactor := metricFactor_bounds D (hfar (hpoint hp)).1
    have hcpos := metricFactor_pos D.f (coverMap e p)
    have hlower : Real.exp (2 * (WithLp.ofLp p).1) ≤ cylinderFactor D e p := by
      apply (le_div_iff₀ hcpos).mpr
      exact mul_le_of_le_one_right (Real.exp_nonneg _) hfactor.2
    have hupper : cylinderFactor D e p ≤ 2 * Real.exp (2 * (WithLp.ofLp p).1) := by
      apply (div_le_iff₀ hcpos).mpr
      nlinarith [Real.exp_pos (2 * (WithLp.ofLp p).1)]
    have hradius : frameRadius D ((cartesianParam D ∘ coverMap e) p) = ‖coverMap e p‖ := by
      dsimp only [Function.comp_apply]
      rw [cartesianParam_chart D ⟨coverMap e p, hx⟩, frameRadius_chart]
    have hnorm : ‖e (coverMap e p)‖ = Real.exp (WithLp.ofLp p).1 := by
      change ‖e (e.symm (poleBase p))‖ = _
      rw [e.right_inv (htarget hp), norm_poleBase]
    have hcmp := NearIdentityRadius.radius_comparison hxp (hfar (hpoint hp)).2 (herror _ (hpoint hp))
    have hlog := NearIdentityRadius.log_radius_error hxp (hfar (hpoint hp)).2 (herror _ (hpoint hp))
    rw [hnorm] at hcmp hlog
    rw [Real.log_exp] at hlog
    refine ⟨?_, hlower, hupper, (Real.exp_pos _).trans_le hlower, ?_, ?_, ?_, hmetric hp⟩
    · dsimp only [Function.comp_apply]
      rw [cartesianParam_chart D ⟨coverMap e p, hx⟩]
      exact (D.chart ⟨coverMap e p, hx⟩).2
    · rw [hradius]; exact hcmp.1
    · rw [hradius]; exact hcmp.2
    · rw [hradius]; exact hlog
  · dsimp only
    intro p hp a b
    rw [inner_mfderiv_cartesianParam_comp D (hcover.contDiffAt (hU.mem_nhds hp)) (hsource (hpoint hp))]
    exact hmetric hp a b

/-- A complete original conformal tail has a constructed C2 cylinder covering,
with the actual immersion-induced metric, positive growing conformal factor,
angular periodicity, and uniform comparison with the original physical radius.
Every chart, inverse, covering and quantitative bound is a conclusion. -/
theorem exists_conformal_cylinder (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
      (∀ x, e x = coordinateMap u x) ∧
      e.target = {y | targetRadius D < ‖y‖} ∧
      0 < targetRadius D ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      {x | targetRadius D + valueConstant D < ‖x‖} ⊆ e.source ∧
      e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      (let U := {p : WithLp 2 (ℝ × ℝ) | Real.log (targetRadius D) < (WithLp.ofLp p).1}
       ContDiffOn ℝ 2 (coverMap e) U ∧
       ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 (cartesianParam D ∘ coverMap e) U ∧
       ContDiffOn ℝ 1 (cylinderFactor D e) U ∧
       (coverMap e) '' U = e.source ∧
       (∀ t θ : ℝ,
         (cartesianParam D ∘ coverMap e) (WithLp.toLp 2 (t, θ + 2 * Real.pi)) =
           (cartesianParam D ∘ coverMap e) (WithLp.toLp 2 (t, θ))) ∧
       (∀ p ∈ U,
         (cartesianParam D ∘ coverMap e) p ∈ D.endSet ∧
         Real.exp (2 * (WithLp.ofLp p).1) ≤ cylinderFactor D e p ∧
         cylinderFactor D e p ≤ 2 * Real.exp (2 * (WithLp.ofLp p).1) ∧
         0 < cylinderFactor D e p ∧
         frameRadius D ((cartesianParam D ∘ coverMap e) p) / 2 ≤ Real.exp (WithLp.ofLp p).1 ∧
         Real.exp (WithLp.ofLp p).1 ≤ 3 * frameRadius D ((cartesianParam D ∘ coverMap e) p) / 2 ∧
         |(WithLp.ofLp p).1 - Real.log (frameRadius D ((cartesianParam D ∘ coverMap e) p))| ≤
           2 * valueConstant D / (frameRadius D ((cartesianParam D ∘ coverMap e) p)) ^ 2 ∧
         ∀ a b : WithLp 2 (ℝ × ℝ),
           graphPullbackMetric (fderiv ℝ D.f (coverMap e p))
             (fderiv ℝ (coverMap e) p a) (fderiv ℝ (coverMap e) p b) =
               cylinderFactor D e p * inner ℝ a b) ∧
       (let metric := pullbackContMDiffRiemannianMetric F
        letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨metric.toRiemannianMetric⟩
        ∀ p ∈ U, ∀ a b : WithLp 2 (ℝ × ℝ),
          inner ℝ
            (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I (cartesianParam D ∘ coverMap e) p a)
            (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I (cartesianParam D ∘ coverMap e) p b) =
              cylinderFactor D e p * inner ℝ a b)) := by
  obtain ⟨u, e, he, hes, het, hce, hci, htail, hsource, _, _, hm, _⟩ :=
    exists_global_conformal_chart D hE hminimal
  obtain ⟨hT, hcylinder⟩ := cylinder_for_chart D e het hce hci hsource
    (fun x hx ↦ by rw [hes] at hx; exact hx.1)
    (fun x hx ↦ (hm x hx).1) (fun x hx ↦ (hm x hx).2.2.2)
  exact ⟨u, e, he, het, hT, hce, hci, htail, hsource, hcylinder⟩

end SteklovLean.RegularEndConformalCylinder

/-- info: 'SteklovLean.RegularEndConformalCylinder.cylinderFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalCylinder.cylinderFactor

/-- info: 'SteklovLean.RegularEndConformalCylinder.exists_conformal_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalCylinder.exists_conformal_cylinder

/-- info: 'SteklovLean.RegularEndConformalCylinder.cylinder_for_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalCylinder.cylinder_for_chart
