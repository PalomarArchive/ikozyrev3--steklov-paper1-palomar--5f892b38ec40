module

public import SteklovLean.ConformalCurveCollarNeighborhood
public import SteklovLean.ConformalCurveCollarInverse
public import SteklovLean.ConformalAngularCoefficientPeriodicity
public import SteklovLean.ConformalBoundaryCircleCollar
public import SteklovLean.PeriodicPositiveCollarUniformity
public import SteklovLean.ConformalUniformGaussForm

@[expose] public section

/-! Source construction of periodic collar coordinates with a single smooth
positive intrinsic angular coefficient on a uniform per-component strip. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Bundle Manifold Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.ConformalPeriodicMetricCollar
open CompactOneSidedCollar ConformalIntrinsicAngularCoefficient ConformalSmoothCurveCollar
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : X => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
set_option quotPrecheck false in
local notation "B" => (I).boundary X

/-- Original smooth metric and compact actual boundary construct the map, circles,
periods, positive smooth intrinsic coefficient and the original Gauss formula
on one uniform full strip around each component.
No coefficient, parametrization, collar or metric formula is assumed. -/
theorem exists_periodic_metric_collar (hb : IsCompact (B : Set X)) [Nonempty B] :
    let : RiemannianBundle (fun p : X => TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∃ (r : ℝ) (F : B × OldTime → X), 0 < r ∧
      ContinuousOn F (univ ×ˢ strip r) ∧ InjOn F (univ ×ˢ strip r) ∧
      (∀ x : B, F (x,zeroTime) = x.val) ∧
      (∀ x : B, F '' (univ ×ˢ strip r) ∈ 𝓝 x.val) ∧
      ∀ x : B, ∃ T : ℝ, 0 < T ∧ ∃ H : AddCircle T ≃ₜ connectedComponent x,
        (∀ t : ℝ, (H (t : AddCircle T)).val =
          (RiemannianDirectionFlow.trajectory e g hb
            (⟨x, ⟨1, Or.inl rfl⟩⟩ :
              FiberBundleCore.TotalSpace (RiemannianBoundaryUnitCover.core e g)) t).proj) ∧
        (∀ s : ℝ, ∃ Q : ConformalNormalPatchData.Data e
            (extChartAt I ((H (s : AddCircle T)).val.val)
              ((H (s : AddCircle T)).val.val))
            ((H (s : AddCircle T)).val.val),
          F =ᶠ[𝓝 ((H (s : AddCircle T)).val, zeroTime)]
            ConformalIntrinsicFermiPatch.patch e (extChartAt I ((H (s : AddCircle T)).val.val)
              ((H (s : AddCircle T)).val.val))
              ((H (s : AddCircle T)).val.val) Q.F) ∧
        let C : ℝ × ℝ → X := fun q => F ((H (q.2 : AddCircle T)).val,
          ⟨min q.1 0,by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
        let A := coefficient e C
        (∀ s : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∃ J : X → ℝ × ℝ,
          ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ J (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ))) ∧
          (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∈ 𝓝 (H (s : AddCircle T)).val.val) ∧
          ContMDiffAt I 𝓘(ℝ,ℝ × ℝ) ∞ J (H (s : AddCircle T)).val.val ∧
          (∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), J (C q) = q) ∧
          (∀ y ∈ C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)),
            J y ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ) ∧ C (J y) = y)) ∧
        (∀ s : ℝ, ∃ Q : ConformalNormalPatchData.Data e
            (extChartAt I ((H (s : AddCircle T)).val.val)
              ((H (s : AddCircle T)).val.val))
            ((H (s : AddCircle T)).val.val),
          (H (s : AddCircle T)).val ∈ ConformalNormalPatchDomain.domain e Q ∧
          F =ᶠ[𝓝 ((H (s : AddCircle T)).val, zeroTime)]
            ConformalIntrinsicFermiPatch.patch e
              (extChartAt I ((H (s : AddCircle T)).val.val)
                ((H (s : AddCircle T)).val.val))
              ((H (s : AddCircle T)).val.val) Q.F ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ J : X → ℝ × ℝ,
            ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ J
              (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ))) ∧
            (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∈
              𝓝 (H (s : AddCircle T)).val.val) ∧
            ContMDiffAt I 𝓘(ℝ,ℝ × ℝ) ∞ J (H (s : AddCircle T)).val.val ∧
            (∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), J (C q) = q) ∧
            (∀ y ∈ C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)),
              J y ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ) ∧ C (J y) = y)) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
          ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ C (Ioc (-ρ) 0 ×ˢ univ) ∧
          ContDiffOn ℝ ∞ A (Ioc (-ρ) 0 ×ˢ univ) ∧
          (∀ q ∈ Ioc (-ρ) 0 ×ˢ (univ : Set ℝ), 0 < A q) ∧
          (∀ t ∈ Ioc (-ρ) 0, Periodic (fun s => A (t,s)) T) ∧
          (∀ p ∈ Ioc (-ρ) 0 ×ˢ (univ : Set ℝ), ∀ v w : ℝ × ℝ,
              inner ℝ (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I C (Iic 0 ×ˢ univ) p v)
                (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I C (Iic 0 ×ˢ univ) p w) =
                v.1*w.1 + A p*v.2*w.2) := by
  intro instMetric
  letI : CompactSpace {p : X // ModelWithCorners.IsBoundaryPoint I p} :=
    isCompact_iff_compactSpace.mp hb
  letI : Nonempty {p : X // ModelWithCorners.IsBoundaryPoint I p} := (inferInstance : Nonempty B)
  obtain ⟨P,S,r,F,_,hcover,hr,hg,ht,_,hc,hi,_,hn⟩ :=
    ConformalNormalNeighborhood.exists_normal_neighborhood (M := X) e
  refine ⟨r,F,hr,hc,hi,ht,hn,?_⟩
  intro x
  let p : FiberBundleCore.TotalSpace (RiemannianBoundaryUnitCover.core e g) :=
    ⟨x,⟨1,Or.inl rfl⟩⟩
  obtain ⟨T,hT,H,hTrajectory,hs,hu⟩ :=
    RiemannianBoundaryCircle.exists_circle_physical_unit_speed e g hb p
  let γ : ℝ → {p : X // ModelWithCorners.IsBoundaryPoint I p} :=
    fun t => (H (t : AddCircle T)).val
  have hFermiGerms : ∀ s : ℝ, ∃ Q : ConformalNormalPatchData.Data e
      (extChartAt I ((H (s : AddCircle T)).val.val)
        ((H (s : AddCircle T)).val.val))
      ((H (s : AddCircle T)).val.val),
      F =ᶠ[𝓝 ((H (s : AddCircle T)).val, zeroTime)]
        ConformalIntrinsicFermiPatch.patch e
          (extChartAt I ((H (s : AddCircle T)).val.val)
            ((H (s : AddCircle T)).val.val))
          ((H (s : AddCircle T)).val.val) Q.F := by
    intro s
    obtain ⟨Q, _hcenter, hQ⟩ :=
      ConformalNormalMapGerms.exists_centered_patch_germ e P S hcover hg (γ s)
    exact ⟨Q, hQ⟩
  refine ⟨T,hT,H,hTrajectory,hFermiGerms,?_⟩
  let C : ℝ × ℝ → X := fun q => F (curveLift e γ q)
  have hv (t : ℝ) : mfderiv 𝓘(ℝ,ℝ) I (fun s => (γ s).val) t 1 ≠ 0 := by
    intro hz
    have hh := hu t
    change g.inner (γ t).val
      (mfderiv 𝓘(ℝ,ℝ) I (fun s => (γ s).val) t 1)
      (mfderiv 𝓘(ℝ,ℝ) I (fun s => (γ s).val) t 1) = 1 at hh
    rw [hz] at hh
    simpa using hh
  have hJoint : ∀ s : ℝ, ∃ Q : ConformalNormalPatchData.Data e
      (extChartAt I ((H (s : AddCircle T)).val.val)
        ((H (s : AddCircle T)).val.val))
      ((H (s : AddCircle T)).val.val),
      (H (s : AddCircle T)).val ∈ ConformalNormalPatchDomain.domain e Q ∧
      F =ᶠ[𝓝 ((H (s : AddCircle T)).val, zeroTime)]
        ConformalIntrinsicFermiPatch.patch e
          (extChartAt I ((H (s : AddCircle T)).val.val)
            ((H (s : AddCircle T)).val.val))
          ((H (s : AddCircle T)).val.val) Q.F ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ J : X → ℝ × ℝ,
        ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ J
          (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ))) ∧
        (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∈
          𝓝 (H (s : AddCircle T)).val.val) ∧
        ContMDiffAt I 𝓘(ℝ,ℝ × ℝ) ∞ J (H (s : AddCircle T)).val.val ∧
        (∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), J (C q) = q) ∧
        (∀ y ∈ C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)),
          J y ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ) ∧ C (J y) = y) := by
    intro s
    obtain ⟨Q,hQ,hgQ⟩ :=
      ConformalNormalMapGerms.exists_centered_patch_germ e P S hcover hg (γ s)
    have hdQ := ConformalNormalPatchDomain.domain_data e Q hQ
    obtain ⟨δ,hδ,J,hJ,hleft,hright⟩ :=
      ConformalCurveCollarInverse.exists_smooth_curve_inverse e Q γ hs hv
        ⟨hdQ.1,hdQ.2.2.1⟩ hgQ
    have hneigh :=
      ConformalCurveCollarNeighborhood.image_half_rectangle_mem_nhds e γ hs hv s Q hgQ hδ
    exact ⟨Q,hQ,hgQ,δ,hδ,J,hJ,hneigh,hJ.contMDiffAt hneigh,hleft,hright⟩
  refine ⟨?_,?_⟩
  · intro s
    obtain ⟨_,_,_,δ,hδ,J,hJ,hneigh,hJat,hleft,hright⟩ := hJoint s
    exact ⟨δ,hδ,J,hJ,hneigh,hJat,hleft,hright⟩
  refine ⟨hJoint,?_⟩
  have hlocalC : ∀ s : ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0,s) ∈ U ∧
      ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ C (U ∩ (Iic 0 ×ˢ univ)) := by
    intro s
    obtain ⟨i,hiS,hsi⟩ := hcover (γ s)
    have hd := ConformalNormalPatchDomain.domain_data e (P i) hsi
    exact exists_smooth_neighborhood e (P i) γ hs ⟨hd.1,hd.2.2.1⟩ (hg i hiS _ hsi)
  have hlocalA (s : ℝ) : ∃ δ : ℝ, 0 < δ ∧
      ContDiffOn ℝ ∞ (coefficient e C) (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∧
      (∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), 0 < coefficient e C q) ∧
      ∀ p ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), ∀ v w : ℝ × ℝ,
        inner ℝ (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I C (Iic 0 ×ˢ univ) p v)
          (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I C (Iic 0 ×ˢ univ) p w) =
          v.1*w.1 + coefficient e C p*v.2*w.2 := by
    obtain ⟨i,hiS,hsi⟩ := hcover (γ s)
    have hd := ConformalNormalPatchDomain.domain_data e (P i) hsi
    obtain ⟨δ,hδ,_,hsm,hpos,hform⟩ := exists_positive_smooth_reading e (P i) γ hs hv
      ⟨hd.1,hd.2.2.1⟩ (hg i hiS _ hsi)
    exact ⟨δ,hδ,hsm,hpos,hform⟩
  have hpC : ∀ t : ℝ, Periodic (fun s => C (t,s)) T := by
    intro t s
    simp only [C,curveLift,γ,AddCircle.coe_add_period]
  obtain ⟨d,hd,hsmC⟩ := PeriodicSmoothCollarUniformity.exists_uniform_smooth_strip hT hpC hlocalC
  let R := min d r
  have hR : 0 < R := lt_min hd hr
  have hsub {a b : ℝ} (hab : a ≤ b) :
      Ioc (-a) 0 ×ˢ (univ : Set ℝ) ⊆ Ioc (-b) 0 ×ˢ univ :=
    fun q hq => ⟨⟨by linarith [hq.1.1],hq.1.2⟩,mem_univ _⟩
  have hsmR : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ C (Ioc (-R) 0 ×ˢ univ) :=
    hsmC.mono (hsub (min_le_left d r))
  have hpA : ∀ t ∈ Ioc (-R) 0, Periodic (fun s => coefficient e C (t,s)) T :=
    fun t ht => ConformalAngularCoefficientPeriodicity.coefficient_periodic_on_strip e
      (fun q => hpC q.1 q.2) hsmR ht
  obtain ⟨ρ,hρ,hρR,hsmA,hposA⟩ :=
    PeriodicPositiveCollarUniformity.exists_uniform_smooth_positive_strip hT hR hpA
      (fun s => by obtain ⟨δ,hδ,hsm,hpos,_⟩ := hlocalA s; exact ⟨δ,hδ,hsm,hpos⟩)
  obtain ⟨κ,hκ,hκρ,hform⟩ := ConformalUniformGaussForm.exists_uniform_gauss_strip e hT hρ
    (fun q => hpC q.1 q.2) (hsmR.mono (hsub hρR))
    (fun s => by obtain ⟨δ,hδ,_,_,hG⟩ := hlocalA s; exact ⟨δ,hδ,hG⟩)
  have hκR := hκρ.trans hρR
  refine ⟨κ,hκ,hκR.trans (min_le_right d r),hsmR.mono (hsub hκR),
    hsmA.mono (hsub hκρ),?_,?_,?_⟩
  · intro q hq
    exact hposA q (hsub hκρ hq)
  · intro t ht
    exact hpA t ((hsub hκR (show (t,0) ∈ Ioc (-κ) 0 ×ˢ (univ : Set ℝ) from ⟨ht,mem_univ _⟩)).1)
  · exact hform

end SteklovLean.ConformalPeriodicMetricCollar

/-- info: 'SteklovLean.ConformalPeriodicMetricCollar.exists_periodic_metric_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPeriodicMetricCollar.exists_periodic_metric_collar
