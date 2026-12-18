module

public import SteklovLean.PhysicalCapRimCircle
public import SteklovLean.ConformalScaledCollarInverse
public import SteklovLean.ConformalPeriodicMetricCollar
public import SteklovLean.ConformalNormalizedWarping
public import SteklovLean.ConformalScaledGaussForm
public import SteklovLean.FlatCapFermiSeamMetric

@[expose] public section

/-! Construct a normalized smooth flat-centre cap coefficient from the
original metric and boundary. Global manifold gluing is not asserted here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Bundle Manifold Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.ConformalSourceCapCoefficient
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

/-- The actual source geometry supplies the normalized warping and a smooth
flat-centre cap coefficient, with exact old-side squared coefficient agreement and the full original
metric of the smooth normalized periodic map. -/
theorem exists_source_cap_coefficient (hb : IsCompact (B : Set X)) [Nonempty B]
    (a c : ℝ) (hc : 0 < c) :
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
            ConformalIntrinsicFermiPatch.patch e
              (extChartAt I ((H (s : AddCircle T)).val.val)
                ((H (s : AddCircle T)).val.val))
              ((H (s : AddCircle T)).val.val) Q.F) ∧
        let C : ℝ × ℝ → X := fun q => F ((H (q.2 : AddCircle T)).val,
          ⟨min q.1 0,by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
        let A := coefficient e C
        (∀ R : ℝ, 0 < R → ∃ rim : connectedComponent x ≃ₜ PhysicalBoundaryCapPushout.CapRim R,
          ∀ θ : ℝ, (rim (H ((ConformalNormalizedWarping.scale T*θ : ℝ) : AddCircle T))).val =
            RegularEndGraph.polarBase R θ) ∧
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
                v.1*w.1 + A p*v.2*w.2) ∧
          ∃ ε : ℝ, 0 < ε ∧ 2*ε < ρ ∧ ∃ χ : ℝ × ℝ → ℝ,
            ContDiff ℝ ∞ χ ∧
            EqOn χ (ConformalNormalizedWarping.warping T A) (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) ∧
            (∀ u θ : ℝ, 0 ≤ u → u < 3+c → 0 < χ (u,θ)) ∧
            (∀ θ v : ℝ, 0 ≤ v → v ≤ c → χ (3+c-v,θ) = v) ∧
            (∀ u θ : ℝ, χ (u,θ+2*Real.pi) = χ (u,θ)) ∧
            (∀ q ∈ Icc (-ε) 0 ×ˢ (univ : Set ℝ),
              (χ q)^2 = (ConformalNormalizedWarping.scale T)^2 *
                A (q.1,ConformalNormalizedWarping.scale T*q.2)) ∧
            ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞
              (fun q : ℝ × ℝ => C (q.1,ConformalNormalizedWarping.scale T*q.2))
              (Ioc (-ρ) 0 ×ˢ univ) ∧
            (∀ t θ : ℝ, C (t,ConformalNormalizedWarping.scale T*(θ+2*Real.pi)) =
              C (t,ConformalNormalizedWarping.scale T*θ)) ∧
            (∀ θ : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∃ Jn : X → ℝ × ℝ,
              let k := ConformalNormalizedWarping.scale T
              let D := (fun q : ℝ × ℝ => (q.1,k*q.2)) ⁻¹'
                (Ioc (-δ) 0 ×ˢ Ioo (k*θ-δ) (k*θ+δ))
              let Cn := fun q : ℝ × ℝ => C (q.1,k*q.2)
              ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ Jn (Cn '' D) ∧
              (Cn '' D ∈ 𝓝 (H ((k*θ : ℝ) : AddCircle T)).val.val) ∧
              ContMDiffAt I 𝓘(ℝ,ℝ × ℝ) ∞ Jn (H ((k*θ : ℝ) : AddCircle T)).val.val ∧
              (∀ q ∈ D, Jn (Cn q) = q) ∧
              (∀ y ∈ Cn '' D, Jn y ∈ D ∧ Cn (Jn y) = y)) ∧
            ∀ p ∈ Icc (-ε) 0 ×ˢ (univ : Set ℝ), ∀ v w : ℝ × ℝ,
              inner ℝ
                (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I
                  (fun q : ℝ × ℝ => C (q.1,ConformalNormalizedWarping.scale T*q.2))
                  (Iic 0 ×ˢ univ) p v)
                (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I
                  (fun q : ℝ × ℝ => C (q.1,ConformalNormalizedWarping.scale T*q.2))
                  (Iic 0 ×ˢ univ) p w) =
                v.1*w.1 + (χ p)^2*v.2*w.2 ∧
              inner ℝ
                (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I
                  (fun q : ℝ × ℝ => C (q.1,ConformalNormalizedWarping.scale T*q.2))
                  (Iic 0 ×ˢ univ) p v)
                (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I
                  (fun q : ℝ × ℝ => C (q.1,ConformalNormalizedWarping.scale T*q.2))
                  (Iic 0 ×ˢ univ) p w) =
                FlatCapCartesianTensor.metricInner χ c (FlatCapFermiSeamMetric.fermiToCartesian c p)
                  (fderiv ℝ (FlatCapFermiSeamMetric.fermiToCartesian c) p v)
                  (fderiv ℝ (FlatCapFermiSeamMetric.fermiToCartesian c) p w) := by
  intro instMetric
  obtain ⟨r,F,hr,hcont,hinj,htrace,hcover,hcomp⟩ :=
    ConformalPeriodicMetricCollar.exists_periodic_metric_collar e g hb
  refine ⟨r,F,hr,hcont,hinj,htrace,hcover,?_⟩
  intro x
  obtain ⟨T,hT,H,hTrajectory,hGerms,hInv,hJoint,ρ,hρ,hρr,hsmC,hsmA,hposA,hperA,hGauss⟩ :=
    hcomp x
  refine ⟨T,hT,H,hTrajectory,hGerms,?_,hInv,hJoint,ρ,hρ,hρr,hsmC,hsmA,hposA,hperA,hGauss,?_⟩
  · intro R hR
    exact ⟨PhysicalCapRimCircle.rimOfCircle T R hT hR H,
      fun θ => PhysicalCapRimCircle.rimOfCircle_scaled T R hT hR H θ⟩
  obtain ⟨ε,hε,hερ,χ,hχ,he,hχpos,hpolar,hχper,hsq⟩ :=
    ConformalNormalizedWarping.exists_normalized_cap_coefficient hT hρ a c hc hsmA hposA hperA
  refine ⟨ε,hε,hερ,χ,hχ,he,hχpos,hpolar,hχper,hsq,?_,?_,?_,?_⟩
  · exact ConformalScaledGaussForm.smooth_angular_scale e (ConformalNormalizedWarping.scale T) hsmC
  · intro t θ
    simp only [ConformalNormalizedWarping.scale_period,AddCircle.coe_add_period]
  · intro θ
    obtain ⟨δ,hδ,J,hJ,hn,_,hl,hr⟩ := hInv (ConformalNormalizedWarping.scale T*θ)
    refine ⟨δ,hδ,ConformalScaledCollarInverse.angularUnscale
      (ConformalNormalizedWarping.scale T) ∘ J,?_⟩
    exact ConformalScaledCollarInverse.scaled_inverse I
      (ne_of_gt (ConformalNormalizedWarping.scale_pos hT)) hJ hn hl hr
  · intro p hp v w
    have hpp : p ∈ Ioc (-ρ) 0 ×ˢ (univ : Set ℝ) :=
      ⟨⟨by linarith [hp.1.1],hp.1.2⟩,mem_univ _⟩
    have hh := ConformalScaledGaussForm.gauss_angular_scale e
      (ConformalNormalizedWarping.scale T) hsmC hGauss hpp v w
    rw [← hsq p hp] at hh
    refine ⟨hh,hh.trans ?_⟩
    exact (FlatCapFermiSeamMetric.metricInner_old_fermi_side_bilinear
      c p.1 p.2 v w hc hp.1.2 hχper).symm

end SteklovLean.ConformalSourceCapCoefficient

/-- info: 'SteklovLean.ConformalSourceCapCoefficient.exists_source_cap_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSourceCapCoefficient.exists_source_cap_coefficient
