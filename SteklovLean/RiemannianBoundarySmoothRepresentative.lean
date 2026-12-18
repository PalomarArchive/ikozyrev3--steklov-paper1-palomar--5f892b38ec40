module

public import SteklovLean.RiemannianFixedHessianZeroTracePhysicalContinuous
public import SteklovLean.RiemannianPhysicalHarmonicBoundarySmooth

@[expose] public section

/-! # Smoothness of continuous physical representatives from local chart germs -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianBoundarySmoothRepresentative

open AffineHaarWeakTransport FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) := halfSpaceBasis e

variable [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]

/-- A continuous physical representative inherits boundary smoothness from
an almost-everywhere equal smooth centered chart germ. Equality is required
only on an open coordinate neighborhood of the boundary point. -/
theorem contMDiffAt_of_local_coordinate_germ
    {f u : M → ℝ} (hu : Continuous u)
    (hfu : f =ᵐ[Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)] u)
    (c : M) (z : E)
    (hz : z ∈ frontier (range (I e)))
    (hzT : z ∈ (extChartAt (I e) c).target)
    (U : Set CoordinatePlane) (w : CoordinatePlane → ℝ)
    (hU : IsOpen U)
    (hzU : (affine (coordinateFrame e) (-coordinateFrame e z)) z ∈ U)
    (hw : Continuous w)
    (hlocal : ∀ᵐ x ∂(volume : Measure CoordinatePlane),
      x ∈ U ∩ upperHalfPlane →
        w x = f ((extChartAt (I e) c).symm
          ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x)))
    (hsmooth : ContDiffWithinAt ℝ ∞
      (fun y : E ↦ w ((affine (coordinateFrame e) (-coordinateFrame e z)) y))
      (range (I e)) z) :
    ContMDiffAt (I e) 𝓘(ℝ, ℝ) ∞ u ((extChartAt (I e) c).symm z) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let V : Set M := (extChartAt (I e) c).source ∩
    (extChartAt (I e) c) ⁻¹' (T ⁻¹' U)
  let g : M → ℝ := fun p ↦ w (T (extChartAt (I e) c p))
  have hV : IsOpen V :=
    (continuousOn_extChartAt c).isOpen_inter_preimage
      (isOpen_extChartAt_source c) (hU.preimage T.continuous)
  have hpV : (extChartAt (I e) c).symm z ∈ V := by
    have hpS := (extChartAt (I e) c).map_target hzT
    refine ⟨hpS, ?_⟩
    change T (extChartAt (I e) c ((extChartAt (I e) c).symm z)) ∈ U
    rw [(extChartAt (I e) c).right_inv hzT]
    exact hzU
  have hg : ContinuousOn g V := by
    apply hw.comp_continuousOn
    exact T.continuous.comp_continuousOn
      ((continuousOn_extChartAt c).mono inter_subset_left)
  have hcentered :=
    (FullChartHaarNormalization.measurePreserving_affine_basisHaar e z).quasiMeasurePreserving.ae
      hlocal
  have hchart : ∀ᵐ y ∂(b e).addHaar,
      y ∈ (extChartAt (I e) c).target →
        ((extChartAt (I e) c).symm y ∈ V →
          f ((extChartAt (I e) c).symm y) =
            g ((extChartAt (I e) c).symm y)) := by
    filter_upwards [hcentered] with y hy hyT hyV
    have hyU : T y ∈ U := by
      have := hyV.2
      change T (extChartAt (I e) c ((extChartAt (I e) c).symm y)) ∈ U at this
      rwa [(extChartAt (I e) c).right_inv hyT] at this
    have hyUpper : T y ∈ upperHalfPlane :=
      HalfSpaceEnergyLift.center_mem_upper e z hz
        (extChartAt_target_subset_range c hyT)
    have heq := hy ⟨hyU, hyUpper⟩
    change f ((extChartAt (I e) c).symm y) =
      w (T (extChartAt (I e) c ((extChartAt (I e) c).symm y)))
    rw [(extChartAt (I e) c).right_inv hyT]
    simpa only [T, Homeomorph.symm_apply_apply] using heq.symm
  have hsource := BoundaryWeakUniqueness.ae_weighted_source_of_ae_chart
    (I e) (b e).addHaar (b e) c (fun _ : M ↦ (1 : ℝ≥0∞))
      (P := fun p ↦ p ∈ V → f p = g p) hchart
  have hsource' : ∀ᵐ p ∂(Pointwise.riemannianMeasure
      (I e) (b e).addHaar (b e)).restrict (extChartAt (I e) c).source,
      p ∈ V → f p = g p := by
    rw [show (fun _ : M ↦ (1 : ℝ≥0∞)) = 1 by rfl, withDensity_one] at hsource
    exact hsource
  have hae : f =ᵐ[(Pointwise.riemannianMeasure
      (I e) (b e).addHaar (b e)).restrict V] g := by
    have hVsub : V ⊆ (extChartAt (I e) c).source := fun _ hp ↦ hp.1
    have hrest := ae_restrict_of_ae_restrict_of_subset hVsub hsource'
    filter_upwards [hrest, ae_restrict_mem hV.measurableSet] with p hp hpV'
    exact hp hpV'
  let dA : Measure M := Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)
  letI : Measure.IsOpenPosMeasure dA :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
      (M := M) (I e) (b e).addHaar (b e)
  have hgu : EqOn g u V :=
    dA.eqOn_open_of_ae_eq (hae.symm.trans (ae_restrict_of_ae hfu))
      hV hg hu.continuousOn
  have hgSmooth : ContMDiffAt (I e) 𝓘(ℝ, ℝ) ∞ g
      ((extChartAt (I e) c).symm z) := by
    have hpSource := (extChartAt (I e) c).map_target hzT
    have hpChartSource : (extChartAt (I e) c).symm z ∈
        (chartAt (EuclideanHalfSpace 2) c).source := by
      simpa only [extChartAt_source] using hpSource
    apply (contMDiffAt_iff_source_of_mem_source
      (I' := 𝓘(ℝ, ℝ)) (x := c) hpChartSource).2
    apply ContDiffWithinAt.contMDiffWithinAt
    rw [(extChartAt (I e) c).right_inv hzT]
    have hopenTarget : IsOpen
        ((ModelWithCorners.symm (I e) : E → EuclideanHalfSpace 2) ⁻¹'
          (chartAt (EuclideanHalfSpace 2) c).target) :=
      (chartAt (EuclideanHalfSpace 2) c).open_target.preimage
        (ModelWithCorners.continuous_symm (I e))
    have hzOpen : z ∈
        (ModelWithCorners.symm (I e) : E → EuclideanHalfSpace 2) ⁻¹'
          (chartAt (EuclideanHalfSpace 2) c).target := by
      rw [extChartAt_target] at hzT
      exact hzT.1
    have htarget : ∀ᶠ y in nhdsWithin z (range (I e)),
        y ∈ (extChartAt (I e) c).target := by
      filter_upwards [Filter.Eventually.filter_mono inf_le_left
        (hopenTarget.mem_nhds hzOpen), self_mem_nhdsWithin] with y hy hyRange
      rw [extChartAt_target]
      exact ⟨hy, hyRange⟩
    apply hsmooth.congr_of_eventuallyEq
    · filter_upwards [htarget] with y hy
      change w (T (extChartAt (I e) c ((extChartAt (I e) c).symm y))) = w (T y)
      rw [(extChartAt (I e) c).right_inv hy]
    · change w (T (extChartAt (I e) c ((extChartAt (I e) c).symm z))) = w (T z)
      rw [(extChartAt (I e) c).right_inv hzT]
  apply hgSmooth.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hpV] with p hp
  exact (hgu hp).symm

end SteklovLean.RiemannianBoundarySmoothRepresentative

/-- info: 'SteklovLean.RiemannianBoundarySmoothRepresentative.contMDiffAt_of_local_coordinate_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmoothRepresentative.contMDiffAt_of_local_coordinate_germ
