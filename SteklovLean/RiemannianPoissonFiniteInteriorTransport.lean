module

public import SteklovLean.RiemannianPoissonFinitePhysicalGreen
public import SteklovLean.FullChartIntrinsicPhysicalTestGreen
public import SteklovLean.FullChartIntrinsicFinitePoissonGreen

@[expose] public section

/-! # Physical interior transport for finite Poisson Green identities

The plateau supporting a local finite Poisson field lies strictly inside the
unit-cutoff core of its construction chart.  Thus its coordinate first and
second derivatives vanish wherever that cutoff is not locally one.  This is
the support mechanism needed to return the two interior terms of the finite
coordinate Green identity to global Riemannian integrals.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonFiniteInteriorTransport

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartAffineWeakJet
open AffineHaarWeakTransport FullChartCoreDomain
open FullChartSmoothBoundaryScalar FullChartIntrinsicCoreDomain
open FullChartIntrinsicCoreLaplacian FullChartIntrinsicPhysicalTestGreen
open FullChartIntrinsicC1FluxCoefficients FullChartCenteredAreaMeasure
open RiemannianCenteredAreaIntegration
open FullChartCoreAreaPair
open RiemannianGlobalBoundaryMeasure RiemannianBoundaryPieceL2
open FullChartH32PoissonPlateauPush FullChartPoissonFiniteTrace
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWithinApprox
open HalfSpacePlateauJetMultiplier FullChartPlateauJetMultiplier
open FinitePoissonPlateauCompactEnergy FinitePoissonClassicalJet
open RiemannianPoissonFinitePhysicalGreen

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- Off the open unit-cutoff domain, the coordinate multiplier of one
plateau Poisson field has an ambient zero germ. -/
theorem coordinatePlateauMultiplier_eventuallyEq_zero_of_not_mem_domain
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) (i : Fin r) {x : CoordinatePlane}
    (hxU : x ∈ upperHalfPlane) (hxD : x ∉ domain e C (P i)) :
    coordinatePlateauMultiplier e C P Q R i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let y := T.symm x
  by_cases hP : y ∈ tsupport (P i).cutoff
  · have hyR : y ∈ range (I e) :=
      FullChartBoundaryPullbackApprox.uncenter_mem_range e (P i).modelPoint
        (P i).modelPoint_mem_frontier hxU
    have hyB : y ∈ (P i).buffer := (P i).support_range ⟨hP, hyR⟩
    have hyT : y ∈ (extChartAt (I e) (C.centres (P i).chartIndex)).target :=
      (P i).buffer_subset_target hyB
    let p := (extChartAt (I e) (C.centres (P i).chartIndex)).symm y
    have hpR : p ∉ tsupport (R.cutoff i) := by
      intro hp
      have hpC : p ∈ (P i).core :=
        (P i).region_subset_core (R.support_region i hp)
      have hdom := reading_mem_domain e C (P i) hpC
      have hright := (extChartAt (I e) (C.centres (P i).chartIndex)).right_inv hyT
      change T (extChartAt (I e) (C.centres (P i).chartIndex) p) ∈
        domain e C (P i) at hdom
      rw [hright, T.apply_symm_apply] at hdom
      exact hxD hdom
    have hR : R.cutoff i =ᶠ[𝓝 p] fun _ ↦ 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hpR
    have hmap : Tendsto
        (fun q ↦ (extChartAt (I e) (C.centres (P i).chartIndex)).symm (T.symm q))
        (𝓝 x) (𝓝 p) := by
      have hTend : Tendsto T.symm (nhds x) (nhds y) :=
        T.symm.continuous.continuousAt
      have hc : Tendsto
          (extChartAt (I e) (C.centres (P i).chartIndex)).symm
          (nhds y) (nhds p) := continuousAt_extChartAt_symm'' hyT
      exact hc.comp hTend
    filter_upwards [hR.comp_tendsto hmap] with q hq
    have hq0 : R.cutoff i
        ((extChartAt (I e) (C.centres (P i).chartIndex)).symm (T.symm q)) = 0 := by
      simpa only [Function.comp_apply] using hq
    change (P i).cutoff (T.symm q) ^ 2 * R.cutoff i
      ((extChartAt (I e) (C.centres (P i).chartIndex)).symm (T.symm q)) = 0
    rw [hq0, mul_zero]
  · have hP0 : (P i).cutoff =ᶠ[𝓝 y] fun _ ↦ 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hP
    have hT := hP0.comp_tendsto T.symm.continuous.continuousAt
    filter_upwards [hT] with q hq
    have hq0 : (P i).cutoff (T.symm q) = 0 := by
      simpa only [Function.comp_apply] using hq
    change (P i).cutoff (T.symm q) ^ 2 * R.cutoff i
      ((extChartAt (I e) (C.centres (P i).chartIndex)).symm (T.symm q)) = 0
    rw [hq0]
    norm_num

/-- The first coordinate derivatives already vanish off the unit-cutoff
domain on the closed half-plane, including its boundary. -/
theorem localPoisson_firstDerivative_zero_of_not_mem_domain
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    {x : CoordinatePlane} (hxU : x ∈ upperHalfPlane)
    (hxD : x ∉ domain e C (P i)) :
    ∀ j, withinPartial
        (scalar e C (P i)
          (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) j x = 0 := by
  let m := coordinatePlateauMultiplier e C P Q R i
  let q := scaledPlateauProduct m scale
    (FinitePoissonClassicalJet.unscaledFinitePoisson ha g N i)
  have hm := coordinatePlateauMultiplier_eventuallyEq_zero_of_not_mem_domain
    e C P Q R i hxU hxD
  have hq : q =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hm] with y hy
    simp only [q, scaledPlateauProduct, m, hy, zero_mul]
  have hj := withinJet_scalar_surfacePlateauLocalPoisson
    e C P Q R ha scale g N i hxU
  intro j
  change (withinJet
    (scalar e C (P i)
      (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) x).first j = 0
  rw [hj]
  change withinPartial q j x = 0
  simp [withinPartial, hq.fderivWithin_eq_of_nhds]

/-- Both coordinate derivative levels of a local plateau Poisson scalar
vanish off the unit-cutoff domain at interior half-plane points. -/
theorem localPoisson_derivatives_zero_of_not_mem_domain
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    {x : CoordinatePlane} (hxU : x ∈ upperHalfPlane)
    (hxD : x ∉ domain e C (P i)) :
    (∀ j, withinPartial
        (scalar e C (P i)
          (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) j x = 0) ∧
      ∀ j k, withinPartial (withinPartial
        (scalar e C (P i)
          (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) j) k x = 0 := by
  let m := coordinatePlateauMultiplier e C P Q R i
  let q := scaledPlateauProduct m scale
    (FinitePoissonClassicalJet.unscaledFinitePoisson ha g N i)
  have hm := coordinatePlateauMultiplier_eventuallyEq_zero_of_not_mem_domain
    e C P Q R i hxU hxD
  have hq : q =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hm] with y hy
    simp only [q, scaledPlateauProduct, m, hy, zero_mul]
  have hj := withinJet_scalar_surfacePlateauLocalPoisson
    e C P Q R ha scale g N i hxU
  have hfirst (j : Fin 2) :
      withinPartial q j x = 0 := by
    simp [withinPartial, hq.fderivWithin_eq_of_nhds]
  have hfirstGerm (j : Fin 2) :
      (fun y ↦ withinPartial q j y) =ᶠ[𝓝[upperHalfPlane] x]
        fun _ ↦ 0 := by
    have hqW : q =ᶠ[𝓝[upperHalfPlane] x] fun _ ↦ 0 :=
      hq.filter_mono inf_le_left
    have hqF := hqW.fderivWithin (𝕜 := ℝ)
    filter_upwards [hqF] with y hy
    have hy0 : fderivWithin ℝ q upperHalfPlane y =
        (0 : CoordinatePlane →L[ℝ] ℝ) := by
      rw [hy]
      simp
    change fderivWithin ℝ q upperHalfPlane y (coordinateAxis j) = 0
    rw [hy0]
    exact zero_apply _
  have hsecond (j k : Fin 2) :
      withinPartial (withinPartial q j) k x = 0 := by
    change fderivWithin ℝ (withinPartial q j) upperHalfPlane x
      (coordinateAxis k) = 0
    rw [(hfirstGerm j).fderivWithin_eq_of_mem hxU]
    simp
  have hj' :
      withinJet
          (scalar e C (P i)
            (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) x =
        withinJet q x := by
    simpa only [q, m] using hj
  constructor
  · intro j
    change (withinJet
      (scalar e C (P i)
        (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) x).first j = 0
    rw [hj']
    exact hfirst j
  · intro j k
    change (withinJet
      (scalar e C (P i)
        (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) x).second j k = 0
    rw [hj']
    exact hsecond j k

/-- On the unit-cutoff domain, the localized scalar is the literal physical
value at the centered inverse-chart point, with no support assumption. -/
theorem scalar_eq_physical_of_mem_domain
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (v : M → ℝ) {x : CoordinatePlane}
    (hxT : x ∈ planeTarget e P.modelPoint (C.centres P.chartIndex))
    (hxD : x ∈ domain e C P) :
    scalar e C P v x =
      v (point e P.modelPoint (C.centres P.chartIndex) x) := by
  change P.cutoff
      ((affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm x) *
      v ((extChartAt (I e) (C.centres P.chartIndex)).symm
        ((affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm x)) = _
  rw [show P.cutoff
      ((affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm x) = 1 from
    ((mem_domain_iff e C P).mp hxD).self_of_nhds, one_mul,
    point_eq_inverse e P.modelPoint (C.centres P.chartIndex) hxT]

section Riemannian

variable [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)]

/-- The coordinate energy of one local Poisson field against an arbitrary
global physical test is the genuine Riemannian gradient pairing throughout
the chart target.  On the core domain this is coordinate invariance; on its
complement the Poisson derivative and physical gradient both vanish. -/
theorem localPoisson_coordinateEnergy_eq_physical
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    {v : M → ℝ} (hv : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 v)
    {x : CoordinatePlane}
    (hxT : x ∈ planeTarget e (P i).modelPoint (C.centres (P i).chartIndex))
    (hxU : x ∈ openUpperHalfPlane) :
    (∑ j, ∑ k, coefficient e C (P i) j k x *
        withinPartial (scalar e C (P i)
          (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) k x *
        withinPartial (scalar e C (P i) v) j x) =
      RiemannianChartArea.area (I e) (b e) (C.centres (P i).chartIndex)
          (point e (P i).modelPoint (C.centres (P i).chartIndex) x) *
        inner ℝ
          (ContGrad.grad (I e)
            (surfacePlateauLocalPoisson e C P Q R ha scale g N i)
            (point e (P i).modelPoint (C.centres (P i).chartIndex) x))
          (ContGrad.grad (I e) v
            (point e (P i).modelPoint (C.centres (P i).chartIndex) x)) := by
  have hxInv := inverse_mem_target e (P i).modelPoint
    (C.centres (P i).chartIndex) hxT
  have hp : (extChartAt (I e) (C.centres (P i).chartIndex)).symm
      ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)).symm x) ∈
      (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source := by
    simpa only [extChartAt_source] using
      (extChartAt (I e) (C.centres (P i).chartIndex)).map_target hxInv
  by_cases hxD : x ∈ domain e C (P i)
  · exact energy_eq_at e C (P i)
      (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i)
      (scalar e C (P i) v) hxD hxU
      (fun j ↦ by
        rw [withinFirst_scalar_eq_chart e C (P i) hv hxD hxU]
        rw [ClassicalWeakChartDerivative.fderiv_chartRep_reading (I e)
          (C.centres (P i).chartIndex) isOpen_univ
          (hv.contMDiffOn.of_le (by norm_num))
          (show (affine (coordinateFrame e)
              (-coordinateFrame e (P i).modelPoint)).symm x ∈
              ClassicalWeakChartDerivative.modelDomain (I e)
                (C.centres (P i).chartIndex) Set.univ from
            ⟨inverse_mem_chartU e C (P i) hxD hxU, mem_univ _⟩)]
        simp only [ChartDirectionalDerivative.D, ImmersionChartConormal.axis,
          chartFrame_eq_symmL (I e) hp]
        rfl)
  · have hder := localPoisson_derivatives_zero_of_not_mem_domain
      e C P Q R ha scale g N i (open_upper_subset hxU) hxD
    have hsupport : tsupport
        (surfacePlateauLocalPoisson e C P Q R ha scale g N i) ⊆ (P i).core :=
      (surfacePlateauLocalPoisson_support e C P Q R ha scale g N i).trans
        (P i).region_subset_core
    have hgrad := grad_zero_of_not_mem_domain e C (P i) hsupport hxT hxD
    simp_rw [hder.1]
    simp [hgrad]

/-- The coordinate divergence bulk of one local Poisson field, paired with
an arbitrary global test value, is the physical Laplacian pairing throughout
the genuine chart target. -/
theorem localPoisson_coordinateBulk_eq_physical
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    (v : M → ℝ) {x : CoordinatePlane}
    (hxT : x ∈ planeTarget e (P i).modelPoint (C.centres (P i).chartIndex))
    (hxU : x ∈ openUpperHalfPlane) :
    (∑ j, ∑ k,
        (coefficient e C (P i) j k x *
            withinPartial (withinPartial (scalar e C (P i)
              (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) k) j x +
          withinPartial (coefficient e C (P i) j k) j x *
            withinPartial (scalar e C (P i)
              (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) k x)) *
        scalar e C (P i) v x =
      (RiemannianChartArea.area (I e) (b e) (C.centres (P i).chartIndex)
          (point e (P i).modelPoint (C.centres (P i).chartIndex) x) *
        RiemannianSmoothChartFlux.laplacianField (I e)
          (surfacePlateauLocalPoisson e C P Q R ha scale g N i)
          (point e (P i).modelPoint (C.centres (P i).chartIndex) x)) *
        v (point e (P i).modelPoint (C.centres (P i).chartIndex) x) := by
  let u := surfacePlateauLocalPoisson e C P Q R ha scale g N i
  by_cases hxD : x ∈ domain e C (P i)
  · rw [bulk_eq_area_mul_laplacian e C (P i)
      (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i) hxD hxU,
      scalar_eq_physical_of_mem_domain e C (P i) v hxT hxD,
      point_eq_inverse e (P i).modelPoint (C.centres (P i).chartIndex) hxT]
  · have hder := localPoisson_derivatives_zero_of_not_mem_domain
      e C P Q R ha scale g N i (open_upper_subset hxU) hxD
    have hsupport : tsupport u ⊆ (P i).core :=
      (surfacePlateauLocalPoisson_support e C P Q R ha scale g N i).trans
        (P i).region_subset_core
    have hnot : point e (P i).modelPoint (C.centres (P i).chartIndex) x ∉
        tsupport u := by
      intro hpS
      have hread := reading_mem_domain e C (P i) (hsupport hpS)
      rw [point_eq_inverse e (P i).modelPoint (C.centres (P i).chartIndex) hxT,
        (extChartAt (I e) (C.centres (P i).chartIndex)).right_inv
          (inverse_mem_target e (P i).modelPoint
            (C.centres (P i).chartIndex) hxT),
        Homeomorph.apply_symm_apply] at hread
      exact hxD hread
    have hlap :=
      FullChartIntrinsicFinitePoissonGreen.laplacianField_eq_zero_of_notMem_tsupport
        e (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i) hnot
    simp_rw [hder.1, hder.2]
    simp [hlap]

/-- The physical energy and Laplacian pairings of one local plateau Poisson
field with an arbitrary global `C²` test are integrable on its construction
chart.  Compactness comes from chart localization of both coordinate
readings; no support hypothesis is imposed on the physical test. -/
theorem localPoisson_physical_pairings_integrable
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    {v : M → ℝ} (hv : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 v) :
    Integrable (fun p ↦ inner ℝ
        (ContGrad.grad (I e)
          (surfacePlateauLocalPoisson e C P Q R ha scale g N i) p)
        (ContGrad.grad (I e) v p))
      ((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
        (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source) ∧
    Integrable (fun p ↦ RiemannianSmoothChartFlux.laplacianField (I e)
        (surfacePlateauLocalPoisson e C P Q R ha scale g N i) p * v p)
      ((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
        (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source) := by
  let u := surfacePlateauLocalPoisson e C P Q R ha scale g N i
  let φ := scalar e C (P i) v
  let G := HalfSpaceBoundaryLimits.toUpperGreenW22Data
    (HalfSpaceWithinApprox.interiorApprox
      (contDiffOn_scalar e C (P i)
        (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i))
      (hasCompactSupport_scalar e C (P i) u))
  have hi := HalfSpaceC1FluxGreen.flux_pairings G
    (contDiffOn_coefficient e C (P i))
    ((contDiffOn_scalar e C (P i) hv).of_le (by norm_num))
    (hasCompactSupport_scalar e C (P i) v)
  let D := planeTarget e (P i).modelPoint (C.centres (P i).chartIndex)
  have hDU : D ⊆ upperHalfPlane := planeTarget_subset_upper e C (P i)
  have hup : ∀ᵐ x ∂(volume.restrict upperHalfPlane),
      x ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  have hupD : ∀ᵐ x ∂(volume.restrict D), x ∈ openUpperHalfPlane :=
    hup.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
  have henergyCoord : Integrable (fun x ↦ ∑ j, ∑ k,
      coefficient e C (P i) j k x *
        withinPartial (scalar e C (P i) u) k x * withinPartial φ j x)
      (volume.restrict upperHalfPlane) := by
    simpa only [G, HalfSpaceBoundaryLimits.toUpperGreenW22Data,
      HalfSpaceWithinApprox.interiorApprox, u, φ] using hi.1
  let eg : M → ℝ := fun p ↦
    inner ℝ (ContGrad.grad (I e) u p) (ContGrad.grad (I e) v p)
  have henergyAE : (fun x ↦ ∑ j, ∑ k,
      coefficient e C (P i) j k x *
        withinPartial (scalar e C (P i) u) k x * withinPartial φ j x) =ᵐ[
        volume.restrict D]
      (fun x ↦ RiemannianChartArea.area (I e) (b e)
        (C.centres (P i).chartIndex)
          (point e (P i).modelPoint (C.centres (P i).chartIndex) x) *
        eg (point e (P i).modelPoint (C.centres (P i).chartIndex) x)) := by
    filter_upwards [ae_restrict_mem
      (measurableSet_planeTarget e (P i).modelPoint
        (C.centres (P i).chartIndex)), hupD] with x hxT hxU
    simpa only [u, φ, eg] using
      (localPoisson_coordinateEnergy_eq_physical
        e C P Q R ha scale g N i hv hxT hxU)
  have henergyArea : Integrable
      (fun x ↦ eg (point e (P i).modelPoint
        (C.centres (P i).chartIndex) x))
      (RiemannianCenteredAreaMeasure.areaMeasure e (P i).modelPoint
        (C.centres (P i).chartIndex)) := by
    apply (RiemannianCenteredAreaIntegration.integrable_area_iff e
      (P i).modelPoint (C.centres (P i).chartIndex) _).mpr
    exact (henergyCoord.mono_measure
      (Measure.restrict_mono hDU le_rfl)).congr henergyAE
  have henergyPhysical :=
    (integrable_riemannian_basisHaar_iff e (P i).modelPoint
      (C.centres (P i).chartIndex) eg).mpr henergyArea
  have hbulkCoord : Integrable (fun x ↦ (∑ j, ∑ k,
      (coefficient e C (P i) j k x *
          withinPartial (withinPartial (scalar e C (P i) u) k) j x +
        withinPartial (coefficient e C (P i) j k) j x *
          withinPartial (scalar e C (P i) u) k x)) * φ x)
      (volume.restrict upperHalfPlane) := by
    simpa only [G, HalfSpaceBoundaryLimits.toUpperGreenW22Data,
      HalfSpaceWithinApprox.interiorApprox, u, φ, Finset.sum_mul] using hi.2.1
  let lg : M → ℝ := fun p ↦
    RiemannianSmoothChartFlux.laplacianField (I e) u p * v p
  have hbulkAE : (fun x ↦ (∑ j, ∑ k,
      (coefficient e C (P i) j k x *
          withinPartial (withinPartial (scalar e C (P i) u) k) j x +
        withinPartial (coefficient e C (P i) j k) j x *
          withinPartial (scalar e C (P i) u) k x)) * φ x) =ᵐ[
        volume.restrict D]
      (fun x ↦ RiemannianChartArea.area (I e) (b e)
        (C.centres (P i).chartIndex)
          (point e (P i).modelPoint (C.centres (P i).chartIndex) x) *
        lg (point e (P i).modelPoint (C.centres (P i).chartIndex) x)) := by
    filter_upwards [ae_restrict_mem
      (measurableSet_planeTarget e (P i).modelPoint
        (C.centres (P i).chartIndex)), hupD] with x hxT hxU
    simpa only [u, φ, lg, mul_assoc] using
      (localPoisson_coordinateBulk_eq_physical
        e C P Q R ha scale g N i v hxT hxU)
  have hbulkArea : Integrable
      (fun x ↦ lg (point e (P i).modelPoint
        (C.centres (P i).chartIndex) x))
      (RiemannianCenteredAreaMeasure.areaMeasure e (P i).modelPoint
        (C.centres (P i).chartIndex)) := by
    apply (RiemannianCenteredAreaIntegration.integrable_area_iff e
      (P i).modelPoint (C.centres (P i).chartIndex) _).mpr
    exact (hbulkCoord.mono_measure
      (Measure.restrict_mono hDU le_rfl)).congr hbulkAE
  exact ⟨henergyPhysical,
    (integrable_riemannian_basisHaar_iff e (P i).modelPoint
      (C.centres (P i).chartIndex) lg).mpr hbulkArea⟩

/-- Integral form of the local energy transport.  No support condition is
imposed on the global physical test: compact support of the Poisson factor
alone removes the complement of the construction chart. -/
theorem integral_localPoisson_coordinateEnergy_eq_physical
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    {v : M → ℝ} (hv : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 v) :
    (∫ x, ∑ j, ∑ k, coefficient e C (P i) j k x *
        withinPartial (scalar e C (P i)
          (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) k x *
        withinPartial (scalar e C (P i) v) j x
      ∂(volume.restrict upperHalfPlane)) =
      ∫ p, inner ℝ
          (ContGrad.grad (I e)
            (surfacePlateauLocalPoisson e C P Q R ha scale g N i) p)
          (ContGrad.grad (I e) v p)
        ∂((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
          (chartAt (EuclideanHalfSpace 2)
            (C.centres (P i).chartIndex)).source) := by
  let u := surfacePlateauLocalPoisson e C P Q R ha scale g N i
  let F : CoordinatePlane → ℝ := fun x ↦
    ∑ j, ∑ k, coefficient e C (P i) j k x *
      withinPartial (scalar e C (P i) u) k x *
      withinPartial (scalar e C (P i) v) j x
  let G : M → ℝ := fun p ↦
    inner ℝ (ContGrad.grad (I e) u p) (ContGrad.grad (I e) v p)
  let D := planeTarget e (P i).modelPoint (C.centres (P i).chartIndex)
  have hDU : D ⊆ upperHalfPlane := planeTarget_subset_upper e C (P i)
  have hphysical := integral_riemannian_basisHaar e (P i).modelPoint
    (C.centres (P i).chartIndex) G
  change (∫ x, F x ∂(volume.restrict upperHalfPlane)) = _
  calc
    _ = ∫ x in D, F x := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_upperHalfPlane hDU
      intro x hx
      have hxD : x ∉ domain e C (P i) := fun hd ↦
        hx.2 (core_upper_mem_target e C (P i) hd hx.1)
      have hz := localPoisson_firstDerivative_zero_of_not_mem_domain
        e C P Q R ha scale g N i hx.1 hxD
      simp only [F, u]
      simp_rw [hz]
      simp
    _ = ∫ x in D,
        RiemannianChartArea.area (I e) (b e) (C.centres (P i).chartIndex)
            (point e (P i).modelPoint (C.centres (P i).chartIndex) x) *
          G (point e (P i).modelPoint (C.centres (P i).chartIndex) x) := by
      have hup : ∀ᵐ x ∂(volume.restrict upperHalfPlane),
          x ∈ openUpperHalfPlane := by
        rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
        exact ae_restrict_mem measurableSet_openUpperHalfPlane
      have hupD : ∀ᵐ x ∂(volume.restrict D), x ∈ openUpperHalfPlane :=
        hup.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem
        (measurableSet_planeTarget e (P i).modelPoint
          (C.centres (P i).chartIndex)), hupD] with x hxT hxU
      simpa only [F, G, u] using
        (localPoisson_coordinateEnergy_eq_physical
          e C P Q R ha scale g N i hv hxT hxU)
    _ = _ := by
      simpa only [G, u] using hphysical.symm

/-- Integral form of the local bulk transport against an arbitrary global
physical test value. -/
theorem integral_localPoisson_coordinateBulk_eq_physical
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    (v : M → ℝ) :
    (∫ x, (∑ j, ∑ k,
        (coefficient e C (P i) j k x *
            withinPartial (withinPartial (scalar e C (P i)
              (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) k) j x +
          withinPartial (coefficient e C (P i) j k) j x *
            withinPartial (scalar e C (P i)
              (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) k x)) *
        scalar e C (P i) v x ∂(volume.restrict upperHalfPlane)) =
      ∫ p, RiemannianSmoothChartFlux.laplacianField (I e)
          (surfacePlateauLocalPoisson e C P Q R ha scale g N i) p * v p
        ∂((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
          (chartAt (EuclideanHalfSpace 2)
            (C.centres (P i).chartIndex)).source) := by
  let u := surfacePlateauLocalPoisson e C P Q R ha scale g N i
  let F : CoordinatePlane → ℝ := fun x ↦
    (∑ j, ∑ k,
      (coefficient e C (P i) j k x *
          withinPartial (withinPartial (scalar e C (P i) u) k) j x +
        withinPartial (coefficient e C (P i) j k) j x *
          withinPartial (scalar e C (P i) u) k x)) * scalar e C (P i) v x
  let G : M → ℝ := fun p ↦
    RiemannianSmoothChartFlux.laplacianField (I e) u p * v p
  let D := planeTarget e (P i).modelPoint (C.centres (P i).chartIndex)
  have hDU : D ⊆ upperHalfPlane := planeTarget_subset_upper e C (P i)
  have hphysical := integral_riemannian_basisHaar e (P i).modelPoint
    (C.centres (P i).chartIndex) G
  change (∫ x, F x ∂(volume.restrict upperHalfPlane)) = _
  calc
    _ = ∫ x in D, F x := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_upperHalfPlane hDU
      intro x hx
      have hxD : x ∉ domain e C (P i) := fun hd ↦
        hx.2 (core_upper_mem_target e C (P i) hd hx.1)
      have hz := localPoisson_derivatives_zero_of_not_mem_domain
        e C P Q R ha scale g N i hx.1 hxD
      simp only [F, u]
      simp_rw [hz.1, hz.2]
      simp
    _ = ∫ x in D,
        RiemannianChartArea.area (I e) (b e) (C.centres (P i).chartIndex)
            (point e (P i).modelPoint (C.centres (P i).chartIndex) x) *
          G (point e (P i).modelPoint (C.centres (P i).chartIndex) x) := by
      have hup : ∀ᵐ x ∂(volume.restrict upperHalfPlane),
          x ∈ openUpperHalfPlane := by
        rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
        exact ae_restrict_mem measurableSet_openUpperHalfPlane
      have hupD : ∀ᵐ x ∂(volume.restrict D), x ∈ openUpperHalfPlane :=
        hup.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem
        (measurableSet_planeTarget e (P i).modelPoint
          (C.centres (P i).chartIndex)), hupD] with x hxT hxU
      simpa only [F, G, u, mul_assoc] using
        (localPoisson_coordinateBulk_eq_physical
          e C P Q R ha scale g N i v hxT hxU)
    _ = _ := by
      simpa only [G, u] using hphysical.symm

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- The assembled finite conormal identity has genuinely physical interior
terms on every construction chart.  This is the last finite statement before
linearity identifies the two sums with the global finite Poisson scalar. -/
theorem exists_finiteConormal_chartPhysicalGreen_global
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ n : BoundaryL2 e C metric hboundary,
      (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
          finiteConormalReading e C P Q R a ha scale g N ∧
      ∀ {v : M → ℝ}, ContMDiff (I e) 𝓘(ℝ, ℝ) 2 v →
        HasCompactSupport v →
        Integrable (fun p ↦ (n : M → ℝ) p * v p)
          (boundaryMeasure e C metric hboundary) ∧
        (∑ i, ∫ p, inner ℝ
            (ContGrad.grad (I e)
              (surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i) p)
            (ContGrad.grad (I e) v p)
          ∂((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
            (chartAt (EuclideanHalfSpace 2)
              (C.centres (P i).chartIndex)).source)) =
          (∫ p, (n : M → ℝ) p * v p
            ∂boundaryMeasure e C metric hboundary) -
          ∑ i, ∫ p, RiemannianSmoothChartFlux.laplacianField (I e)
              (surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i) p * v p
            ∂((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
              (chartAt (EuclideanHalfSpace 2)
                (C.centres (P i).chartIndex)).source) := by
  intro instMetric instContinuous instContDiff
  obtain ⟨n, hnread, hn⟩ := exists_finiteConormal_coordinateGreen_global
    e metric C hboundary P Q R a ha scale g N
  refine ⟨n, hnread, ?_⟩
  intro v hv hvc
  have hc := hn hv hvc
  refine ⟨hc.1, ?_⟩
  calc
    _ = ∑ i, ∫ x, ∑ k, ∑ l,
        coefficient e C (P i) k l x *
          withinPartial (scalar e C (P i)
            (surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i)) l x *
          withinPartial (scalar e C (P i) v) k x
        ∂(volume.restrict upperHalfPlane) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_localPoisson_coordinateEnergy_eq_physical
        e C P Q R (ha i) scale g N i hv).symm
    _ = (∫ p, (n : M → ℝ) p * v p
          ∂boundaryMeasure e C metric hboundary) -
        ∑ i, ∫ x, ∑ k, ∑ l,
          (coefficient e C (P i) k l x *
              withinPartial (withinPartial (scalar e C (P i)
                (surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i)) l) k x +
            withinPartial (coefficient e C (P i) k l) k x *
              withinPartial (scalar e C (P i)
                (surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i)) l x) *
            scalar e C (P i) v x
          ∂(volume.restrict upperHalfPlane) := hc.2
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Finset.sum_mul] using
        (integral_localPoisson_coordinateBulk_eq_physical
          e C P Q R (ha i) scale g N i v)

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- The finite plateau Poisson scalar has one genuine global physical
conormal and satisfies Green's identity against every compactly supported
global `C²` test.  Both interior pairings are proved integrable before the
finite sums are moved through the Riemannian integral. -/
theorem exists_finiteConormal_physicalGreen_global
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ n : BoundaryL2 e C metric hboundary,
      (n : M → ℝ) =ᵐ[boundaryMeasure e C metric hboundary]
          finiteConormalReading e C P Q R a ha scale g N ∧
      ∀ {v : M → ℝ}, ContMDiff (I e) 𝓘(ℝ, ℝ) 2 v →
        HasCompactSupport v →
        Integrable (fun p ↦ (n : M → ℝ) p * v p)
          (boundaryMeasure e C metric hboundary) ∧
        Integrable (fun p ↦ inner ℝ
          (ContGrad.grad (I e)
            (finitePoissonScalar e C P Q R a ha scale g N) p)
          (ContGrad.grad (I e) v p))
          (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) ∧
        Integrable (fun p ↦ RiemannianSmoothChartFlux.laplacianField (I e)
            (finitePoissonScalar e C P Q R a ha scale g N) p * v p)
          (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) ∧
        (∫ p, inner ℝ
            (ContGrad.grad (I e)
              (finitePoissonScalar e C P Q R a ha scale g N) p)
            (ContGrad.grad (I e) v p)
          ∂(Pointwise.riemannianMeasure (I e) (b e).addHaar (b e))) =
          (∫ p, (n : M → ℝ) p * v p
            ∂boundaryMeasure e C metric hboundary) -
          ∫ p, RiemannianSmoothChartFlux.laplacianField (I e)
              (finitePoissonScalar e C P Q R a ha scale g N) p * v p
            ∂(Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) := by
  intro instMetric instContinuous instContDiff
  classical
  obtain ⟨n, hnread, hn⟩ := exists_finiteConormal_chartPhysicalGreen_global
    e metric C hboundary P Q R a ha scale g N
  refine ⟨n, hnread, ?_⟩
  intro v hv hvc
  have hc := hn hv hvc
  let dA : Measure M := Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)
  let u : Fin r → M → ℝ := fun i ↦
    surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i
  let en : Fin r → M → ℝ := fun i p ↦
    inner ℝ (ContGrad.grad (I e) (u i) p) (ContGrad.grad (I e) v p)
  let lp : Fin r → M → ℝ := fun i p ↦
    RiemannianSmoothChartFlux.laplacianField (I e) (u i) p * v p
  let source : Fin r → Set M := fun i ↦
    (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source
  have hu (i : Fin r) : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 (u i) := by
    exact surfacePlateauLocalPoisson_contMDiff e C P Q R (ha i) scale g N i
  have hsupport (i : Fin r) : tsupport (u i) ⊆ source i := by
    intro p hp
    have hpCore : p ∈ (P i).core :=
      (P i).region_subset_core
        (surfacePlateauLocalPoisson_support e C P Q R (ha i) scale g N i hp)
    simpa only [source, extChartAt_source] using (P i).core_subset_source hpCore
  have hsource (i : Fin r) : MeasurableSet (source i) := by
    exact (chartAt (EuclideanHalfSpace 2)
      (C.centres (P i).chartIndex)).open_source.measurableSet
  have hEnZero (i : Fin r) (p : M) (hp : p ∉ source i) : en i p = 0 := by
    have hnot : p ∉ tsupport (u i) := fun hs ↦ hp (hsupport i hs)
    simp only [en, ContGrad.grad_eq_zero_of_notMem_tsupport (I e) hnot,
      inner_zero_left]
  have hLpZero (i : Fin r) (p : M) (hp : p ∉ source i) : lp i p = 0 := by
    have hnot : p ∉ tsupport (u i) := fun hs ↦ hp (hsupport i hs)
    change RiemannianSmoothChartFlux.laplacianField (I e) (u i) p * v p = 0
    rw [show RiemannianSmoothChartFlux.laplacianField (I e) (u i) p = 0 from
      FullChartIntrinsicFinitePoissonGreen.laplacianField_eq_zero_of_notMem_tsupport
        e (hu i) hnot]
    simp
  have hlocal (i : Fin r) :=
    localPoisson_physical_pairings_integrable
      e C P Q R (ha i) scale g N i hv
  have hEnInt (i : Fin r) : Integrable (en i) dA := by
    have hs : IntegrableOn (en i) (source i) dA := by
      change Integrable (en i) (dA.restrict (source i))
      simpa only [en, u, source, dA] using (hlocal i).1
    have hc0 : IntegrableOn (en i) (source i)ᶜ dA := by
      apply integrableOn_zero.congr_fun
      · intro p hp
        exact (hEnZero i p hp).symm
      · exact (hsource i).compl
    have hall := hs.union hc0
    simpa only [union_compl_self, integrableOn_univ] using hall
  have hLpInt (i : Fin r) : Integrable (lp i) dA := by
    have hs : IntegrableOn (lp i) (source i) dA := by
      change Integrable (lp i) (dA.restrict (source i))
      simpa only [lp, u, source, dA] using (hlocal i).2
    have hc0 : IntegrableOn (lp i) (source i)ᶜ dA := by
      apply integrableOn_zero.congr_fun
      · intro p hp
        exact (hLpZero i p hp).symm
      · exact (hsource i).compl
    have hall := hs.union hc0
    simpa only [union_compl_self, integrableOn_univ] using hall
  have hchart : (∑ i, ∫ p, en i p ∂dA) =
      (∫ p, (n : M → ℝ) p * v p
        ∂boundaryMeasure e C metric hboundary) - ∑ i, ∫ p, lp i p ∂dA := by
    have hE (i : Fin r) : (∫ p in source i, en i p ∂dA) = ∫ p, en i p ∂dA :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (hEnZero i)
    have hL (i : Fin r) : (∫ p in source i, lp i p ∂dA) = ∫ p, lp i p ∂dA :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (hLpZero i)
    calc
      _ = ∑ i, ∫ p, inner ℝ
          (ContGrad.grad (I e)
            (surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i) p)
          (ContGrad.grad (I e) v p) ∂(dA.restrict (source i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [en, u] using (hE i).symm
      _ = (∫ p, (n : M → ℝ) p * v p
            ∂boundaryMeasure e C metric hboundary) -
          ∑ i, ∫ p, RiemannianSmoothChartFlux.laplacianField (I e)
              (surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i) p * v p
            ∂(dA.restrict (source i)) := by
        simpa only [dA, source] using hc.2
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simpa only [lp, u] using hL i
  have hgrad (p : M) :
      ContGrad.grad (I e) (finitePoissonScalar e C P Q R a ha scale g N) p =
        ∑ i, ContGrad.grad (I e) (u i) p := by
    unfold finitePoissonScalar
    simpa only [u] using
      (FullChartFinitePhysicalTests.grad_sum (I e) Finset.univ u
        (fun i ↦ (hu i).mdifferentiable (by norm_num)) p)
  have hlap (p : M) :
      RiemannianSmoothChartFlux.laplacianField (I e)
          (finitePoissonScalar e C P Q R a ha scale g N) p =
        ∑ i, RiemannianSmoothChartFlux.laplacianField (I e) (u i) p := by
    unfold finitePoissonScalar
    simpa only [u] using
      (RiemannianSmoothChartFlux.laplacianField_sum (I e) Finset.univ u hu p)
  have hEn : (fun p ↦ inner ℝ
      (ContGrad.grad (I e) (finitePoissonScalar e C P Q R a ha scale g N) p)
      (ContGrad.grad (I e) v p)) = fun p ↦ ∑ i, en i p := by
    funext p
    rw [hgrad p, sum_inner]
  have hLp : (fun p ↦ RiemannianSmoothChartFlux.laplacianField (I e)
      (finitePoissonScalar e C P Q R a ha scale g N) p * v p) =
      fun p ↦ ∑ i, lp i p := by
    funext p
    rw [hlap p, Finset.sum_mul]
  refine ⟨hc.1, ?_, ?_, ?_⟩
  · rw [hEn]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ hEnInt i)
  · rw [hLp]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ hLpInt i)
  · rw [hEn, integral_finsetSum Finset.univ (fun i _ ↦ hEnInt i)]
    rw [hLp, integral_finsetSum Finset.univ (fun i _ ↦ hLpInt i)]
    exact hchart

end Riemannian

end SteklovLean.RiemannianPoissonFiniteInteriorTransport

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.coordinatePlateauMultiplier_eventuallyEq_zero_of_not_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.coordinatePlateauMultiplier_eventuallyEq_zero_of_not_mem_domain

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.localPoisson_firstDerivative_zero_of_not_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.localPoisson_firstDerivative_zero_of_not_mem_domain

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.localPoisson_derivatives_zero_of_not_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.localPoisson_derivatives_zero_of_not_mem_domain

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.scalar_eq_physical_of_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.scalar_eq_physical_of_mem_domain

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.localPoisson_coordinateEnergy_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.localPoisson_coordinateEnergy_eq_physical

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.localPoisson_coordinateBulk_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.localPoisson_coordinateBulk_eq_physical

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.integral_localPoisson_coordinateEnergy_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.integral_localPoisson_coordinateEnergy_eq_physical

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.integral_localPoisson_coordinateBulk_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.integral_localPoisson_coordinateBulk_eq_physical

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.exists_finiteConormal_chartPhysicalGreen_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.exists_finiteConormal_chartPhysicalGreen_global

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.localPoisson_physical_pairings_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.localPoisson_physical_pairings_integrable

/-- info: 'SteklovLean.RiemannianPoissonFiniteInteriorTransport.exists_finiteConormal_physicalGreen_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteInteriorTransport.exists_finiteConormal_physicalGreen_global
