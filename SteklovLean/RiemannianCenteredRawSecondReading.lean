module

public import SteklovLean.CenteredChartSecondDerivative
public import SteklovLean.SmoothCompactRiemannianHessianSupportNorm
public import SteklovLean.BoundaryInteriorAtlas

@[expose] public section

/-!
# Centered readings of intrinsic smooth raw second coefficients
-/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianCenteredRawSecondReading

open GenuineWeakW22 InvariantWeakW22
open SmoothCompactRiemannianHessianFields
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open FullChartPlateauJetMultiplier ClosableManifold
open FullChartSmoothBoundaryScalar
open HalfSpaceW22Extension
open FullChartBoundaryPartition FullChartH32PoissonPlateauPush
open FullChartH32PoissonApproximation FiniteCircleSobolevSynthesis
open HalfSpacePlateauJetMultiplier
open FinitePoissonPlateauCompactEnergy HalfSpaceWithinGreen
open FinitePoissonClassicalJet

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

omit [T2Space M]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)] in
/-- On the physical patch core, inserting the patch cutoff does not change
the complete centered classical two-jet. -/
theorem classicalJet_scalar_eq_chartRep_on_core
    (P : Patch (I e) C) (f : M → ℝ) {p : M} (hp : p ∈ P.core)
    (hpU : extChartAt (I e) (C.centres P.chartIndex) p ∈
      chartU (I e) (C.centres P.chartIndex)) :
    classicalJet
        (scalar e C P f)
        (AffineHaarWeakTransport.affine (coordinateFrame e)
          (-coordinateFrame e P.modelPoint)
          (extChartAt (I e) (C.centres P.chartIndex) p)) =
      classicalJet
        (chartRep (I e) (C.centres P.chartIndex) f ∘
          (AffineHaarWeakTransport.affine (coordinateFrame e)
            (-coordinateFrame e P.modelPoint)).symm)
        (AffineHaarWeakTransport.affine (coordinateFrame e)
          (-coordinateFrame e P.modelPoint)
          (extChartAt (I e) (C.centres P.chartIndex) p)) := by
  let T := AffineHaarWeakTransport.affine (coordinateFrame e)
    (-coordinateFrame e P.modelPoint)
  let x := T (extChartAt (I e) (C.centres P.chartIndex) p)
  let U := T.symm
  have hsrc := P.core_subset_source hp
  have hUx : U x = extChartAt (I e) (C.centres P.chartIndex) p := by
    exact T.symm_apply_apply _
  have hUt : Tendsto U (𝓝 x)
      (𝓝 (extChartAt (I e) (C.centres P.chartIndex) p)) := by
    rw [← hUx]
    exact U.continuous.continuousAt
  have hcut : (fun w ↦ P.cutoff (U w)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    (P.cutoff_one_on_core p hp).comp_tendsto hUt
  have hchartU : chartU (I e) (C.centres P.chartIndex) ∈
      𝓝 (extChartAt (I e) (C.centres P.chartIndex) p) :=
    (isOpen_chartU (I e) (C.centres P.chartIndex)).mem_nhds hpU
  have he : scalar e C P f =ᶠ[𝓝 x]
      (chartRep (I e) (C.centres P.chartIndex) f ∘ U) := by
    filter_upwards [hcut, hUt.eventually hchartU] with w hw hwU
    change P.cutoff (U w) * f ((extChartAt (I e)
      (C.centres P.chartIndex)).symm (U w)) = _
    rw [hw, one_mul]
    exact (ChartBridge.chartRep_eq_of_mem' (I e) (C.centres P.chartIndex) f hwU).symm
  apply PlaneScalarJet.ext
  · exact he.self_of_nhds
  · funext i
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (HalfSpaceW22SeamClosure.coordinateAxis i))
      he.fderiv_eq
  · funext i j
    have hfirst : (fun w ↦ fderiv ℝ (scalar e C P f) w
        (HalfSpaceW22SeamClosure.coordinateAxis i)) =ᶠ[𝓝 x]
        fun w ↦ fderiv ℝ (chartRep (I e) (C.centres P.chartIndex) f ∘ U) w
          (HalfSpaceW22SeamClosure.coordinateAxis i) := by
      filter_upwards [he.fderiv (𝕜 := ℝ)] with w hw
      rw [hw]
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦
      L (HalfSpaceW22SeamClosure.coordinateAxis j)) hfirst.fderiv_eq

/-- On the honest Euclidean part of a full chart, the smooth intrinsic raw
second coefficient is exactly the second slot after the affine centering
used by the boundary analysis. -/
theorem rawSecondChartReading_eq_centeredClassicalSecond
    (n : ℕ) (z : E) (f : M → ℝ)
    (hf : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 f)
    {y : E} (hy : y ∈ chartU (I e) (C.centres n)) (i j : Fin 2) :
    rawSecondChartReading (I e)
        (SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
          (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
          (intrinsicHessianField (I e) f)) n i j y =
      (classicalJet
        (chartRep (I e) (C.centres n) f ∘
          (AffineHaarWeakTransport.affine (coordinateFrame e)
            (-coordinateFrame e z)).symm)
        (AffineHaarWeakTransport.affine (coordinateFrame e)
          (-coordinateFrame e z) y)).second i j := by
  have htest : y ∈ WeakW22Atlas.testDomain (I e) (C.fullAtlas (I e)) n := by
    rwa [C.testDomain_fullAtlas (I e) n]
  rw [rawSecondChartReading_eq_classicalSecond (I e) (b e)
    (C.fullAtlas (I e)) hf n i j y htest]
  have hchart : ContDiffAt ℝ 2 (chartRep (I e) (C.centres n) f) y :=
    ClassicalWeakSecondChartDerivative.contDiffAt_chartRep
      (I e) (C.centres n) isOpen_univ hf.contMDiffOn ⟨hy, mem_univ _⟩
  exact CenteredChartSecondDerivative.classicalJet_second_comp_centeredAffine
    e z y (chartRep (I e) (C.centres n) f) hchart i j

/-- On the whole physical patch core, the intrinsic raw second chart reading
of one local plateau Poisson scalar is the controlled centered one-sided
second derivative. -/
theorem rawSecondChartReading_localPoisson_eq_withinSecond_of_core
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (k : Fin r)
    {y : E} (hy : y ∈ chartU (I e) (C.centres (P k).chartIndex))
    (hpCore : (extChartAt (I e) (C.centres (P k).chartIndex)).symm y ∈
      (P k).core)
    (i j : Fin 2) :
    let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
    let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
      (unscaledFinitePoisson ha g N k)
    rawSecondChartReading (I e)
        (SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
          (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
          (intrinsicHessianField (I e) f)) (P k).chartIndex i j y =
      withinPartial (withinPartial q i) j
        (AffineHaarWeakTransport.affine (coordinateFrame e)
          (-coordinateFrame e (P k).modelPoint) y) := by
  dsimp only
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
    (unscaledFinitePoisson ha g N k)
  let c := C.centres (P k).chartIndex
  let T := AffineHaarWeakTransport.affine (coordinateFrame e)
    (-coordinateFrame e (P k).modelPoint)
  let p := (extChartAt (I e) c).symm y
  let x := T y
  have htarget : y ∈ (extChartAt (I e) c).target := hy.1
  have hpSource : p ∈ (extChartAt (I e) c).source :=
    (extChartAt (I e) c).map_target htarget
  have hpy : extChartAt (I e) c p = y := (extChartAt (I e) c).right_inv htarget
  have hpU : extChartAt (I e) c p ∈ chartU (I e) c := by simpa only [hpy] using hy
  have hxOpen : x ∈ openUpperHalfPlane := by
    have himage := coordinateFrame_image_model_interior e (P k).modelPoint
      (coordinate_zero_of_model_boundary e (P k).modelPoint
        (P k).modelPoint_mem_frontier)
    rw [← himage]
    exact ⟨y, hy.2, rfl⟩
  have hraw := rawSecondChartReading_eq_centeredClassicalSecond
    e C (P k).chartIndex (P k).modelPoint f
      (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N k) hy i j
  have hcut := classicalJet_scalar_eq_chartRep_on_core e C (P k) f hpCore hpU
  have hpoisson := withinJet_scalar_surfacePlateauLocalPoisson
    e C P Q R ha scale g N k
      (show x ∈ upperHalfPlane from (show 0 ≤ x 0 from hxOpen.le))
  have hclass := withinJet_eq_classicalJet_of_pos
    (f := scalar e C (P k) f) hxOpen
  change _ = (withinJet q x).second i j
  rw [hraw]
  have hcut' : classicalJet (scalar e C (P k) f) x =
      classicalJet (chartRep (I e) c f ∘ T.symm) x := by
    simpa only [c, p, x, T, hpy] using hcut
  rw [← hpoisson, hclass, hcut']

/-- On the support of one local plateau Poisson scalar, its intrinsic raw
second chart reading is the controlled centered one-sided second derivative. -/
theorem rawSecondChartReading_localPoisson_eq_withinSecond
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (k : Fin r)
    {y : E} (hy : y ∈ chartU (I e) (C.centres (P k).chartIndex))
    (hys : (extChartAt (I e) (C.centres (P k).chartIndex)).symm y ∈
      tsupport (surfacePlateauLocalPoisson e C P Q R ha scale g N k))
    (i j : Fin 2) :
    let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
    let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
      (unscaledFinitePoisson ha g N k)
    rawSecondChartReading (I e)
        (SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
          (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
          (intrinsicHessianField (I e) f)) (P k).chartIndex i j y =
      withinPartial (withinPartial q i) j
        (AffineHaarWeakTransport.affine (coordinateFrame e)
          (-coordinateFrame e (P k).modelPoint) y) := by
  apply rawSecondChartReading_localPoisson_eq_withinSecond_of_core
    e C P Q R ha scale g N k hy
  exact (P k).region_subset_core
    (surfacePlateauLocalPoisson_support e C P Q R ha scale g N k hys)

#print axioms classicalJet_scalar_eq_chartRep_on_core
#print axioms rawSecondChartReading_eq_centeredClassicalSecond
#print axioms rawSecondChartReading_localPoisson_eq_withinSecond_of_core
#print axioms rawSecondChartReading_localPoisson_eq_withinSecond

end SteklovLean.RiemannianCenteredRawSecondReading
