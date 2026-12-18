module

public import SteklovLean.RiemannianFixedZeroTracePoissonGreen
public import SteklovLean.RiemannianBoundaryFlux
public import SteklovLean.FullChartCoreBoundaryPair
public import SteklovLean.FullChartCorePhysicalTest
public import SteklovLean.RiemannianPhysicalTestFlux

@[expose] public section

/-!
# Boundary flux density of a retained Poisson conormal

The signed normal row in the coordinate Green formula is exactly the
intrinsic unit-conormal reading multiplied by the physical boundary length
density.  The coefficient cutoff disappears on the retained plateau.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonConormalDensity

open FullChartAffineWeakJet FullChartBoundaryParameter AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open RiemannianChartFlux RiemannianChartConormal
open RiemannianFixedZeroTraceConormal
open RiemannianFixedZeroTracePoissonGreen
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartCoreDomain FullChartBoundaryBuffer
open RiemannianBoundaryLengthMeasure
open FullChartCorePhysicalTest
open FullChartCenteredAreaMeasure FullChartCoreAreaPair
open RiemannianChartArea
open RiemannianPhysicalTestFlux
open InvariantFieldChartLimits

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
abbrev b (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) := halfSpaceBasis e
local notation "T" z => affine (coordinateFrame e) (-coordinateFrame e z)

/-- Pointwise identification of the boundary term retained by local Green
with intrinsic length density times the actual unit-conormal reading. -/
theorem flux_eq_density_reading
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    {c : M} {z : E} {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        PoissonGreenConormalData e c z S ρ G v J z₀ s)
    {t : ℝ} (ht : t ∈ parameterDomain e z c)
    (htU : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        boundaryPoint t ∈ D.U) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    Eq (-(∑ j, (D.a (boundaryPoint t) * fluxCoeff (I e) (b e) c 0 j
        ((extChartAt (I e) c).symm ((T z).symm (boundaryPoint t)))) *
        D.Q.firstTrace j t))
      (RiemannianBoundaryLength.density e g z c t * (reading e c z D.Q t)) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only at D htU ⊢
  have hp : (extChartAt (I e) c).symm ((T z).symm (boundaryPoint t)) =
      physicalPoint e z c t := by
    rw [← linePoint_eq_inverse_affine]
    rfl
  rw [D.a_one _ htU]
  simp only [one_mul]
  rw [hp, RiemannianBoundaryFlux.density_eq_gram e g z c ht]
  simp only [reading, Finset.mul_sum]
  simp_rw [← mul_assoc, length_mul_conormalCoeff (I e) (b e) c
    (physicalPoint e z c t) (physicalPoint_mem_source e z c ht)]
  simp only [neg_mul, Finset.sum_neg_distrib]

/-- The full normal-row integral in local Green is exactly the intrinsic
length integral of the true conormal reading.  Compact support of the test
inside the patch domain removes every contribution outside the geometric
buffer. -/
theorem integral_flux_eq_length_reading
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C)
    {S₀ : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
          S₀ ρ G v J z₀ s)
    (hinside : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        ∀ y, y ∈ P.buffer →
          (T P.modelPoint) y ∈ D.U)
    {φ : CoordinatePlane → ℝ} (hφD : tsupport φ ⊆ domain e C P) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let c := C.centres P.chartIndex
    let z := P.modelPoint
    let S := boundaryParameters e z P.buffer
    Eq
      (∫ t, (-(∑ j, (D.a (boundaryPoint t) * fluxCoeff (I e) (b e) c 0 j
          ((extChartAt (I e) c).symm ((T z).symm (boundaryPoint t)))) *
          D.Q.firstTrace j t)) * φ (boundaryPoint t))
      (∫ t, reading e c z D.Q t * φ (boundaryPoint t)
        ∂lengthMeasure e z c g S) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only at D hinside ⊢
  let c := C.centres P.chartIndex
  let z := P.modelPoint
  let S := boundaryParameters e z P.buffer
  have hS : IsCompact S := isCompact_boundaryParameters e z P.compact_buffer
  have hSD : S ⊆ parameterDomain e z c :=
    boundaryParameters_subset_domain e z c P.buffer_subset_target
  have htest_zero (t : ℝ) (ht : t ∉ S) : φ (boundaryPoint t) = 0 := by
    by_contra hn
    have hd := hφD (subset_tsupport φ (mem_support.mpr hn))
    have hU : boundaryPoint t ∈ upperHalfPlane := by
      change 0 ≤ boundaryPoint t 0
      simp [boundaryPoint]
    have hb := inverse_mem_buffer e C P hd hU
    apply ht
    change linePoint e z t ∈ P.buffer
    rw [linePoint_eq_inverse_affine]
    exact hb
  have hzero (t : ℝ) (ht : t ∉ S) :
      (-(∑ j, (D.a (boundaryPoint t) * fluxCoeff (I e) (b e) c 0 j
        ((extChartAt (I e) c).symm ((T z).symm (boundaryPoint t)))) *
        D.Q.firstTrace j t)) * φ (boundaryPoint t) = 0 := by
    rw [htest_zero t ht, mul_zero]
  have hpoint (t : ℝ) (ht : t ∈ S) :
      (-(∑ j, (D.a (boundaryPoint t) * fluxCoeff (I e) (b e) c 0 j
        ((extChartAt (I e) c).symm ((T z).symm (boundaryPoint t)))) *
        D.Q.firstTrace j t)) * φ (boundaryPoint t) =
      RiemannianBoundaryLength.density e g z c t *
        (reading e c z D.Q t * φ (boundaryPoint t)) := by
    have htU : boundaryPoint t ∈ D.U := by
      have hy := hinside (linePoint e z t) ht
      rw [linePoint_eq_inverse_affine, Homeomorph.apply_symm_apply] at hy
      exact hy
    rw [flux_eq_density_reading e g D (hSD ht) htU]
    ring
  have hρ : AEMeasurable
      (fun t ↦ ENNReal.ofReal (RiemannianBoundaryLength.density e g z c t))
      (volume.restrict S) :=
    (show ContinuousOn
        (fun t ↦ ENNReal.ofReal (RiemannianBoundaryLength.density e g z c t)) S from
      fun _ ht ↦ (ENNReal.continuous_ofReal.continuousAt.comp
        (RiemannianBoundaryLength.contDiffAt_density e g z c
          P.modelPoint_mem_frontier (hSD ht)).continuousAt).continuousWithinAt).aemeasurable
      hS.measurableSet
  have hfin : ∀ᵐ t ∂(volume.restrict S),
      ENNReal.ofReal (RiemannianBoundaryLength.density e g z c t) < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  dsimp only [c, z, S] at hzero hpoint hρ hfin hS hSD
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    lengthMeasure, integral_withDensity_eq_integral_toReal_smul₀ hρ hfin]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hS.measurableSet] with t ht
  rw [ENNReal.toReal_ofReal
    (RiemannianBoundaryLength.density_pos e g z c (hSD ht)).le]
  simpa only [smul_eq_mul] using hpoint t ht

/-- The physical core of a retained patch lies in the open plateau on which
the local Poisson Green packet reads the actual weak gradient. -/
theorem coreCoordinates_subset_U
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C)
    {S₀ : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
          S₀ ρ G v J z₀ s)
    (hinside : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        ∀ y, y ∈ P.buffer → (T P.modelPoint) y ∈ D.U) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    coreCoordinates e C P ⊆ D.U := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only at D hinside ⊢
  rintro x ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact hinside (extChartAt (I e) (C.centres P.chartIndex) q)
    (P.model_image_core_subset_buffer ⟨q, hq, rfl⟩)

/-- On a coordinate test supported in the retained Green plateau, the
localized Poisson energy is exactly the physical covector-gradient pairing
on the chart source.  Both coefficient cutoffs disappear on the test germ. -/
theorem integral_energy_eq_physical
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C)
    {S₀ : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
          S₀ ρ G v J z₀ s)
    {f : M → ℝ} (hfS : tsupport f ⊆ P.core)
    {φ : CoordinatePlane → ℝ} (hφD : tsupport φ ⊆ domain e C P)
    (hφU : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        tsupport φ ⊆ D.U)
    (hφd : ∀ y ∈ planeTarget e P.modelPoint (C.centres P.chartIndex),
      ∀ i : Fin 2, withinPartial φ i y =
        ChartDirectionalDerivative.D (I e) (b e) (C.centres P.chartIndex) i f
          ((extChartAt (I e) (C.centres P.chartIndex)).symm
            ((T P.modelPoint).symm y))) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
    let A := fun i j x ↦ D.a x * fluxCoeff (I e) (b e)
      (C.centres P.chartIndex) i j
      ((extChartAt (I e) (C.centres P.chartIndex)).symm
        ((T P.modelPoint).symm x))
    (∫ x, ∑ i, ∑ j, A i j x * q j x * withinPartial φ i x
      ∂volume.restrict upperHalfPlane) =
      ∫ p, G p (ContGrad.grad (I e) f p)
        ∂((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
          (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only at D hφU ⊢
  let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
  let A := fun i j x ↦ D.a x * fluxCoeff (I e) (b e)
    (C.centres P.chartIndex) i j
    ((extChartAt (I e) (C.centres P.chartIndex)).symm
      ((T P.modelPoint).symm x))
  have heq : (fun x ↦ ∑ i, ∑ j, A i j x * q j x * withinPartial φ i x) =ᵐ[
      volume.restrict upperHalfPlane]
      (fun x ↦ ∑ i, ∑ j, fluxCoeff (I e) (b e) (C.centres P.chartIndex) i j
        ((extChartAt (I e) (C.centres P.chartIndex)).symm
          ((T P.modelPoint).symm x)) *
        gradientFieldChartReading (I e) (b e) (C.centres P.chartIndex) G j
          ((T P.modelPoint).symm x) * withinPartial φ i x) := by
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    by_cases hxU : x ∈ D.U
    · simp only [A, q, D.a_one x hxU, one_mul,
        D.first_reading x ⟨hxU, hx⟩]
    · have hn : x ∉ tsupport φ := fun ht ↦ hxU (hφU ht)
      have hz : φ =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hn
      have hp (i : Fin 2) : withinPartial φ i x = 0 := by
        simp [withinPartial, hz.fderivWithin_eq_of_nhds]
      simp only [hp, mul_zero, Finset.sum_const_zero]
  rw [integral_congr_ae heq]
  exact RiemannianPhysicalTestFlux.integral_flux_eq_physical e C P G hfS hφD hφd

/-- The localized coordinate source in the retained Poisson formula is the
genuine physical source pairing on the chart source.  The coefficient
cutoff and the indicator of its support both disappear on the test support. -/
theorem integral_source_eq_physical
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C)
    {S₀ : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
          S₀ ρ G v J z₀ s)
    {f : M → ℝ} {φ : CoordinatePlane → ℝ}
    (hφD : tsupport φ ⊆ domain e C P)
    (hφU : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        tsupport φ ⊆ D.U)
    (hφeq : EqOn φ (FullChartPhysicalScalarPullback.read e P.modelPoint
      (C.centres P.chartIndex) f)
      (planeTarget e P.modelPoint (C.centres P.chartIndex))) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let K := tsupport D.a ∩ upperHalfPlane
    let rawSource := fun x ↦ area (I e) (b e) (C.centres P.chartIndex)
      ((extChartAt (I e) (C.centres P.chartIndex)).symm
        ((T P.modelPoint).symm x)) *
      (S₀.indicator ρ) ((extChartAt (I e) (C.centres P.chartIndex)).symm
        ((T P.modelPoint).symm x))
    let R := K.indicator (fun x ↦ D.a x * rawSource x)
    (∫ x, R x * φ x ∂volume.restrict upperHalfPlane) =
      ∫ p, (S₀.indicator ρ) p * f p
        ∂((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
          (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only at D hφU ⊢
  let K := tsupport D.a ∩ upperHalfPlane
  let rawSource := fun x ↦ area (I e) (b e) (C.centres P.chartIndex)
    ((extChartAt (I e) (C.centres P.chartIndex)).symm
      ((T P.modelPoint).symm x)) *
    (S₀.indicator ρ) ((extChartAt (I e) (C.centres P.chartIndex)).symm
      ((T P.modelPoint).symm x))
  let R := K.indicator (fun x ↦ D.a x * rawSource x)
  have hR : (fun x ↦ R x * φ x) =ᵐ[volume.restrict upperHalfPlane]
      (fun x ↦ rawSource x * φ x) := by
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    by_cases ht : x ∈ tsupport φ
    · have hxU := hφU ht
      have ha := D.a_one x hxU
      have hxK : x ∈ K := ⟨subset_tsupport D.a
        (Function.mem_support.mpr (by rw [ha]; norm_num)), hx⟩
      simp only [R, indicator_of_mem hxK, ha, one_mul]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport ht
      simp only [hz, mul_zero]
  rw [integral_congr_ae hR]
  let physical : M → ℝ := fun p ↦ (S₀.indicator ρ) p * f p
  have hphysical := RiemannianCenteredAreaIntegration.integral_riemannian_basisHaar
    e P.modelPoint (C.centres P.chartIndex) physical
  have hDU := planeTarget_subset_upper e C P
  calc
    (∫ x, rawSource x * φ x ∂volume.restrict upperHalfPlane) =
        ∫ x in planeTarget e P.modelPoint (C.centres P.chartIndex),
          rawSource x * φ x := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_upperHalfPlane hDU
      intro x hx
      rw [test_zero_off_target e C P hφD hx.1 hx.2, mul_zero]
    _ = ∫ x in planeTarget e P.modelPoint (C.centres P.chartIndex),
        area (I e) (b e) (C.centres P.chartIndex)
          (point e P.modelPoint (C.centres P.chartIndex) x) *
          physical (point e P.modelPoint (C.centres P.chartIndex) x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem
        (measurableSet_planeTarget e P.modelPoint (C.centres P.chartIndex))] with x hx
      rw [hφeq hx, point_eq_inverse e P.modelPoint (C.centres P.chartIndex) hx]
      dsimp only [rawSource, physical, FullChartPhysicalScalarPullback.read]
      ring
    _ = _ := hphysical.symm

/-- Every physical `C¹` test supported in a patch core has a coordinate
realization whose *entire ambient support* lies in the retained Green
plateau.  Thus `formula_c1` applies without an implicit extension outside
the physical half-plane. -/
theorem exists_supported_test_formula
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C)
    {S₀ : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
          S₀ ρ G v J z₀ s)
    (hinside : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        ∀ y, y ∈ P.buffer → (T P.modelPoint) y ∈ D.U)
    {f : M → ℝ} (hf : ContMDiff (I e) 𝓘(ℝ, ℝ) 1 f)
    (hfS : tsupport f ⊆ P.core) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ φ : CoordinatePlane → ℝ,
      ContDiffOn ℝ 1 φ upperHalfPlane ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ domain e C P ∩ D.U ∧
      EqOn φ (FullChartPhysicalScalarPullback.read e P.modelPoint
        (C.centres P.chartIndex) f)
        (planeTarget e P.modelPoint (C.centres P.chartIndex)) ∧
      (∀ y ∈ planeTarget e P.modelPoint (C.centres P.chartIndex), ∀ i : Fin 2,
        withinPartial φ i y = ChartDirectionalDerivative.D (I e) (b e)
          (C.centres P.chartIndex) i f
          ((extChartAt (I e) (C.centres P.chartIndex)).symm
            ((T P.modelPoint).symm y))) ∧
      (let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
       let K := tsupport D.a ∩ upperHalfPlane
       let A := fun i j x ↦ D.a x * fluxCoeff (I e) (b e)
         (C.centres P.chartIndex) i j
         ((extChartAt (I e) (C.centres P.chartIndex)).symm
           ((T P.modelPoint).symm x))
       let rawSource := fun x ↦ area (I e) (b e) (C.centres P.chartIndex)
         ((extChartAt (I e) (C.centres P.chartIndex)).symm
           ((T P.modelPoint).symm x)) *
         (S₀.indicator ρ) ((extChartAt (I e) (C.centres P.chartIndex)).symm
           ((T P.modelPoint).symm x))
       let R := K.indicator (fun x ↦ D.a x * rawSource x)
       (∫ x, ∑ i, ∑ j, A i j x * q j x * withinPartial φ i x
          ∂volume.restrict upperHalfPlane) =
         (∫ t, (-(∑ j, A 0 j (boundaryPoint t) * D.Q.firstTrace j t)) *
           φ (boundaryPoint t)) +
           ∫ x, R x * φ x ∂volume.restrict upperHalfPlane) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only at D hinside ⊢
  have hcore : coreCoordinates e C P ⊆ D.U :=
    coreCoordinates_subset_U e g C P D hinside
  obtain ⟨φ, hφ, hφc, hφDU, hφeq, hφd⟩ :=
    FullChartCorePhysicalTest.exists_test_in_open e C P D.U_open hcore hf hfS
  refine ⟨φ, hφ, hφc, hφDU, hφeq, hφd, ?_⟩
  exact D.formula_c1 e φ hφ hφc (hφDU.trans inter_subset_right)

/-- Local Green identity entirely in physical geometry for the retained
Poisson conormal.  The energy, source, and boundary terms now use the actual
Riemannian area and length measures and an actual physical `C¹` test. -/
theorem physical_green
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C)
    {S₀ : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
          S₀ ρ G v J z₀ s)
    (hinside : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        ∀ y, y ∈ P.buffer → (T P.modelPoint) y ∈ D.U)
    {f : M → ℝ} (hf : ContMDiff (I e) 𝓘(ℝ, ℝ) 1 f)
    (hfS : tsupport f ⊆ P.core) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    Integrable (fun p ↦ G p (ContGrad.grad (I e) f p))
      ((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
        (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source) ∧
    (∫ p, G p (ContGrad.grad (I e) f p)
      ∂((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
        (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source)) =
      (∫ t, reading e (C.centres P.chartIndex) P.modelPoint D.Q t *
        f (physicalPoint e P.modelPoint (C.centres P.chartIndex) t)
        ∂lengthMeasure e P.modelPoint (C.centres P.chartIndex) g
          (boundaryParameters e P.modelPoint P.buffer)) +
      ∫ p, (S₀.indicator ρ) p * f p
        ∂((Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict
          (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only at D hinside ⊢
  obtain ⟨φ, hφ, hφc, hφDU, hφeq, hφd, hgreen⟩ :=
    exists_supported_test_formula e g C P D hinside hf hfS
  let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
  let A := fun i j x ↦ D.a x * fluxCoeff (I e) (b e)
    (C.centres P.chartIndex) i j
    ((extChartAt (I e) (C.centres P.chartIndex)).symm
      ((T P.modelPoint).symm x))
  have hlocalized : Integrable
      (fun x ↦ ∑ i, ∑ j, A i j x * q j x * withinPartial φ i x)
      (volume.restrict upperHalfPlane) :=
    (HalfSpaceC1FluxGreen.flux_pairings D.Q D.coefficient_regular hφ hφc).1
  have hfluxEq : (fun x ↦ ∑ i, ∑ j,
      A i j x * q j x * withinPartial φ i x) =ᵐ[
        volume.restrict upperHalfPlane]
      (fun x ↦ ∑ i, ∑ j, fluxCoeff (I e) (b e)
        (C.centres P.chartIndex) i j
          ((extChartAt (I e) (C.centres P.chartIndex)).symm
            ((T P.modelPoint).symm x)) *
        gradientFieldChartReading (I e) (b e) (C.centres P.chartIndex) G j
          ((T P.modelPoint).symm x) * withinPartial φ i x) := by
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    by_cases hxU : x ∈ D.U
    · simp only [A, q, D.a_one x hxU, one_mul,
        D.first_reading x ⟨hxU, hx⟩]
    · have hn : x ∉ tsupport φ := fun ht ↦ hxU ((hφDU ht).2)
      have hz : φ =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hn
      have hp (i : Fin 2) : withinPartial φ i x = 0 := by
        simp [withinPartial, hz.fderivWithin_eq_of_nhds]
      simp only [hp, mul_zero, Finset.sum_const_zero]
  have hphysicalIntegrable := RiemannianPhysicalTestFlux.integrable_physical_of_flux
    e C P G hfS (hφDU.trans inter_subset_left) hφd (hlocalized.congr hfluxEq)
  have henergy := integral_energy_eq_physical e g C P D hfS
    (hφDU.trans inter_subset_left) (hφDU.trans inter_subset_right) hφd
  have hboundary := integral_flux_eq_length_reading e g C P D hinside
    (hφDU.trans inter_subset_left)
  have hsource := integral_source_eq_physical e g C P D
    (hφDU.trans inter_subset_left) (hφDU.trans inter_subset_right) hφeq
  let S := boundaryParameters e P.modelPoint P.buffer
  have hSc : IsCompact S :=
    isCompact_boundaryParameters e P.modelPoint P.compact_buffer
  have hSD : S ⊆ parameterDomain e P.modelPoint (C.centres P.chartIndex) :=
    boundaryParameters_subset_domain e P.modelPoint (C.centres P.chartIndex)
      P.buffer_subset_target
  have hmem : ∀ᵐ t ∂lengthMeasure e P.modelPoint (C.centres P.chartIndex) g S,
      t ∈ S :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem hSc.measurableSet)
  have hboundaryTest : (fun t ↦ reading e (C.centres P.chartIndex)
      P.modelPoint D.Q t * φ (boundaryPoint t)) =ᵐ[
        lengthMeasure e P.modelPoint (C.centres P.chartIndex) g S]
      (fun t ↦ reading e (C.centres P.chartIndex) P.modelPoint D.Q t *
        f (physicalPoint e P.modelPoint (C.centres P.chartIndex) t)) := by
    filter_upwards [hmem] with t ht
    have hy : boundaryPoint t ∈
        planeTarget e P.modelPoint (C.centres P.chartIndex) := by
      refine ⟨linePoint e P.modelPoint t, hSD ht, ?_⟩
      rw [linePoint_eq_inverse_affine, Homeomorph.apply_symm_apply]
    rw [hφeq hy]
    simp only [FullChartPhysicalScalarPullback.read, physicalPoint,
      linePoint_eq_inverse_affine]
  dsimp only at hgreen henergy hboundary hsource
  rw [henergy] at hgreen
  rw [hboundary] at hgreen
  rw [hsource] at hgreen
  rw [integral_congr_ae hboundaryTest] at hgreen
  exact ⟨hphysicalIntegrable, hgreen⟩

end SteklovLean.RiemannianPoissonConormalDensity

/-- info: 'SteklovLean.RiemannianPoissonConormalDensity.flux_eq_density_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonConormalDensity.flux_eq_density_reading

/-- info: 'SteklovLean.RiemannianPoissonConormalDensity.integral_flux_eq_length_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonConormalDensity.integral_flux_eq_length_reading

/-- info: 'SteklovLean.RiemannianPoissonConormalDensity.coreCoordinates_subset_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonConormalDensity.coreCoordinates_subset_U

/-- info: 'SteklovLean.RiemannianPoissonConormalDensity.integral_energy_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonConormalDensity.integral_energy_eq_physical

/-- info: 'SteklovLean.RiemannianPoissonConormalDensity.integral_source_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonConormalDensity.integral_source_eq_physical

/-- info: 'SteklovLean.RiemannianPoissonConormalDensity.exists_supported_test_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonConormalDensity.exists_supported_test_formula

/-- info: 'SteklovLean.RiemannianPoissonConormalDensity.physical_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonConormalDensity.physical_green
