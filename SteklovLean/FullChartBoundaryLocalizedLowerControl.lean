module

public import SteklovLean.FullChartBoundaryLocalizedPeetre

@[expose] public section

/-!
# Compact lower-order control for localized boundary Green carriers

The value slot of the genuine partition-localized boundary carrier is a
bounded image of the compact physical `W¹,²` restriction.  This removes the
remaining apparently free `standardValue` term from the boundary Peetre
right-hand side.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryLocalizedLowerControl

open ImmersionCoordinates BoundaryInteriorAtlas AffineHaarWeakTransport
open FullChartAffineWeakJet FullChartBoundaryLocalizationSystem
open FullChartBoundaryDensity FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartCompactBoundaryCompatibility
open FullChartBoundaryLocalizedOddExtension
open FullChartBoundaryNormalizedOddExtension
open FullChartBoundaryNormalizedOddL2Operator
open FullChartBoundaryFrozenNormalizer FullChartBoundaryNormalizedGreenTrace
open FullChartBoundaryJetSystem
open FullChartGlobalZeroTraceLocal
open FullChartBoundaryCompactCommutator FullChartCompactW12Readings
open InvariantWeakW22CompactW12Restriction HalfSpaceGreenMultiplier
open HalfSpaceTangentialGreenMultiplier
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceDirichletOddExtension
open WholePlaneWeakW22Elliptic WholePlaneWeakW22LinearTransport
open WholePlaneWeakW22NormalizedIdentityEstimate
open FullChartBoundaryH2Rellich
open LeviCompatibleWeakW22

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "A" => C.fullAtlas I

abbrev QSpace :=
  CompatibleQuadraticHilbert.Space I μ b F rho δ hE A

abbrev CW (P : Patch I C) :=
  CompactW12T I μ b rho δ hE A
    (chartRegion I C P.chartIndex P.compact_buffer P.buffer_subset_target)

/-- Multiplication by the genuine partition weight, followed by zero
extension, as a bounded operator on the compact physical `W¹,²` carrier. -/
def localizedCenteredValueOperator {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) (P i)) →L[ℝ]
      Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  (RestrictedL2ZeroExtension.zeroExtension volume
      ((P i).compact_buffer.image T.continuous).measurableSet).toContinuousLinearMap.comp
    ((WeakLocalMultiplier.compactMultiplier
      ((P i).compact_buffer.image T.continuous)
      (tangentialLift_contDiff (smooth_weight e C P Q i)).continuous.continuousOn).comp
      ((restrictToCenteredBuffer (C := C) e (P i)).comp
        (compactCenteredValueOperator e μ C rho δ hE hrho hpos (P i))))

/-- Add frozen normalization, odd continuation, and the standard-plane
identification to the compact localized value operator. -/
def standardLocalizedValueOperator {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) (P i)) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (normalizedOddL2PostOperator e C F (P i)).comp
    (localizedCenteredValueOperator e μ C rho δ hE hrho hpos P Q i)

/-- Each first slot of the partition-localized carrier, including the
Leibniz term from the derivative of the partition weight. -/
def localizedCenteredFirstOperator {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) (k : Fin 2) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) (P i)) →L[ℝ]
      Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let Kc := (P i).compact_buffer.image T.continuous
  (RestrictedL2ZeroExtension.zeroExtension volume Kc.measurableSet).toContinuousLinearMap.comp
    (((WeakLocalMultiplier.compactMultiplier Kc
      (tangentialLift_contDiff (smooth_weight e C P Q i)).continuous.continuousOn).comp
        ((restrictToCenteredBuffer (C := C) e (P i)).comp
          (compactCenteredFirstOperator e μ C rho δ hE hrho hpos (P i) k))) +
      ((WeakLocalMultiplier.compactMultiplier Kc
        (EuclideanClosable.contDiff_fderiv_apply
          (tangentialLift_contDiff (smooth_weight e C P Q i))
          (coordinateAxis k)).continuous.continuousOn).comp
        ((restrictToCenteredBuffer (C := C) e (P i)).comp
          (compactCenteredValueOperator e μ C rho δ hE hrho hpos (P i)))))

/-- With the identity first transport, the standard value is the original
whole-plane value read through the fixed identification of the two planes. -/
theorem standardValue_refl_coe_ae (W : WholePlaneWeakW22) :
    ((WholePlaneWeakW22NormalizedIdentityEstimate.standardValue
      (ContinuousLinearEquiv.refl ℝ CoordinatePlane) W :
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun y ↦ W.value (planeEquiv.symm y) := by
  have hi := transportL2_coe_ae volume volume
    (ContinuousLinearEquiv.refl ℝ CoordinatePlane) 0 (valueL2 W)
      W.value_memLp.coeFn_toLp
  have ho := transportL2_coe_ae volume volume planeEquiv 0
    (transportedValue (ContinuousLinearEquiv.refl ℝ CoordinatePlane) W) hi
  change (((transportL2 volume volume planeEquiv 0
    (transportL2 volume volume (ContinuousLinearEquiv.refl ℝ CoordinatePlane) 0
      (valueL2 W)) : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] _)
  filter_upwards [ho] with y hy
  change (((transportL2 volume volume planeEquiv 0
    (transportL2 volume volume (ContinuousLinearEquiv.refl ℝ CoordinatePlane) 0
      (valueL2 W)) : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin 2) → ℝ) y = _) at hy
  rw [hy]
  simp [affine_symm_apply]

/-- The bounded compact construction has exactly the value representative
of the genuine partition-localized Green carrier. -/
theorem localizedCenteredValueOperator_coe_ae {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) (i : Fin r) :
    let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
    let R := quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target)
    ((localizedCenteredValueOperator e μ C rho δ hE hrho hpos P Q i (R x) :
        Lp ℝ 2 (volume : Measure CoordinatePlane)) : CoordinatePlane → ℝ) =ᵐ[volume]
      HalfSpaceGreenMultiplier.mulValue
        (tangentialLift (weight e C P Q i))
        (coordinateValue e μ C F rho δ hE (P i).chartIndex
          (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc) := by
  dsimp only
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let K := T '' (P i).buffer
  let a := tangentialLift (weight e C P Q i)
  let v := quadraticCoordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc
  let R := quadraticCompactW12Restriction I μ b F rho δ hE A
    (chartRegion I C (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target)
  have hvR : compactCenteredValueOperator e μ C rho δ hE hrho hpos (P i) (R x) = v.1 :=
    (centeredValue_eq_compactRestriction e μ C F rho δ hE hrho hpos (P i) x).symm
  have hres := GlobalScalarWeakLimits.restrictGlobalL2_coe_ae volume K
    (compactCenteredValueOperator e μ C rho δ hE hrho hpos (P i) (R x))
  have hmul := WeakLocalMultiplier.compactMultiplier_coe_ae
    (μ := volume) ((P i).compact_buffer.image T.continuous)
    (tangentialLift_contDiff (smooth_weight e C P Q i)).continuous.continuousOn
    ((restrictToCenteredBuffer (C := C) e (P i))
      (compactCenteredValueOperator e μ C rho δ hE hrho hpos (P i) (R x)))
  have hvf : (v.1 : CoordinatePlane → ℝ) =ᵐ[volume] f :=
    coordinateValue_ae e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc
  rw [hvR] at hres
  rw [hvR] at hmul
  have hrf :
      (((restrictToCenteredBuffer (C := C) e (P i)) v.1 :
        Lp ℝ 2 (volume.restrict K)) : CoordinatePlane → ℝ) =ᵐ[volume.restrict K] f :=
    hres.trans (ae_restrict_of_ae hvf)
  have hmulf :
      (WeakLocalMultiplier.compactMultiplier
        ((P i).compact_buffer.image T.continuous)
        (tangentialLift_contDiff (smooth_weight e C P Q i)).continuous.continuousOn
        ((restrictToCenteredBuffer (C := C) e (P i)) v.1) : CoordinatePlane → ℝ)
          =ᵐ[volume.restrict K] fun y ↦ a y * f y := by
    filter_upwards [hmul, hrf] with y hym hyr
    exact hym.trans (congrArg (a y * ·) hyr)
  have hzero := RestrictedL2ZeroExtension.zeroExtension_coe_ae volume
    ((P i).compact_buffer.image T.continuous).measurableSet
    (WeakLocalMultiplier.compactMultiplier
      ((P i).compact_buffer.image T.continuous)
      (tangentialLift_contDiff (smooth_weight e C P Q i)).continuous.continuousOn
      ((restrictToCenteredBuffer (C := C) e (P i)) v.1)) hmulf
  have hz := localizedCoordinateGreen_zero_off_buffer
    e μ C F rho δ hE hrho hpos P Q xc i
  rw [localizedCenteredValueOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [hvR]
  filter_upwards [hzero, hz] with y hy hzy
  calc
    _ = K.indicator (fun q ↦ a q * f q) y := hy
    _ = mulValue a f y := by
      by_cases hyK : y ∈ K
      · simp only [indicator_of_mem hyK, mulValue]
      · simp only [indicator_of_notMem hyK]
        exact (hzy hyK).1.symm

/-- The compact first-slot operator has the exact genuine localized Green
representative on the whole centered plane. -/
theorem localizedCenteredFirstOperator_coe_ae {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) (i : Fin r) (k : Fin 2) :
    let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
    let R := quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target)
    ((localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i k (R x) :
        Lp ℝ 2 (volume : Measure CoordinatePlane)) : CoordinatePlane → ℝ) =ᵐ[volume]
      HalfSpaceGreenMultiplier.mulFirst
        (tangentialLift (weight e C P Q i))
        (coordinateValue e μ C F rho δ hE (P i).chartIndex
          (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc)
        (fun m ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
          (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
          (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc).2.1 m :
            CoordinatePlane → ℝ)) k := by
  dsimp only
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let K := T '' (P i).buffer
  let Kc := (P i).compact_buffer.image T.continuous
  let a := tangentialLift (weight e C P Q i)
  let da := fun y ↦ fderiv ℝ a y (coordinateAxis k)
  let v := quadraticCoordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc
  let R := quadraticCompactW12Restriction I μ b F rho δ hE A
    (chartRegion I C (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target)
  let za := WeakLocalMultiplier.compactMultiplier Kc
    (tangentialLift_contDiff (smooth_weight e C P Q i)).continuous.continuousOn
    ((restrictToCenteredBuffer (C := C) e (P i)) (v.2.1 k))
  let zd := WeakLocalMultiplier.compactMultiplier Kc
    (EuclideanClosable.contDiff_fderiv_apply
      (tangentialLift_contDiff (smooth_weight e C P Q i))
      (coordinateAxis k)).continuous.continuousOn
    ((restrictToCenteredBuffer (C := C) e (P i)) v.1)
  have hvR : compactCenteredValueOperator e μ C rho δ hE hrho hpos (P i) (R x) = v.1 :=
    (centeredValue_eq_compactRestriction e μ C F rho δ hE hrho hpos (P i) x).symm
  have hgR : compactCenteredFirstOperator e μ C rho δ hE hrho hpos (P i) k (R x) =
      v.2.1 k :=
    (centeredFirst_eq_compactRestriction e μ C F rho δ hE hrho hpos (P i) k x).symm
  have hvf : (v.1 : CoordinatePlane → ℝ) =ᵐ[volume] f :=
    coordinateValue_ae e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc
  have hrv := GlobalScalarWeakLimits.restrictGlobalL2_coe_ae volume K v.1
  have hrg := GlobalScalarWeakLimits.restrictGlobalL2_coe_ae volume K (v.2.1 k)
  have hma : (za : CoordinatePlane → ℝ) =ᵐ[volume.restrict K]
      fun y ↦ a y * ((restrictToCenteredBuffer (C := C) e (P i)) (v.2.1 k) :
        CoordinatePlane → ℝ) y := WeakLocalMultiplier.compactMultiplier_coe_ae (μ := volume) Kc
    (tangentialLift_contDiff (smooth_weight e C P Q i)).continuous.continuousOn
    ((restrictToCenteredBuffer (C := C) e (P i)) (v.2.1 k))
  have hmd : (zd : CoordinatePlane → ℝ) =ᵐ[volume.restrict K]
      fun y ↦ da y * ((restrictToCenteredBuffer (C := C) e (P i)) v.1 :
        CoordinatePlane → ℝ) y := WeakLocalMultiplier.compactMultiplier_coe_ae (μ := volume) Kc
    (EuclideanClosable.contDiff_fderiv_apply
      (tangentialLift_contDiff (smooth_weight e C P Q i))
      (coordinateAxis k)).continuous.continuousOn
    ((restrictToCenteredBuffer (C := C) e (P i)) v.1)
  have hadd := Lp.coeFn_add za zd
  have hlocal :
      ((za + zd : Lp ℝ 2 (volume.restrict K)) : CoordinatePlane → ℝ)
        =ᵐ[volume.restrict K]
          (fun y ↦ a y * (v.2.1 k : CoordinatePlane → ℝ) y + da y * f y) := by
    filter_upwards [hma, hmd, hadd, hrg, hrv, ae_restrict_of_ae hvf] with
      y hmay hmdy haddy hrgy hrvy hvfy
    rw [haddy]
    change (za : CoordinatePlane → ℝ) y + (zd : CoordinatePlane → ℝ) y = _
    rw [hmay, hmdy]
    change ((restrictToCenteredBuffer (C := C) e (P i)) (v.2.1 k) :
      CoordinatePlane → ℝ) y = (v.2.1 k : CoordinatePlane → ℝ) y at hrgy
    change ((restrictToCenteredBuffer (C := C) e (P i)) v.1 :
      CoordinatePlane → ℝ) y = (v.1 : CoordinatePlane → ℝ) y at hrvy
    rw [hrgy, hrvy, hvfy]
  have hzero := RestrictedL2ZeroExtension.zeroExtension_coe_ae volume Kc.measurableSet
    (za + zd) hlocal
  have hz := localizedCoordinateGreen_zero_off_buffer
    e μ C F rho δ hE hrho hpos P Q xc i
  simp only [localizedCenteredFirstOperator, ContinuousLinearMap.comp_apply, add_apply]
  rw [hgR, hvR]
  change (((RestrictedL2ZeroExtension.zeroExtension volume Kc.measurableSet (za + zd) :
    Lp ℝ 2 volume) : CoordinatePlane → ℝ) =ᵐ[volume] _)
  filter_upwards [hzero, hz] with y hy hzy
  calc
    _ = K.indicator (fun q ↦ a q * (v.2.1 k : CoordinatePlane → ℝ) q + da q * f q) y := hy
    _ = mulFirst a f (fun m ↦ (v.2.1 m : CoordinatePlane → ℝ)) k y := by
      by_cases hyK : y ∈ K
      · simp only [indicator_of_mem hyK, mulFirst, a, da]
      · simp only [indicator_of_notMem hyK]
        exact (hzy hyK).2.1 k |>.symm

/-- Apply the frozen boundary normalizer to the two compactly controlled
centered first slots.  This is the actual inverse-coordinate chain rule,
kept as a bounded operator on the same compact physical `W¹,²` carrier. -/
def normalizedLocalizedFirstOperator {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) (j : Fin 2) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) (P i)) →L[ℝ]
      Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  let L := boundaryNormalizerEquiv e C F (P i)
  inverseCoeff L j 0 •
      (transportL2 volume volume L 0).comp
        (localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i 0) +
    inverseCoeff L j 1 •
      (transportL2 volume volume L 0).comp
        (localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i 1)

/-- The normalized bounded first-slot operator has exactly the one-sided
normalized Green representative already used by the geometric coefficient
and Poisson constructions. -/
theorem normalizedLocalizedFirstOperator_coe_ae {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) (i : Fin r) (j : Fin 2) :
    let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
    let R := quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target)
    ((normalizedLocalizedFirstOperator e μ C F rho δ hE hrho hpos P Q i j (R x) :
        Lp ℝ 2 (volume : Measure CoordinatePlane)) : CoordinatePlane → ℝ) =ᵐ[volume]
      normalizedUpperFirst e C F (P i)
        (fun k ↦ HalfSpaceGreenMultiplier.mulFirst
          (tangentialLift (weight e C P Q i))
          (coordinateValue e μ C F rho δ hE (P i).chartIndex
            (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc)
          (fun m ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
            (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
            (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc).2.1 m :
              CoordinatePlane → ℝ)) k) j := by
  dsimp only
  let L := boundaryNormalizerEquiv e C F (P i)
  let R := quadraticCompactW12Restriction I μ b F rho δ hE A
    (chartRegion I C (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target)
  let g : Fin 2 → CoordinatePlane → ℝ := fun k ↦
    HalfSpaceGreenMultiplier.mulFirst
      (tangentialLift (weight e C P Q i))
      (coordinateValue e μ C F rho δ hE (P i).chartIndex
        (K := (P i).buffer) (P i).cutoff (P i).modelPoint
          (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x))
      (fun m ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
        (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
        (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
          (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x)).2.1 m :
            CoordinatePlane → ℝ)) k
  have hg (k : Fin 2) := localizedCenteredFirstOperator_coe_ae
    e μ C F rho δ hE hrho hpos P Q x i k
  have ht (k : Fin 2) := transportL2_coe_ae volume volume L 0
    (localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i k (R x)) (hg k)
  let u0 : Lp ℝ 2 (volume : Measure CoordinatePlane) := inverseCoeff L j 0 •
    (transportL2 volume volume L 0).comp
      (localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i 0) (R x)
  let u1 : Lp ℝ 2 (volume : Measure CoordinatePlane) := inverseCoeff L j 1 •
    (transportL2 volume volume L 0).comp
      (localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i 1) (R x)
  have hs0 := Lp.coeFn_smul (inverseCoeff L j 0)
    ((transportL2 volume volume L 0).comp
      (localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i 0) (R x))
  have hs1 := Lp.coeFn_smul (inverseCoeff L j 1)
    ((transportL2 volume volume L 0).comp
      (localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i 1) (R x))
  have ha := Lp.coeFn_add u0 u1
  simp only [normalizedLocalizedFirstOperator, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [ht 0, ht 1, hs0, hs1, ha] with y h0 h1 hs0y hs1y hay
  change ((u0 + u1 : Lp ℝ 2 (volume : Measure CoordinatePlane)) :
    CoordinatePlane → ℝ) y = _
  rw [hay]
  dsimp [u0, u1, L, R] at h0 h1 hs0y hs1y ⊢
  rw [hs0y, hs1y, h0, h1]
  rfl

/-- The two localized first slots therefore have fixed operator-norm
bounds by the same compact physical `W¹,²` carrier. -/
theorem norm_localizedCenteredFirst_le {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) (i : Fin r) (k : Fin 2) :
    let R := quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target)
    ‖localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i k (R x)‖ ≤
      ‖localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i k‖ * ‖R x‖ := by
  dsimp only
  exact (localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i k).le_opNorm _

private theorem eLpNorm_restrict_upper_toReal_le_norm_of_ae
    {f : CoordinatePlane → ℝ} (z : Lp ℝ 2 (volume : Measure CoordinatePlane))
    (hz : (z : CoordinatePlane → ℝ) =ᵐ[volume] f) :
    (eLpNorm f 2 (volume.restrict upperHalfPlane)).toReal ≤ ‖z‖ := by
  calc
    _ = (eLpNorm (z : CoordinatePlane → ℝ) 2
        (volume.restrict upperHalfPlane)).toReal := by
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (ae_restrict_of_ae hz)).symm
    _ ≤ (eLpNorm (z : CoordinatePlane → ℝ) 2 volume).toReal :=
      ENNReal.toReal_mono (Lp.memLp z).eLpNorm_ne_top
        (eLpNorm_mono_measure (z : CoordinatePlane → ℝ) Measure.restrict_le_self)
    _ = ‖z‖ := by rw [Lp.norm_def]

/-- Sum of the operator norms controlling localized value and both first
slots on one boundary patch. -/
def localizedLowerOperatorFactor {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) : ℝ :=
  ‖localizedCenteredValueOperator e μ C rho δ hE hrho hpos P Q i‖ +
    ∑ k : Fin 2, ‖localizedCenteredFirstOperator
      e μ C rho δ hE hrho hpos P Q i k‖

/-- The full lower-order part of the genuine localized one-sided jet is
controlled by its compact physical `W¹,²` restriction. -/
theorem localizedLower_eLpNorm_le_compact {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) (i : Fin r) :
    let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
    let R := quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target)
    let f := HalfSpaceGreenMultiplier.mulValue
      (tangentialLift (weight e C P Q i))
      (coordinateValue e μ C F rho δ hE (P i).chartIndex
        (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc)
    let g := HalfSpaceGreenMultiplier.mulFirst
      (tangentialLift (weight e C P Q i))
      (coordinateValue e μ C F rho δ hE (P i).chartIndex
        (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc)
      (fun m ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
        (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
        (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc).2.1 m :
          CoordinatePlane → ℝ))
    (eLpNorm f 2 (volume.restrict upperHalfPlane)).toReal +
        ∑ k : Fin 2, (eLpNorm (g k) 2 (volume.restrict upperHalfPlane)).toReal ≤
      localizedLowerOperatorFactor e μ C rho δ hE hrho hpos P Q i * ‖R x‖ := by
  dsimp only
  let R := quadraticCompactW12Restriction I μ b F rho δ hE A
    (chartRegion I C (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target)
  let zv := localizedCenteredValueOperator e μ C rho δ hE hrho hpos P Q i (R x)
  let zg := fun k ↦ localizedCenteredFirstOperator
    e μ C rho δ hE hrho hpos P Q i k (R x)
  have hv := localizedCenteredValueOperator_coe_ae
    e μ C F rho δ hE hrho hpos P Q x i
  have hg (k : Fin 2) := localizedCenteredFirstOperator_coe_ae
    e μ C F rho δ hE hrho hpos P Q x i k
  have hvb := (eLpNorm_restrict_upper_toReal_le_norm_of_ae zv hv).trans
    ((localizedCenteredValueOperator e μ C rho δ hE hrho hpos P Q i).le_opNorm (R x))
  have hgb (k : Fin 2) := (eLpNorm_restrict_upper_toReal_le_norm_of_ae (zg k) (hg k)).trans
    ((localizedCenteredFirstOperator e μ C rho δ hE hrho hpos P Q i k).le_opNorm (R x))
  calc
    _ ≤ ‖localizedCenteredValueOperator e μ C rho δ hE hrho hpos P Q i‖ * ‖R x‖ +
        ∑ k : Fin 2, ‖localizedCenteredFirstOperator
          e μ C rho δ hE hrho hpos P Q i k‖ * ‖R x‖ := by
      apply add_le_add hvb
      gcongr with k
      exact hgb k
    _ = localizedLowerOperatorFactor e μ C rho δ hE hrho hpos P Q i * ‖R x‖ := by
      simp only [localizedLowerOperatorFactor, Fin.sum_univ_two]
      ring

/-- Sum of all seven `L²` jet slots of the genuine partition-localized
carrier on the upper half-plane. -/
def localizedOneSidedW22Size {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    (x : FullChartCompactBoundaryCompatibility.Domain e μ C F rho δ hE)
    (i : Fin r) : ℝ :=
  let f := HalfSpaceGreenMultiplier.mulValue
    (tangentialLift (weight e C P Q i))
    (coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x)
  let g := HalfSpaceGreenMultiplier.mulFirst
    (tangentialLift (weight e C P Q i))
    (coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x)
    (fun m ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x).2.1 m :
        CoordinatePlane → ℝ))
  (eLpNorm f 2 (volume.restrict upperHalfPlane)).toReal +
    ∑ k : Fin 2, (eLpNorm (g k) 2 (volume.restrict upperHalfPlane)).toReal +
      ∑ k : Fin 2, ∑ l : Fin 2,
        (eLpNorm (localizedCoordinateSecond
          e μ C F rho δ hE hrho hpos P Q x i k l)
          2 (volume.restrict upperHalfPlane)).toReal

/-- Consequently the localized value has an explicit operator-norm bound
by the compact physical `W¹,²` restriction. -/
theorem norm_localizedCenteredValue_le {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) (i : Fin r) :
    let R := quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target)
    ‖localizedCenteredValueOperator e μ C rho δ hE hrho hpos P Q i (R x)‖ ≤
      ‖localizedCenteredValueOperator e μ C rho δ hE hrho hpos P Q i‖ * ‖R x‖ := by
  dsimp only
  let R := quadraticCompactW12Restriction I μ b F rho δ hE A
    (chartRegion I C (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target)
  exact (localizedCenteredValueOperator e μ C rho δ hE hrho hpos P Q i).le_opNorm (R x)

/-- The `standardValue` term occurring in the boundary Peetre estimate is
literally the bounded compact localized-value operator. -/
theorem standardValue_localizedNormalizedOddExtension_eq {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    {scale : ℝ} (hscale : 0 < scale)
    (J : (j : Fin r) → FullChartBoundaryJetSystem.Jet
      e μ C F rho δ hE hrho hpos (P j) scale hscale)
    (hwindow : ∀ j, coreParameters e C (P j) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (V N : FullChartCompactBoundaryCompatibility.Domain e μ C F rho δ hE →L[ℝ]
      FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads
      e μ C F rho δ hE hrho hpos hboundary V N)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE))
    (hx : V (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x) = 0)
    (i : Fin r) :
    let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
    let W := localizedNormalizedOddExtension
      e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread xc hx i
    let R := quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target)
    WholePlaneWeakW22NormalizedIdentityEstimate.standardValue
      (ContinuousLinearEquiv.refl ℝ CoordinatePlane) W =
      standardLocalizedValueOperator e μ C F rho δ hE hrho hpos P Q i (R x) := by
  dsimp only
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let W := localizedNormalizedOddExtension
    e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread xc hx i
  let R := quadraticCompactW12Restriction I μ b F rho δ hE A
    (chartRegion I C (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target)
  let z := localizedCenteredValueOperator e μ C rho δ hE hrho hpos P Q i (R x)
  have hz := localizedCenteredValueOperator_coe_ae
    e μ C F rho δ hE hrho hpos P Q x i
  have hn := normalizedOddL2PostOperator_coe_ae_of e C F (P i) z hz
  have hs := standardValue_refl_coe_ae W
  apply Lp.ext
  filter_upwards [hs, hn] with y hsy hny
  rw [hsy]
  rw [show standardLocalizedValueOperator e μ C F rho δ hE hrho hpos P Q i (R x) =
      normalizedOddL2PostOperator e C F (P i) z by rfl]
  rw [hny]
  simp only [W, localizedNormalizedOddExtension,
    HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22,
    FullChartBoundaryNormalizedGreenTrace.normalizedUpperValue]
  congr 1
  funext q
  simp [xc, Function.comp_apply, AffineHaarWeakTransport.affine_symm_apply]

/-- Hence the Peetre value term is controlled by one explicit operator norm
times the genuine compact physical `W¹,²` norm. -/
theorem norm_standardValue_localized_le {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    {scale : ℝ} (hscale : 0 < scale)
    (J : (j : Fin r) → FullChartBoundaryJetSystem.Jet
      e μ C F rho δ hE hrho hpos (P j) scale hscale)
    (hwindow : ∀ j, coreParameters e C (P j) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (V N : FullChartCompactBoundaryCompatibility.Domain e μ C F rho δ hE →L[ℝ]
      FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads
      e μ C F rho δ hE hrho hpos hboundary V N)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE))
    (hx : V (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x) = 0)
    (i : Fin r) :
    let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
    let W := localizedNormalizedOddExtension
      e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread xc hx i
    let R := quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target)
    ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue
      (ContinuousLinearEquiv.refl ℝ CoordinatePlane) W‖ ≤
      ‖standardLocalizedValueOperator e μ C F rho δ hE hrho hpos P Q i‖ * ‖R x‖ := by
  dsimp only
  rw [standardValue_localizedNormalizedOddExtension_eq
    e μ C F rho δ hE hrho hpos P Q hscale J hwindow hboundary V N hread x hx i]
  exact (standardLocalizedValueOperator e μ C F rho δ hE hrho hpos P Q i).le_opNorm _

/-- The boundary Peetre right side after eliminating its last local carrier
term: only the global completed Laplacian and compact physical `W¹,²`
restriction remain. -/
def compactBoundaryPeetreRhs {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) : ℝ :=
  let R := quadraticCompactW12Restriction I μ b F rho δ hE A
    (chartRegion I C (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target)
  2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
    (‖standardLocalizedValueOperator e μ C F rho δ hE hrho hpos P Q i‖ * ‖R x‖ +
      (‖FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryLaplacianPost
          e μ C F rho δ hrho hpos P Q i‖ *
          ‖CompatibleWeakLaplacian.completedLaplacianToW02
            I μ b F rho δ hE A
              (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x)‖ +
       ‖FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryLowerPost
          e μ C F rho δ hE hrho hpos P Q i‖ * ‖R x‖))

/-- The exact carrier-dependent Peetre RHS is bounded by the preceding
global-Laplacian plus compact-remainder expression. -/
theorem boundaryPeetreRhs_le_compact {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    {scale : ℝ} (hscale : 0 < scale)
    (J : (j : Fin r) → FullChartBoundaryJetSystem.Jet
      e μ C F rho δ hE hrho hpos (P j) scale hscale)
    (hwindow : ∀ j, coreParameters e C (P j) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (V N : FullChartCompactBoundaryCompatibility.Domain e μ C F rho δ hE →L[ℝ]
      FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads
      e μ C F rho δ hE hrho hpos hboundary V N)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE))
    (hx : V (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x) = 0)
    (i : Fin r) :
    let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
    let W := localizedNormalizedOddExtension
      e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread xc hx i
    FullChartBoundaryLocalizedPeetre.boundaryPeetreRhs
      e μ C F rho δ hE hrho hpos P Q i W x ≤
      compactBoundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q i x := by
  dsimp only
  have hv := norm_standardValue_localized_le
    e μ C F rho δ hE hrho hpos P Q hscale J hwindow hboundary V N hread x hx i
  have hD : 0 ≤ 2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant :=
    mul_nonneg (by norm_num)
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant_nonneg
  unfold FullChartBoundaryLocalizedPeetre.boundaryPeetreRhs compactBoundaryPeetreRhs
  exact mul_le_mul_of_nonneg_left (add_le_add hv (le_refl _)) hD

set_option maxHeartbeats 600000 in
/-- All four genuine localized Hessian slots are controlled solely by the
global completed Laplacian and the compact physical `W¹,²` restriction. -/
theorem sum_localizedSecond_le_compact_induced {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {scale : ℝ} (hscale : 0 < scale)
      (J : (j : Fin r) → FullChartBoundaryJetSystem.Jet
        e μ C F rho δ hE hrho hpos (P j) scale hscale)
      (hwindow : ∀ j, coreParameters e C (P j) ⊆
        Ioo (-scale * Real.pi) (scale * Real.pi))
      (V N : FullChartCompactBoundaryCompatibility.Domain e μ C F rho δ hE →L[ℝ]
        FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
      (hread : FullChartGlobalL2Traces.Reads
        e μ C F rho δ hE hrho hpos hboundary V N)
      (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
        (rho := rho) (δ := δ) (hE := hE))
      (hx : V (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x) = 0)
      (ε : ℝ) (hε : 0 ≤ ε)
      (hclose : ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖FullChartBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C F (P i) y k l -
          FullChartBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε)
      (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (FullChartBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C F (P i)) * ε) ≤ 1 / 2),
      let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
      (∑ k : Fin 2, ∑ l : Fin 2,
        (eLpNorm
          (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q xc i k l)
          2 (volume.restrict upperHalfPlane)).toReal) ≤
        FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
          (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) *
            compactBoundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q i x := by
  intro metric instMetric instContinuous scale hscale J hwindow V N hread
    x hx ε hε hclose hsmall
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let W := localizedNormalizedOddExtension
    e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread xc hx i
  have hs := FullChartBoundaryLocalizedPeetre.sum_localizedSecond_le_factored_induced
    e μ C F rho δ hE hrho hpos P Q i hboundary
      hscale J hwindow V N hread x hx ε hε hclose hsmall
  have hr := boundaryPeetreRhs_le_compact
    e μ C F rho δ hE hrho hpos P Q hscale J hwindow hboundary V N hread x hx i
  have hf : 0 ≤ FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
      (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) := by
    unfold FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
    apply Finset.sum_nonneg
    intro k hk
    apply Finset.sum_nonneg
    intro l hl
    unfold FullChartBoundaryNormalizedOddExtension.inverseNormalizedHessianFactor
    apply mul_nonneg
    · unfold WholePlaneWeakW22LinearTransport.secondTransportNormFactor
      apply mul_nonneg
      · exact Real.rpow_nonneg ENNReal.toReal_nonneg _
      · apply Finset.sum_nonneg
        intro a ha
        apply Finset.sum_nonneg
        intro j hj
        exact abs_nonneg _
    · exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  exact hs.trans (mul_le_mul_of_nonneg_left hr hf)

set_option maxHeartbeats 600000 in
/-- Complete local boundary `W²,²` estimate for the actual localized jet.
Its right side contains only the global completed Laplacian and one compact
physical `W¹,²` restriction. -/
theorem localizedOneSidedW22Size_le_compact_induced {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {scale : ℝ} (hscale : 0 < scale)
      (J : (j : Fin r) → FullChartBoundaryJetSystem.Jet
        e μ C F rho δ hE hrho hpos (P j) scale hscale)
      (hwindow : ∀ j, coreParameters e C (P j) ⊆
        Ioo (-scale * Real.pi) (scale * Real.pi))
      (V N : FullChartCompactBoundaryCompatibility.Domain e μ C F rho δ hE →L[ℝ]
        FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
      (hread : FullChartGlobalL2Traces.Reads
        e μ C F rho δ hE hrho hpos hboundary V N)
      (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
        (rho := rho) (δ := δ) (hE := hE))
      (hx : V (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x) = 0)
      (ε : ℝ) (hε : 0 ≤ ε)
      (hclose : ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖FullChartBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C F (P i) y k l -
          FullChartBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε)
      (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (FullChartBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C F (P i)) * ε) ≤ 1 / 2),
      let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
      let R := quadraticCompactW12Restriction I μ b F rho δ hE A
        (chartRegion I C (P i).chartIndex (P i).compact_buffer
          (P i).buffer_subset_target)
      localizedOneSidedW22Size e μ C F rho δ hE hrho hpos P Q xc i ≤
        localizedLowerOperatorFactor e μ C rho δ hE hrho hpos P Q i * ‖R x‖ +
          FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
            (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) *
              compactBoundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q i x := by
  intro metric instMetric instContinuous scale hscale J hwindow V N hread
    x hx ε hε hclose hsmall
  have hlo := localizedLower_eLpNorm_le_compact
    e μ C F rho δ hE hrho hpos P Q x i
  have hhi := sum_localizedSecond_le_compact_induced
    e μ C F rho δ hE hrho hpos P Q i hboundary
      hscale J hwindow V N hread x hx ε hε hclose hsmall
  unfold localizedOneSidedW22Size
  exact add_le_add hlo hhi

end SteklovLean.FullChartBoundaryLocalizedLowerControl

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedCenteredValueOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedCenteredValueOperator

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.standardLocalizedValueOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.standardLocalizedValueOperator

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedCenteredFirstOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedCenteredFirstOperator

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.normalizedLocalizedFirstOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.normalizedLocalizedFirstOperator

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.standardValue_refl_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.standardValue_refl_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedCenteredValueOperator_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedCenteredValueOperator_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedCenteredFirstOperator_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedCenteredFirstOperator_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.normalizedLocalizedFirstOperator_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.normalizedLocalizedFirstOperator_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.norm_localizedCenteredValue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.norm_localizedCenteredValue_le

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.norm_localizedCenteredFirst_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.norm_localizedCenteredFirst_le

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedLowerOperatorFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedLowerOperatorFactor

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedLower_eLpNorm_le_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedLower_eLpNorm_le_compact

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedOneSidedW22Size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedOneSidedW22Size

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.standardValue_localizedNormalizedOddExtension_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.standardValue_localizedNormalizedOddExtension_eq

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.norm_standardValue_localized_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.norm_standardValue_localized_le

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.compactBoundaryPeetreRhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.compactBoundaryPeetreRhs

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.boundaryPeetreRhs_le_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.boundaryPeetreRhs_le_compact

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.sum_localizedSecond_le_compact_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.sum_localizedSecond_le_compact_induced

/-- info: 'SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedOneSidedW22Size_le_compact_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedLowerControl.localizedOneSidedW22Size_le_compact_induced

end AxiomCheck
