module

public import SteklovLean.FullChartBoundaryLocalizedOddExtension
public import SteklovLean.FullChartCompactW12Readings
public import SteklovLean.GlobalScalarWeakLimits

@[expose] public section

/-!
# Compact W1,2 control of the boundary partition commutator

The value and first readings entering the tangential partition commutator
are obtained from the genuine compact physical W1,2 carrier, zero-extended,
and transported through the actual centered boundary coordinates.  Composing
these readings with the compact principal-commutator multiplier gives the
quantitative lower-order operator needed in the boundary Garding estimate.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartBoundaryCompactCommutator

open ImmersionCoordinates BoundaryInteriorAtlas AffineHaarWeakTransport
open FullChartAffineWeakJet FullChartBoundaryLocalizationSystem
open FullChartBoundaryDensity
open FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartCompactBoundaryCompatibility FullChartBoundaryFrozenNormalizer
open FullChartBoundaryLocalizedOddExtension FullChartCompactW12Readings
open InvariantWeakW22CompactW12Restriction HalfSpaceW22Extension
open HalfSpaceW22SeamClosure HalfSpaceGreenMultiplier
open FullChartBoundaryH2Rellich
open LeviCompatibleWeakW22

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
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

/-- Compact physical value, zero extension, and the actual centered
boundary affine transport. -/
def compactCenteredValueOperator (P : Patch I C) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) P) →L[ℝ]
      Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  (transportL2 μ (volume : Measure CoordinatePlane)
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ P.compact_buffer.measurableSet).toContinuousLinearMap.comp
      (compactLocalizedValueOperator I μ b C rho δ hE hrho hpos
        P.chartIndex P.compact_buffer P.buffer_subset_target
        P.cutoff P.smooth_cutoff).fromCompletion)

/-- Compact physical first reading, zero extension, and the same centered
boundary affine transport. -/
def compactCenteredFirstOperator (P : Patch I C) (k : Fin 2) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) P) →L[ℝ]
      Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  (transportL2 μ (volume : Measure CoordinatePlane)
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ P.compact_buffer.measurableSet).toContinuousLinearMap.comp
      (compactLocalizedFirstOperator I μ b C rho δ hE hrho hpos
        P.chartIndex P.compact_buffer P.buffer_subset_target
        P.cutoff P.smooth_cutoff k).fromCompletion)

/-- The compact value construction is exactly the value slot of the
genuine centered boundary jet. -/
theorem centeredValue_eq_compactRestriction (P : Patch I C)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) :
    (quadraticCoordinateJet e μ C F rho δ hE hrho hpos
      P.chartIndex P.compact_buffer P.buffer_subset_target
      P.cutoff P.smooth_cutoff P.modelPoint x).1 =
    compactCenteredValueOperator e μ C rho δ hE hrho hpos P
      (quadraticCompactW12Restriction I μ b F rho δ hE A
        (chartRegion I C P.chartIndex P.compact_buffer P.buffer_subset_target) x) := by
  obtain ⟨u, rfl⟩ := CompatibleQuadraticHilbert.exists_representative
    I μ b F rho δ hE A hrho hpos x
  rw [quadraticCompactW12Restriction_ofRaw]
  rw [compactCenteredValueOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  change (FullChartAffineWeakJet.coordinateJet e μ C F rho δ hE hrho hpos
      P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
      P.modelPoint
      (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u))).1 = _
  rw [CompatibleQuadraticHilbert.equiv_ofRaw]
  change _ = transportL2 μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e P.modelPoint)
      (RestrictedL2ZeroExtension.zeroExtension μ P.compact_buffer.measurableSet
        (compactLocalizedValueOperator I μ b C rho δ hE hrho hpos
          P.chartIndex P.compact_buffer P.buffer_subset_target
          P.cutoff P.smooth_cutoff ⟨u.1⟩))
  apply Lp.ext
  have hfull := FullChartAffineWeakJet.transportedJet_value_ae
    I μ b C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff
      (volume : Measure CoordinatePlane) (coordinateFrame e)
      (-coordinateFrame e P.modelPoint)
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE))
  have hc := compactValueToHaarL2_coe_ae
    I μ b C rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target ⟨u.1⟩
  have hraw := FullChartWeakRestriction.chartReadingsToHaarL2_coe_ae
    I μ b C F rho δ hE hrho hpos P.chartIndex 0 0 P.compact_buffer
      P.buffer_subset_target u
  have hglobal := FullChartWeakRestriction.completedChartReadingsToHaarL2_value_ae
    I μ b C F rho δ hE hrho hpos P.chartIndex 0 0 P.compact_buffer
      P.buffer_subset_target
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE))
  rw [FullChartWeakRestriction.completedChartReadingsToHaarL2_coe] at hglobal
  have hm := WeakLocalMultiplier.compactMultiplier_coe_ae
    (μ := μ) P.compact_buffer P.smooth_cutoff.continuous.continuousOn
      (compactValueToHaarL2 I μ b C rho δ hE hrho hpos
        P.chartIndex P.compact_buffer P.buffer_subset_target ⟨u.1⟩)
  have hlocalized :
      ((compactLocalizedValueOperator I μ b C rho δ hE hrho hpos
        P.chartIndex P.compact_buffer P.buffer_subset_target
        P.cutoff P.smooth_cutoff ⟨u.1⟩ : Lp ℝ 2 (μ.restrict P.buffer)) : E → ℝ)
        =ᵐ[μ.restrict P.buffer]
          fun z ↦ P.cutoff z *
            (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
              CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE
                (u : UniformSpace.Completion
                  (CompatibleWeakW22 I b F A μ rho δ hE)))
              ((extChartAt I (C.centres P.chartIndex)).symm z) := by
    rw [compactLocalizedValueOperator, ContinuousLinearMap.comp_apply]
    filter_upwards [hm, hc, hraw, hglobal] with z hzm hzc hzraw hzglobal
    exact hzm.trans (congrArg (P.cutoff z * ·)
      (hzc.trans (hzraw.1.symm.trans hzglobal)))
  have hzero := RestrictedL2ZeroExtension.zeroExtension_coe_ae μ
    P.compact_buffer.measurableSet
    (compactLocalizedValueOperator I μ b C rho δ hE hrho hpos
      P.chartIndex P.compact_buffer P.buffer_subset_target
      P.cutoff P.smooth_cutoff ⟨u.1⟩) hlocalized
  have hcompact := transportL2_coe_ae μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    (RestrictedL2ZeroExtension.zeroExtension μ P.compact_buffer.measurableSet
      (compactLocalizedValueOperator I μ b C rho δ hE hrho hpos
        P.chartIndex P.compact_buffer P.buffer_subset_target
        P.cutoff P.smooth_cutoff ⟨u.1⟩)) hzero
  exact hfull.trans hcompact.symm

/-- Each compact first construction is exactly the corresponding first
slot of the genuine centered boundary jet. -/
theorem centeredFirst_eq_compactRestriction (P : Patch I C) (k : Fin 2)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) :
    (quadraticCoordinateJet e μ C F rho δ hE hrho hpos
      P.chartIndex P.compact_buffer P.buffer_subset_target
      P.cutoff P.smooth_cutoff P.modelPoint x).2.1 k =
    compactCenteredFirstOperator e μ C rho δ hE hrho hpos P k
      (quadraticCompactW12Restriction I μ b F rho δ hE A
        (chartRegion I C P.chartIndex P.compact_buffer P.buffer_subset_target) x) := by
  obtain ⟨u, rfl⟩ := CompatibleQuadraticHilbert.exists_representative
    I μ b F rho δ hE A hrho hpos x
  rw [quadraticCompactW12Restriction_ofRaw]
  rw [compactCenteredFirstOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  change (FullChartAffineWeakJet.coordinateJet e μ C F rho δ hE hrho hpos
      P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
      P.modelPoint
      (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u))).2.1 k = _
  rw [CompatibleQuadraticHilbert.equiv_ofRaw]
  change (FullChartAffineWeakJet.transportedJet
      I μ b C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
        P.buffer_subset_target P.cutoff P.smooth_cutoff
        (volume : Measure CoordinatePlane) (coordinateFrame e)
        (-coordinateFrame e P.modelPoint)
        (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE))).2.1 k = _
  rw [FullChartAffineWeakJet.transportedJet_first]
  have hp :
      (FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
        P.chartIndex P.compact_buffer P.buffer_subset_target
        P.cutoff P.smooth_cutoff
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE))).2.1 k =
        (FullChartWeakDomainExtension.extendedReadingsToHaarL2
          I μ b C F rho δ hE hrho hpos P.chartIndex k 0
            P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
            (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE))).2.1 := by
    simpa only using congrArg
      (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.2.1)
      (FullChartCoherentWeakJet.coherentJet_pair
        I μ b C F rho δ hE hrho hpos P.chartIndex
          P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff k 0
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)))
  rw [hp]
  change _ = transportL2 μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e P.modelPoint)
      (RestrictedL2ZeroExtension.zeroExtension μ P.compact_buffer.measurableSet
        (compactLocalizedFirstOperator I μ b C rho δ hE hrho hpos
          P.chartIndex P.compact_buffer P.buffer_subset_target
          P.cutoff P.smooth_cutoff k ⟨u.1⟩))
  congr 1
  rw [FullChartWeakDomainExtension.extendedReadingsToHaarL2,
    ContinuousLinearMap.comp_apply,
    FullChartWeakLocalization.completedLocalizedReadingsToHaarL2_coe]
  simp only [ContinuousLinearMap.coe_prodMap']
  rw [compactLocalizedFirstOperator_eq_ofCompatible
    I μ b C rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target F P.cutoff P.smooth_cutoff k u]
  rfl

/-- Restriction of a whole-plane L2 class to the affine compact buffer. -/
def restrictToCenteredBuffer (P : Patch I C) :
    Lp ℝ 2 (volume : Measure CoordinatePlane) →L[ℝ]
      Lp ℝ 2 (volume.restrict
        ((affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)) '' P.buffer)) :=
  GlobalScalarWeakLimits.restrictGlobalL2 volume
    ((affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)) '' P.buffer)

/-- All lower-order coordinate readings entering the commutator, factored
through one compact physical W1,2 carrier. -/
def compactCenteredLowerInput (P : Patch I C) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) P) →L[ℝ]
      (Lp ℝ 2 (volume.restrict
          ((affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)) '' P.buffer)) ×
        (Fin 2 → Lp ℝ 2 (volume.restrict
          ((affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)) '' P.buffer)))) :=
  ((restrictToCenteredBuffer (C := C) e P).comp
      (compactCenteredValueOperator e μ C rho δ hE hrho hpos P)).prod
    (ContinuousLinearMap.pi fun k ↦
      (restrictToCenteredBuffer (C := C) e P).comp
        (compactCenteredFirstOperator e μ C rho δ hE hrho hpos P k))

/-- After the genuine compact restriction, the packaged lower readings are
exactly the restrictions of the centered coordinate jet. -/
theorem compactCenteredLowerInput_eq (P : Patch I C)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) :
    let R := quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C P.chartIndex P.compact_buffer P.buffer_subset_target)
    let v := quadraticCoordinateJet e μ C F rho δ hE hrho hpos
      P.chartIndex P.compact_buffer P.buffer_subset_target
      P.cutoff P.smooth_cutoff P.modelPoint x
    compactCenteredLowerInput (e := e) (μ := μ) (C := C)
      (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos) P (R x) =
      ((restrictToCenteredBuffer (C := C) e P) v.1,
        fun k ↦ (restrictToCenteredBuffer (C := C) e P) (v.2.1 k)) := by
  intro R v
  apply Prod.ext
  · change (restrictToCenteredBuffer (C := C) e P)
      (compactCenteredValueOperator e μ C rho δ hE hrho hpos P (R x)) = _
    rw [← centeredValue_eq_compactRestriction e μ C F rho δ hE hrho hpos P x]
  · funext k
    change (restrictToCenteredBuffer (C := C) e P)
      (compactCenteredFirstOperator e μ C rho δ hE hrho hpos P k (R x)) = _
    rw [← centeredFirst_eq_compactRestriction e μ C F rho δ hE hrho hpos P k x]

theorem coefficient_continuousOn {r : ℕ}
    (P : Fin r → Patch I C) (i : Fin r)
    (k l : Fin 2) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    ContinuousOn
      (fun y ↦ boundaryFluxMatrixAt e C F (P i) (T.symm y) k l)
      (T '' (P i).buffer) := by
  intro T
  apply (boundaryFluxMatrixAt_apply_continuousOn e C F (P i) k l).comp
    T.symm.continuous.continuousOn
  rintro y ⟨z, hz, rfl⟩
  rw [T.symm_apply_apply]
  exact (P i).buffer_subset_target hz

theorem firstMultiplier_continuousOn {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) (k : Fin 2) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    ContinuousOn
      (fun y ↦ fderiv ℝ
        (HalfSpaceTangentialGreenMultiplier.tangentialLift (weight e C P Q i)) y
          (coordinateAxis k))
      (T '' (P i).buffer) := by
  intro T
  exact (EuclideanClosable.contDiff_fderiv_apply
    (HalfSpaceTangentialGreenMultiplier.tangentialLift_contDiff
      (smooth_weight e C P Q i)) (coordinateAxis k)).continuous.continuousOn

theorem secondMultiplier_continuousOn {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) (k l : Fin 2) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let a := HalfSpaceTangentialGreenMultiplier.tangentialLift (weight e C P Q i)
    ContinuousOn
      (fun y ↦ fderiv ℝ (fun q ↦ fderiv ℝ a q (coordinateAxis k)) y
        (coordinateAxis l))
      (T '' (P i).buffer) := by
  intro T a
  exact (EuclideanClosable.contDiff_fderiv_apply
    (EuclideanClosable.contDiff_fderiv_apply
      (HalfSpaceTangentialGreenMultiplier.tangentialLift_contDiff
        (smooth_weight e C P Q i)) (coordinateAxis k))
      (coordinateAxis l)).continuous.continuousOn

/-- The concrete tangential partition commutator, as a bounded operator on
the compact physical W1,2 completion. -/
def compactPartitionCommutatorOperator {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) (P i)) →L[ℝ]
      Lp ℝ 2 (volume.restrict
        ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
          (P i).buffer)) :=
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  (principalCommutatorOperator
    ((P i).compact_buffer.image T.continuous)
    (coefficient_continuousOn e C F P i)
    (firstMultiplier_continuousOn e C P Q i)
    (secondMultiplier_continuousOn e C P Q i)).comp
      (compactCenteredLowerInput (e := e) (μ := μ) (C := C)
        (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos) (P i))

/-- The same lower-order operator, now composed with the genuine compact
W1,2 restriction of the quadratic geometric carrier. -/
def quadraticPartitionCommutatorOperator {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE) →L[ℝ]
      Lp ℝ 2 (volume.restrict
        ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
          (P i).buffer)) :=
  (compactPartitionCommutatorOperator (e := e) (μ := μ) (C := C) (F := F)
    (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos) P Q i).comp
    (quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target))

/-- The compact-W1,2 factorized operator is the actual tangential
partition commutator of the genuine centered boundary jet. -/
theorem quadraticPartitionCommutatorOperator_coe_ae {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
    let v := coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc
    let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc
    let a := HalfSpaceTangentialGreenMultiplier.tangentialLift (weight e C P Q i)
    let B := fun k l y ↦ boundaryFluxMatrixAt e C F (P i) (T.symm y) k l
    (quadraticPartitionCommutatorOperator (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos)
      P Q i x : CoordinatePlane → ℝ) =ᵐ[volume.restrict (T '' (P i).buffer)]
        principalCommutator B a f (fun k ↦ v.2.1 k) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc
  let a := HalfSpaceTangentialGreenMultiplier.tangentialLift (weight e C P Q i)
  let B := fun k l y ↦ boundaryFluxMatrixAt e C F (P i) (T.symm y) k l
  let R := quadraticCompactW12Restriction I μ b F rho δ hE A
    (chartRegion I C (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target)
  let qv := quadraticCoordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  have hinput := compactCenteredLowerInput_eq e μ C F rho δ hE hrho hpos (P i) x
  have hop := principalCommutatorOperator_coe_ae
    ((P i).compact_buffer.image T.continuous)
    (coefficient_continuousOn e C F P i)
    (firstMultiplier_continuousOn e C P Q i)
    (secondMultiplier_continuousOn e C P Q i)
    ((restrictToCenteredBuffer (C := C) e (P i)) qv.1)
    (fun k ↦ (restrictToCenteredBuffer (C := C) e (P i)) (qv.2.1 k))
  have hv0 := GlobalScalarWeakLimits.restrictGlobalL2_coe_ae volume
    (T '' (P i).buffer) qv.1
  have hv1 : ∀ᵐ y ∂volume.restrict (T '' (P i).buffer), ∀ k,
      ((restrictToCenteredBuffer (C := C) e (P i)) (qv.2.1 k) : CoordinatePlane → ℝ) y =
        qv.2.1 k y := by
    rw [ae_all_iff]
    intro k
    exact GlobalScalarWeakLimits.restrictGlobalL2_coe_ae volume
      (T '' (P i).buffer) (qv.2.1 k)
  have hvf : (qv.1 : CoordinatePlane → ℝ) =ᵐ[volume.restrict (T '' (P i).buffer)] f :=
    ae_restrict_of_ae (coordinateValue_ae e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc)
  rw [quadraticPartitionCommutatorOperator, ContinuousLinearMap.comp_apply,
    compactPartitionCommutatorOperator, ContinuousLinearMap.comp_apply, hinput]
  filter_upwards [hop, hv0, hv1, hvf] with y hopy hv0y hv1y hvfy
  rw [hopy]
  change ((restrictToCenteredBuffer (C := C) e (P i)) qv.1 :
    CoordinatePlane → ℝ) y = qv.1 y at hv0y
  have hval : ((restrictToCenteredBuffer (C := C) e (P i)) qv.1 :
      CoordinatePlane → ℝ) y = f y := hv0y.trans hvfy
  have hfirst (k : Fin 2) :
      ((restrictToCenteredBuffer (C := C) e (P i)) (qv.2.1 k) :
        CoordinatePlane → ℝ) y = v.2.1 k y := by
    exact hv1y k
  simp only [principalCommutator]
  apply Finset.sum_congr rfl
  intro kl _
  rw [hval, hfirst kl.1, hfirst kl.2]

/-- Quantitative control by exactly the compact W1,2 remainder used in
Peetre's lemma. -/
theorem norm_quadraticPartitionCommutatorOperator_le {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) :
    ‖quadraticPartitionCommutatorOperator (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos) P Q i x‖ ≤
      ‖compactPartitionCommutatorOperator (e := e) (μ := μ) (C := C) (F := F)
        (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos) P Q i‖ *
        ‖quadraticCompactW12Restriction I μ b F rho δ hE A
          (chartRegion I C (P i).chartIndex (P i).compact_buffer
            (P i).buffer_subset_target) x‖ := by
  exact (compactPartitionCommutatorOperator (e := e) (μ := μ) (C := C) (F := F)
    (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos) P Q i).le_opNorm _

end SteklovLean.FullChartBoundaryCompactCommutator

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.compactCenteredValueOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.compactCenteredValueOperator

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.compactCenteredFirstOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.compactCenteredFirstOperator

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.centeredValue_eq_compactRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.centeredValue_eq_compactRestriction

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.centeredFirst_eq_compactRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.centeredFirst_eq_compactRestriction

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.restrictToCenteredBuffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.restrictToCenteredBuffer

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.compactCenteredLowerInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.compactCenteredLowerInput

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.compactCenteredLowerInput_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.compactCenteredLowerInput_eq

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.compactPartitionCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.compactPartitionCommutatorOperator

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.quadraticPartitionCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.quadraticPartitionCommutatorOperator

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.quadraticPartitionCommutatorOperator_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.quadraticPartitionCommutatorOperator_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryCompactCommutator.norm_quadraticPartitionCommutatorOperator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCompactCommutator.norm_quadraticPartitionCommutatorOperator_le

end AxiomCheck
