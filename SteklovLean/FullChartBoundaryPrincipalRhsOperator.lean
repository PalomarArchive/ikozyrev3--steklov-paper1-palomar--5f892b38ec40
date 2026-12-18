module

public import SteklovLean.FullChartBoundaryLaplacianTerm
public import SteklovLean.FullChartBoundaryCompactCommutator
public import SteklovLean.FullChartBoundaryNormalizedOddL2Operator

@[expose] public section

/-!
# The complete normalized boundary principal right-hand side

The cutoff-Laplacian term and both lower-order commutators are assembled in
the centered boundary buffer, normalized, oddly continued, and transported
to the standard Fourier plane.  The result factors as one bounded operator
of the global Laplacian plus one bounded operator of the exact compact W1,2
remainder used by Peetre's lemma.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartBoundaryPrincipalRhsOperator

open ImmersionCoordinates BoundaryInteriorAtlas AffineHaarWeakTransport
open FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartBoundaryLocalizationSystem FullChartBoundaryPartition
open FullChartBoundaryFrozenNormalizer FullChartBoundaryH2Rellich
open FullChartBoundaryCompactCommutator FullChartBoundaryCutoffCommutator
open FullChartBoundaryLaplacianTerm
open FullChartBoundaryNormalizedOddL2Operator
open FullChartBoundaryNormalizedOddExtension
open FullChartBoundaryNormalizedGreenTrace
open FullChartBoundaryLocalizedOddExtension
open FullChartCompactW12Readings InvariantWeakW22CompactW12Restriction
open FullChartInteriorPrincipalPart FullChartBoundaryPrincipalPart
open FullChartBoundaryDensity
open LeviCompatibleWeakW22
open HalfSpaceTangentialGreenMultiplier HalfSpaceGreenMultiplier
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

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
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "A" => C.fullAtlas I
local notation "QSpace" => CompatibleQuadraticHilbert.Space I μ b F rho δ hE A

abbrev CW (P : Patch I C) :=
  CompactW12T I μ b rho δ hE A
    (chartRegion I C P.chartIndex P.compact_buffer P.buffer_subset_target)

private theorem comp_add_comp_factor
    {X Y Z W V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : Z →L[ℝ] W) (r : Y →L[ℝ] Z) (l : X →L[ℝ] Y)
    (c : V →L[ℝ] Y) (p : V →L[ℝ] W) (k : X →L[ℝ] V) :
    m.comp (r.comp (l + c.comp k)) + p.comp k =
      m.comp (r.comp l) + (m.comp (r.comp c) + p).comp k := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    map_add]
  abel

private theorem add_nested_comp_eq_comp_add
    {X X₁ X₂ Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (n : Y →L[ℝ] Z) (l : X₁ →L[ℝ] Y) (aMap : X →L[ℝ] X₁)
    (h : X₂ →L[ℝ] Y) (bMap : X →L[ℝ] X₂) :
    (n.comp l).comp aMap + (n.comp h).comp bMap =
      n.comp (l.comp aMap + h.comp bMap) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    map_add]

theorem tangentialMultiplier_continuousOn {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    ContinuousOn
      (tangentialLift (weight e C P Q i))
      (T '' (P i).buffer) := by
  intro T
  exact (tangentialLift_contDiff
    (smooth_weight e C P Q i)).continuous.continuousOn

/-- On the centered buffer, multiplication of the cutoff-Laplacian by the
tangential partition weight is fixed postprocessing of the global
Laplacian. -/
def centeredRestrictedLaplacianPost {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) →L[ℝ]
      Lp ℝ 2 (volume.restrict
        ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
          (P i).buffer)) :=
  let K := (affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
    (P i).buffer
  (WeakLocalMultiplier.compactMultiplier
    ((P i).compact_buffer.image
      (affine (coordinateFrame e)
        (-coordinateFrame e (P i).modelPoint)).continuous)
    (tangentialMultiplier_continuousOn e C P Q i)).comp
      ((restrictToCenteredBuffer (C := C) e (P i)).comp
        (centeredBoundaryLaplacianPostOperator
          e μ C F rho δ hrho hpos (P i)))

/-- Both lower-order commutators on the centered buffer, as one bounded
postoperator of the compact W1,2 completion. -/
def centeredRestrictedLowerPost {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) (P i)) →L[ℝ]
      Lp ℝ 2 (volume.restrict
        ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
          (P i).buffer)) :=
  ((WeakLocalMultiplier.compactMultiplier
      ((P i).compact_buffer.image
        (affine (coordinateFrame e)
          (-coordinateFrame e (P i).modelPoint)).continuous)
      (tangentialMultiplier_continuousOn e C P Q i)).comp
    ((restrictToCenteredBuffer (C := C) e (P i)).comp
      (centeredBoundaryCutoffCommutatorPostOperator
        e μ C F rho δ hE hrho hpos (P i)))) +
  compactPartitionCommutatorOperator
    (e := e) (μ := μ) (C := C) (F := F) (rho := rho) (δ := δ)
      (hE := hE) (hrho := hrho) (hpos := hpos) P Q i

/-- Zero extension, the frozen scalar, boundary normalization, odd
continuation, and standard-plane transport after a restricted centered
right-hand side. -/
def normalizedOddRestrictedPost {r : ℕ}
    (P : Fin r → Patch I C) (i : Fin r) :
    Lp ℝ 2 (volume.restrict
      ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
        (P i).buffer)) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ •
    normalizedOddL2PostOperator e C F (P i)).comp
      (RestrictedL2ZeroExtension.zeroExtension volume
        ((P i).compact_buffer.image
          (affine (coordinateFrame e)
            (-coordinateFrame e (P i).modelPoint)).continuous).measurableSet).toContinuousLinearMap

/-- The restricted postprocessor retains the zero-extended centered
representative through scalar normalization, odd continuation, and the
standard-plane identification. -/
theorem normalizedOddRestrictedPost_coe_ae {r : ℕ}
    (P : Fin r → Patch I C) (i : Fin r)
    (f : Lp ℝ 2 (volume.restrict
      ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
        (P i).buffer))) {g : CoordinatePlane → ℝ}
    (hfg : (f : CoordinatePlane → ℝ) =ᵐ[volume.restrict
      ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
        (P i).buffer)] g) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let K := T '' (P i).buffer
    let L := boundaryNormalizerEquiv e C F (P i)
    (normalizedOddRestrictedPost e C F P i f :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun y ↦ HalfSpaceDirichletOddExtension.oddExtendValue
        (fun q ↦ ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ *
          K.indicator g (L.symm q)) (planeEquiv.symm y) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let K := T '' (P i).buffer
  let L := boundaryNormalizerEquiv e C F (P i)
  let z := RestrictedL2ZeroExtension.zeroExtension volume
    ((P i).compact_buffer.image T.continuous).measurableSet f
  have hz : (z : CoordinatePlane → ℝ) =ᵐ[volume] K.indicator g :=
    RestrictedL2ZeroExtension.zeroExtension_coe_ae volume
      ((P i).compact_buffer.image T.continuous).measurableSet f hfg
  have hn := FullChartBoundaryNormalizedOddL2Operator.normalizedOddL2PostOperator_coe_ae_of
    e C F (P i) z hz
  have hs := Lp.coeFn_smul
    (((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹)
    (normalizedOddL2PostOperator e C F (P i) z)
  simp only [normalizedOddRestrictedPost, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,
    T, K, L]
  change (((((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹) •
      normalizedOddL2PostOperator e C F (P i) z :
        Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] _
  filter_upwards [hs, hn] with y hsy hny
  rw [hsy]
  change ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ *
      (normalizedOddL2PostOperator e C F (P i) z :
        EuclideanSpace ℝ (Fin 2) → ℝ) y = _
  rw [hny]
  change ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ *
      HalfSpaceDirichletOddExtension.oddExtendValue
        (fun q ↦ K.indicator g (L.symm q)) (planeEquiv.symm y) =
      HalfSpaceDirichletOddExtension.oddExtendValue
        (fun q ↦ ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ *
          K.indicator g (L.symm q)) (planeEquiv.symm y)
  by_cases hy : 0 ≤ (planeEquiv.symm y) 0
  · simp [HalfSpaceDirichletOddExtension.oddExtendValue,
      HalfSpaceDirichletOddExtension.oddJetExtension, hy]
  · simp [HalfSpaceDirichletOddExtension.oddExtendValue,
      HalfSpaceDirichletOddExtension.oddJetExtension,
      HalfSpaceDirichletOddExtension.oddLowerJet, hy]

/-- Final postprocessor of the single global completed Laplacian. -/
def normalizedBoundaryLaplacianPost {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (normalizedOddRestrictedPost e C F P i).comp
    (centeredRestrictedLaplacianPost e μ C F rho δ hrho hpos P Q i)

/-- Final postprocessor of the exact compact physical W1,2 remainder. -/
def normalizedBoundaryLowerPost {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) (P i)) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (normalizedOddRestrictedPost e C F P i).comp
    (centeredRestrictedLowerPost e μ C F rho δ hE hrho hpos P Q i)

/-- The complete normalized boundary principal RHS.  Its two summands are
already separated according to the global-Laplacian and compact-remainder
terms of Peetre's estimate. -/
def normalizedBoundaryPrincipalRhsOperator {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    QSpace →L[ℝ] Lp ℝ 2
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (normalizedBoundaryLaplacianPost
      e μ C F rho δ hrho hpos P Q i).comp
    ((CompatibleWeakLaplacian.completedLaplacianToW02
      I μ b F rho δ hE A).comp
        (CompatibleQuadraticHilbert.equiv
          I μ b F rho δ hE A).toContinuousLinearMap) +
  (normalizedBoundaryLowerPost
      e μ C F rho δ hE hrho hpos P Q i).comp
    (quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target))

/-- The same centered restricted right-hand side written directly in terms
of the geometric cutoff-Laplacian, cutoff commutator, and partition
commutator operators. -/
def centeredGeometricPrincipalRhsOperator {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    QSpace →L[ℝ] Lp ℝ 2 (volume.restrict
      ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
        (P i).buffer)) :=
  let K := (affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
    (P i).buffer
  ((WeakLocalMultiplier.compactMultiplier
      ((P i).compact_buffer.image
        (affine (coordinateFrame e)
          (-coordinateFrame e (P i).modelPoint)).continuous)
      (tangentialMultiplier_continuousOn e C P Q i)).comp
    ((restrictToCenteredBuffer (C := C) e (P i)).comp
      (centeredBoundaryLaplacianCutoffOperator
        e μ C F rho δ hE hrho hpos (P i) +
       centeredQuadraticBoundaryCutoffCommutatorOperator
        e μ C F rho δ hE hrho hpos (P i)))) +
  quadraticPartitionCommutatorOperator
    (e := e) (μ := μ) (C := C) (F := F) (rho := rho) (δ := δ)
      (hE := hE) (hrho := hrho) (hpos := hpos) P Q i

/-- The directly geometric centered RHS is exactly the previously
constructed global-Laplacian plus compact-remainder factorization. -/
theorem centeredGeometricPrincipalRhsOperator_eq_factored {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    centeredGeometricPrincipalRhsOperator
      e μ C F rho δ hE hrho hpos P Q i =
    (centeredRestrictedLaplacianPost
      e μ C F rho δ hrho hpos P Q i).comp
      ((CompatibleWeakLaplacian.completedLaplacianToW02
        I μ b F rho δ hE A).comp
          (CompatibleQuadraticHilbert.equiv
            I μ b F rho δ hE A).toContinuousLinearMap) +
    (centeredRestrictedLowerPost
      e μ C F rho δ hE hrho hpos P Q i).comp
      (quadraticCompactW12Restriction I μ b F rho δ hE A
        (chartRegion I C (P i).chartIndex (P i).compact_buffer
          (P i).buffer_subset_target)) := by
  rw [centeredGeometricPrincipalRhsOperator,
    centeredBoundaryLaplacianCutoffOperator_eq_post_comp]
  exact comp_add_comp_factor _ _ _ _ _ _

/-- Literal centered RHS before replacing cutoff times the completed
Laplacian by the intrinsic coordinate-Hessian contraction. -/
def centeredRawPrincipalReading {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (u : CompatibleWeakW22 I b F A μ rho δ hE)
    (y : CoordinatePlane) : ℝ :=
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let x := CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc
  let a := tangentialLift (weight e C P Q i)
  let B := fun k l q ↦ boundaryFluxMatrixAt e C F (P i) (T.symm q) k l
  a y *
      (laplacianCutoffCoeff I b C F (P i).chartIndex (P i).cutoff
          (T.symm y) *
        ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
          CompatibleWeakLaplacian.completedLaplacianToW02
            I μ b F rho δ hE A xc) : M → ℝ)
          ((extChartAt I (C.centres (P i).chartIndex)).symm (T.symm y)) +
       cutoffCommutator I μ b C F rho δ hE
         (P i).chartIndex (P i).cutoff u (T.symm y)) +
    principalCommutator B a f (fun k ↦ v.2.1 k) y

set_option maxHeartbeats 600000 in
/-- On original weak data, the centered geometric RHS retains the literal
cutoff-Laplacian, cutoff-commutator, and partition-commutator representative
on the affine boundary buffer. -/
theorem centeredGeometricPrincipalRhsOperator_coe_ae_ofRaw {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    (centeredGeometricPrincipalRhsOperator
      e μ C F rho δ hE hrho hpos P Q i
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u) :
          CoordinatePlane → ℝ) =ᵐ[volume.restrict
      ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)) ''
        (P i).buffer)]
      centeredRawPrincipalReading e μ C F rho δ hE hrho hpos P Q i u := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let K := T '' (P i).buffer
  let x := CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u
  let a := tangentialLift (weight e C P Q i)
  have hlap := ae_restrict_of_ae (s := K)
    (centeredBoundaryLaplacianCutoffOperator_coe_ae
      e μ C F rho δ hE hrho hpos (P i) x)
  have hcut := ae_restrict_of_ae (s := K)
    (centeredQuadraticBoundaryCutoffCommutatorOperator_coe_ae_ofRaw
      e μ C F rho δ hE hrho hpos (P i) u)
  have hpart := quadraticPartitionCommutatorOperator_coe_ae
    (e := e) (μ := μ) (C := C) (F := F) (rho := rho) (δ := δ)
      (hE := hE) (hrho := hrho) (hpos := hpos) P Q i x
  have hr := GlobalScalarWeakLimits.restrictGlobalL2_coe_ae volume K
    (centeredBoundaryLaplacianCutoffOperator
      e μ C F rho δ hE hrho hpos (P i) x +
     centeredQuadraticBoundaryCutoffCommutatorOperator
      e μ C F rho δ hE hrho hpos (P i) x)
  have hin := ae_restrict_of_ae (s := K) (Lp.coeFn_add
    (centeredBoundaryLaplacianCutoffOperator
      e μ C F rho δ hE hrho hpos (P i) x)
    (centeredQuadraticBoundaryCutoffCommutatorOperator
      e μ C F rho δ hE hrho hpos (P i) x))
  have hr' :
      ((restrictToCenteredBuffer (C := C) e (P i)
        (centeredBoundaryLaplacianCutoffOperator
            e μ C F rho δ hE hrho hpos (P i) x +
         centeredQuadraticBoundaryCutoffCommutatorOperator
            e μ C F rho δ hE hrho hpos (P i) x) :
          CoordinatePlane → ℝ)) =ᵐ[volume.restrict K]
        (centeredBoundaryLaplacianCutoffOperator
            e μ C F rho δ hE hrho hpos (P i) x +
         centeredQuadraticBoundaryCutoffCommutatorOperator
            e μ C F rho δ hE hrho hpos (P i) x) := by
    simpa only [restrictToCenteredBuffer] using hr.trans hin
  have hm := WeakLocalMultiplier.compactMultiplier_coe_ae
    ((P i).compact_buffer.image T.continuous)
    (tangentialMultiplier_continuousOn e C P Q i)
    ((restrictToCenteredBuffer (C := C) e (P i))
      (centeredBoundaryLaplacianCutoffOperator
          e μ C F rho δ hE hrho hpos (P i) x +
       centeredQuadraticBoundaryCutoffCommutatorOperator
          e μ C F rho δ hE hrho hpos (P i) x))
  have hout := Lp.coeFn_add
    ((WeakLocalMultiplier.compactMultiplier
      ((P i).compact_buffer.image T.continuous)
      (tangentialMultiplier_continuousOn e C P Q i))
        ((restrictToCenteredBuffer (C := C) e (P i))
          (centeredBoundaryLaplacianCutoffOperator
              e μ C F rho δ hE hrho hpos (P i) x +
           centeredQuadraticBoundaryCutoffCommutatorOperator
              e μ C F rho δ hE hrho hpos (P i) x)))
    (quadraticPartitionCommutatorOperator
      (e := e) (μ := μ) (C := C) (F := F) (rho := rho) (δ := δ)
        (hE := hE) (hrho := hrho) (hpos := hpos) P Q i x)
  simp only [centeredGeometricPrincipalRhsOperator, add_apply,
    ContinuousLinearMap.comp_apply]
  filter_upwards [hout, hm, hr', hlap, hcut, hpart,
    ae_restrict_mem
      ((P i).compact_buffer.image T.continuous).measurableSet] with
      y houty hmy hry hlapy hcuty hparty hy
  dsimp only [x] at houty hmy hry hlapy hcuty hparty
  rw [houty]
  simp only [Pi.add_apply]
  rw [hmy, hparty, hry]
  simp only [Pi.add_apply]
  rw [hlapy, hcuty]
  rcases hy with ⟨z, hz, rfl⟩
  simp only [Function.comp_apply]
  rw [T.symm_apply_apply]
  rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
  rw [centeredRawPrincipalReading]
  rw [T.symm_apply_apply]

/-- Literal physical principal contraction of the twice-localized boundary
packet in centered coordinates. -/
def centeredPrincipalContractionReading {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (x : QSpace) (i : Fin r)
    (y : CoordinatePlane) : ℝ :=
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc
  let a := tangentialLift (weight e C P Q i)
  let B := fun k l q ↦ boundaryFluxMatrixAt e C F (P i) (T.symm q) k l
  a y * (∑ kl : Fin 2 × Fin 2,
    B kl.1 kl.2 y * v.2.2 kl.1 kl.2 y) +
  principalCommutator B a f (fun k ↦ v.2.1 k) y

set_option maxHeartbeats 600000 in
/-- For the canonical metric induced by the immersion, the centered RHS is
intrinsically the boundary-flux contraction of the twice-localized
coordinate Hessian. In particular, it is independent of which original
weak representative is used to read a quadratic Hilbert element. -/
theorem centeredGeometricPrincipalRhsOperator_coe_ae_induced {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : QSpace,
      let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
      (centeredGeometricPrincipalRhsOperator
        e μ C F rho δ hE hrho hpos P Q i x : CoordinatePlane → ℝ) =ᵐ[
          volume.restrict (T '' (P i).buffer)]
        centeredPrincipalContractionReading
          e μ C F rho δ hE hrho hpos P Q x i := by
  intro g instMetric instContinuous x
  dsimp only
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let K := T '' (P i).buffer
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  obtain ⟨u, hu, hp⟩ :=
    coordinatePrincipal_eq_completedLaplacian_add_cutoffCommutator
      e μ C F rho δ hE hrho hpos (P i) xc
  have hux : CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u = x := by
    apply (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A).injective
    rw [CompatibleQuadraticHilbert.equiv_ofRaw]
    exact hu
  subst x
  have hraw := centeredGeometricPrincipalRhsOperator_coe_ae_ofRaw
    e μ C F rho δ hE hrho hpos P Q i u
  have hp' := ae_restrict_of_ae (s := K) hp
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint xc
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint xc
  let a0 := tangentialLift (weight e C P Q i)
  let B := fun k l y ↦ boundaryFluxMatrixAt e C F (P i) (T.symm y) k l
  let c := fun y ↦ ∑ kl : Fin 2 × Fin 2,
    B kl.1 kl.2 y * v.2.2 kl.1 kl.2 y
  let d := fun y ↦
    laplacianCutoffCoeff I b C F (P i).chartIndex (P i).cutoff (T.symm y) *
      ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
        CompatibleWeakLaplacian.completedLaplacianToW02
          I μ b F rho δ hE A xc) : M → ℝ)
        ((extChartAt I (C.centres (P i).chartIndex)).symm (T.symm y)) +
    cutoffCommutator I μ b C F rho δ hE
      (P i).chartIndex (P i).cutoff u (T.symm y)
  let pc := fun y ↦ principalCommutator B a0 f (fun k ↦ v.2.1 k) y
  have hpEq : c =ᵐ[volume.restrict K] d := by
    filter_upwards [hp',
      ae_restrict_mem
        ((P i).compact_buffer.image T.continuous).measurableSet] with y hpy hy
    have hmem : T.symm y ∈ (P i).buffer := by
      rcases hy with ⟨z, hz, rfl⟩
      simpa only [T.symm_apply_apply] using hz
    simpa only [c, d, B, v, laplacianCutoffCoeff] using hpy hmem
  have hreplace :
      (fun y ↦ a0 y * d y + pc y) =ᵐ[volume.restrict K]
        centeredPrincipalContractionReading e μ C F rho δ hE hrho hpos
          P Q (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u) i := by
    filter_upwards [hpEq] with y hy
    change a0 y * d y + pc y = a0 y * c y + pc y
    rw [hy]
  exact hraw.trans hreplace

/-- The normalized upper-half-plane coefficient contraction is exactly the
frozen normal-normal inverse times the named physical principal reading. -/
theorem supportedUpperContraction_eq_centeredPrincipalContractionReading_of_mem
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (x : QSpace) (i : Fin r) (q : CoordinatePlane)
    (hq : q ∈ FullChartBoundaryNormalizedCoefficient.normalizedBuffer
      e C F (P i)) :
    let L := boundaryNormalizerEquiv e C F (P i)
    let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
    (∑ kl : Fin 2 × Fin 2,
      FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient
        e C F (P i) kl.1 kl.2 q *
      normalizedUpperSecond e C F (P i)
        (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q xc i)
          kl.1 kl.2 q) =
      ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ *
        centeredPrincipalContractionReading
          e μ C F rho δ hE hrho hpos P Q x i (L.symm q) := by
  dsimp only
  simpa only [centeredPrincipalContractionReading] using
    (supportedUpperCoefficient_contract_normalizedLocalizedSecond_of_mem
      e μ C F rho δ hE hrho hpos P Q
        (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x) i q hq)

/-- The normalized upper principal contraction used by coefficient
absorption, before odd continuation. -/
def normalizedPrincipalContractionReading {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (x : QSpace) (i : Fin r)
    (q : CoordinatePlane) : ℝ :=
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  ∑ kl : Fin 2 × Fin 2,
    FullChartBoundaryNormalizedCoefficient.supportedUpperCoefficient
      e C F (P i) kl.1 kl.2 q *
    normalizedUpperSecond e C F (P i)
      (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q xc i)
        kl.1 kl.2 q

/-- On the whole normalized upper plane, the concrete coefficient
contraction is almost everywhere the zero extension of the centered
physical contraction, multiplied by the frozen normal-normal inverse. -/
theorem normalizedPrincipalContractionReading_eq_indicator_centered_ae
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (x : QSpace) (i : Fin r) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let K := T '' (P i).buffer
    let L := boundaryNormalizerEquiv e C F (P i)
    normalizedPrincipalContractionReading
      e μ C F rho δ hE hrho hpos P Q x i =ᵐ[volume]
      fun q ↦ ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹ *
        K.indicator
          (centeredPrincipalContractionReading
            e μ C F rho δ hE hrho hpos P Q x i) (L.symm q) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let K := T '' (P i).buffer
  let L := boundaryNormalizerEquiv e C F (P i)
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let G := localizedCoordinateGreen e μ C F rho δ hE hrho hpos P Q xc i
  have hz := localizedCoordinateGreen_zero_off_buffer
    e μ C F rho δ hE hrho hpos P Q xc i
  have hnz := normalizedUpperGreen_zero_ae_outside_image e C F (P i) G hz
  filter_upwards [hnz] with q hqzero
  by_cases hq : q ∈ FullChartBoundaryNormalizedCoefficient.normalizedBuffer
      e C F (P i)
  · have hpre : L.symm q ∈ K := by
      rcases hq with ⟨s, hs, hsq⟩
      have hs' : s ∈ K := by
        simpa only [K, T,
          FullChartBoundaryNormalizedCoefficient.centeredChart] using hs
      have hsq' : L s = q := by
        simpa only [affine_apply, add_zero] using hsq
      rw [← hsq', L.symm_apply_apply]
      exact hs'
    rw [normalizedPrincipalContractionReading,
      supportedUpperContraction_eq_centeredPrincipalContractionReading_of_mem
        e μ C F rho δ hE hrho hpos P Q x i q hq,
      Set.indicator_of_mem hpre]
  · have hpre : L.symm q ∉ K := by
      intro hs
      apply hq
      refine ⟨L.symm q, hs, ?_⟩
      change affine L 0 (L.symm q) = q
      rw [affine_apply, add_zero, L.apply_symm_apply]
    have hh : ∀ k l,
        normalizedUpperSecond e C F (P i)
          (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q xc i)
            k l q = 0 := by
      simpa only [G] using (hqzero hq).2.2
    rw [normalizedPrincipalContractionReading, Set.indicator_of_notMem hpre]
    simp only [mul_zero]
    apply Finset.sum_eq_zero
    intro kl _
    rw [hh kl.1 kl.2, mul_zero]

/-- Consequently the complete normalized operator is the normalization and
odd continuation of the direct geometric centered RHS. -/
theorem normalizedBoundaryPrincipalRhsOperator_eq_geometric {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    normalizedBoundaryPrincipalRhsOperator
      e μ C F rho δ hE hrho hpos P Q i =
    (normalizedOddRestrictedPost e C F P i).comp
      (centeredGeometricPrincipalRhsOperator
        e μ C F rho δ hE hrho hpos P Q i) := by
  unfold normalizedBoundaryPrincipalRhsOperator
    normalizedBoundaryLaplacianPost normalizedBoundaryLowerPost
  calc
    _ = (normalizedOddRestrictedPost e C F P i).comp
        ((centeredRestrictedLaplacianPost
          e μ C F rho δ hrho hpos P Q i).comp
            ((CompatibleWeakLaplacian.completedLaplacianToW02
              I μ b F rho δ hE A).comp
                (CompatibleQuadraticHilbert.equiv
                  I μ b F rho δ hE A).toContinuousLinearMap) +
         (centeredRestrictedLowerPost
          e μ C F rho δ hE hrho hpos P Q i).comp
            (quadraticCompactW12Restriction I μ b F rho δ hE A
              (chartRegion I C (P i).chartIndex (P i).compact_buffer
                (P i).buffer_subset_target))) :=
      add_nested_comp_eq_comp_add _ _ _ _ _
    _ = _ := congrArg
      (fun op ↦ (normalizedOddRestrictedPost e C F P i).comp op)
      (centeredGeometricPrincipalRhsOperator_eq_factored
        e μ C F rho δ hE hrho hpos P Q i).symm

private theorem planeAffineSymm_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (affine planeEquiv 0).symm
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure CoordinatePlane) := by
  have heq : (affine planeEquiv 0).symm = affine planeEquiv.symm 0 := by
    ext y k
    rw [affine_symm_apply, affine_apply]
    simp
  rw [heq]
  refine ⟨(affine planeEquiv.symm 0).continuous.measurable, ?_⟩
  rw [map_affine volume volume planeEquiv.symm 0]
  exact Measure.smul_absolutelyContinuous

set_option maxHeartbeats 600000 in
/-- For the immersion-induced metric, the complete normalized boundary RHS
has exactly the odd standard-plane representative used by the
variable-coefficient absorption theorem. -/
theorem normalizedBoundaryPrincipalRhsOperator_coe_ae_induced {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : QSpace,
      (normalizedBoundaryPrincipalRhsOperator
        e μ C F rho δ hE hrho hpos P Q i x :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
        fun y ↦ HalfSpaceDirichletOddExtension.oddExtendValue
          (normalizedPrincipalContractionReading
            e μ C F rho δ hE hrho hpos P Q x i) (planeEquiv.symm y) := by
  intro g instMetric instContinuous x
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let K := T '' (P i).buffer
  let L := boundaryNormalizerEquiv e C F (P i)
  let c := ((frozenBoundaryFluxMatrix e C F (P i)) 0 0)⁻¹
  let f := centeredGeometricPrincipalRhsOperator
    e μ C F rho δ hE hrho hpos P Q i x
  let p := centeredPrincipalContractionReading
    e μ C F rho δ hE hrho hpos P Q x i
  have hf : (f : CoordinatePlane → ℝ) =ᵐ[volume.restrict K] p := by
    simpa only [f, p, T, K] using
      (centeredGeometricPrincipalRhsOperator_coe_ae_induced
        e μ C F rho δ hE hrho hpos P Q i x)
  have hpost := normalizedOddRestrictedPost_coe_ae e C F P i f hf
  have hu := normalizedPrincipalContractionReading_eq_indicator_centered_ae
    e μ C F rho δ hE hrho hpos P Q x i
  have hodd := HalfSpaceDirichletOddLpExtensionOperator.oddJetExtension_congr_ae
    0 hu.symm
  have hstandard := QuasiMeasurePreserving.ae_eq_comp planeAffineSymm_quasiMeasurePreserving hodd
  rw [normalizedBoundaryPrincipalRhsOperator_eq_geometric]
  simp only [ContinuousLinearMap.comp_apply]
  exact hpost.trans (by
    filter_upwards [hstandard] with y hy
    simpa only [f, p, T, K, L, c, Function.comp_apply,
      affine_symm_apply, sub_zero,
      HalfSpaceDirichletOddExtension.oddExtendValue] using hy)

set_option maxHeartbeats 600000 in
/-- Boundary coefficient absorption with the existential reading replaced
by the value of the complete bounded principal RHS operator. -/
theorem sum_norm_standardSecond_le_normalizedBoundaryPrincipalRhs_induced
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {scale : ℝ} (hscale : 0 < scale)
      (J : (j : Fin r) → FullChartBoundaryJetSystem.Jet
        e μ C F rho δ hE hrho hpos (P j) scale hscale)
      (hwindow : ∀ j, FullChartGlobalZeroTraceLocal.coreParameters e C (P j) ⊆
        Ioo (-scale * Real.pi) (scale * Real.pi))
      (V N : FullChartCompactBoundaryCompatibility.Domain
          e μ C F rho δ hE →L[ℝ]
        FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
      (hread : FullChartGlobalL2Traces.Reads
        e μ C F rho δ hE hrho hpos hboundary V N)
      (x : QSpace)
      (hx : V (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x) = 0)
      (ε : ℝ) (hε : 0 ≤ ε)
      (hclose : ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C F (P i) y k l -
          frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε)
      (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C F (P i)) * ε) ≤ 1 / 2),
      let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
      let W := localizedNormalizedOddExtension
        e μ C F rho δ hE hrho hpos hboundary
          P Q J hwindow V N hread xc hx i
      let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
      (∑ kl : Fin 2 × Fin 2,
        ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
          L W kl.1 kl.2‖) ≤
        2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ +
            ‖normalizedBoundaryPrincipalRhsOperator
              e μ C F rho δ hE hrho hpos P Q i x‖) := by
  intro g instMetric instContinuous scale hscale J hwindow V N hread
    x hx ε hε hclose hsmall
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let W := localizedNormalizedOddExtension
    e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread xc hx i
  let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
  obtain ⟨R, hR, hbound⟩ := exists_correctedVariableReading_identified
    e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread
      xc hx i ε hε hclose hsmall
  have hop := normalizedBoundaryPrincipalRhsOperator_coe_ae_induced
    e μ C F rho δ hE hrho hpos P Q i x
  change (R : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun y ↦ HalfSpaceDirichletOddExtension.oddExtendValue
        (normalizedPrincipalContractionReading
          e μ C F rho δ hE hrho hpos P Q x i) (planeEquiv.symm y) at hR
  have hReq : R = normalizedBoundaryPrincipalRhsOperator
      e μ C F rho δ hE hrho hpos P Q i x :=
    Lp.ext (hR.trans hop.symm)
  rw [hReq] at hbound
  exact hbound

/-- Quantitative local RHS estimate with exactly the two terms required by
the global Dirichlet Peetre argument. -/
theorem norm_normalizedBoundaryPrincipalRhsOperator_le {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (x : QSpace) :
    ‖normalizedBoundaryPrincipalRhsOperator
      e μ C F rho δ hE hrho hpos P Q i x‖ ≤
      ‖normalizedBoundaryLaplacianPost
        e μ C F rho δ hrho hpos P Q i‖ *
        ‖CompatibleWeakLaplacian.completedLaplacianToW02
          I μ b F rho δ hE A
            (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x)‖ +
      ‖normalizedBoundaryLowerPost
        e μ C F rho δ hE hrho hpos P Q i‖ *
        ‖quadraticCompactW12Restriction I μ b F rho δ hE A
          (chartRegion I C (P i).chartIndex (P i).compact_buffer
            (P i).buffer_subset_target) x‖ := by
  change ‖normalizedBoundaryLaplacianPost
      e μ C F rho δ hrho hpos P Q i
        (CompatibleWeakLaplacian.completedLaplacianToW02
          I μ b F rho δ hE A
            (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x)) +
      normalizedBoundaryLowerPost
        e μ C F rho δ hE hrho hpos P Q i
          (quadraticCompactW12Restriction I μ b F rho δ hE A
            (chartRegion I C (P i).chartIndex (P i).compact_buffer
              (P i).buffer_subset_target) x)‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add
    ((normalizedBoundaryLaplacianPost
      e μ C F rho δ hrho hpos P Q i).le_opNorm _)
    ((normalizedBoundaryLowerPost
      e μ C F rho δ hE hrho hpos P Q i).le_opNorm _))

/-- Any normalized-second estimate through the complete principal RHS
immediately acquires the global-Laplacian plus compact-remainder form
required by Peetre's argument. -/
theorem sum_norm_standardSecond_le_factored_of_principalRhs {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (W : WholePlaneWeakW22) (x : QSpace)
    (hbound :
      let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
      (∑ kl : Fin 2 × Fin 2,
        ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
          L W kl.1 kl.2‖) ≤
        2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ +
            ‖normalizedBoundaryPrincipalRhsOperator
              e μ C F rho δ hE hrho hpos P Q i x‖)) :
    let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
    (∑ kl : Fin 2 × Fin 2,
      ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
        L W kl.1 kl.2‖) ≤
      2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ +
          (‖normalizedBoundaryLaplacianPost
              e μ C F rho δ hrho hpos P Q i‖ *
            ‖CompatibleWeakLaplacian.completedLaplacianToW02
              I μ b F rho δ hE A
                (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x)‖ +
           ‖normalizedBoundaryLowerPost
              e μ C F rho δ hE hrho hpos P Q i‖ *
            ‖quadraticCompactW12Restriction I μ b F rho δ hE A
              (chartRegion I C (P i).chartIndex (P i).compact_buffer
                (P i).buffer_subset_target) x‖)) := by
  let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
  let D := 2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant
  have hD : 0 ≤ D := mul_nonneg (by norm_num)
    WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant_nonneg
  have hop := norm_normalizedBoundaryPrincipalRhsOperator_le
    e μ C F rho δ hE hrho hpos P Q i x
  have hadd := add_le_add
    (le_refl ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖) hop
  exact hbound.trans (mul_le_mul_of_nonneg_left
    hadd hD)

/-- The inverse-normalizer comparison and the factored principal-RHS bound
combine to control every original one-sided Hessian slot in Peetre form. -/
theorem eLpNorm_second_le_factored_of_principalRhs {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h)
    (hv : G.valueTrace =ᵐ[volume] (0 : ℝ → ℝ))
    (ht : G.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ))
    (x : QSpace) (k l : Fin 2)
    (hbound :
      let NG := normalizedUpperGreen e C F (P i) G
      let hz := normalizedUpperGreen_zero_traces e C F (P i) G hv ht
      let W := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
        NG hz.1 hz.2
      let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
      (∑ kl : Fin 2 × Fin 2,
        ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
          L W kl.1 kl.2‖) ≤
        2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ +
            ‖normalizedBoundaryPrincipalRhsOperator
              e μ C F rho δ hE hrho hpos P Q i x‖)) :
    let Ln := boundaryNormalizerEquiv e C F (P i)
    let NG := normalizedUpperGreen e C F (P i) G
    let hz := normalizedUpperGreen_zero_traces e C F (P i) G hv ht
    let W := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
      NG hz.1 hz.2
    let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
    (eLpNorm (h k l) 2 (volume.restrict upperHalfPlane)).toReal ≤
      inverseNormalizedHessianFactor Ln k l *
        (2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ +
            (‖normalizedBoundaryLaplacianPost
                e μ C F rho δ hrho hpos P Q i‖ *
              ‖CompatibleWeakLaplacian.completedLaplacianToW02
                I μ b F rho δ hE A
                  (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x)‖ +
             ‖normalizedBoundaryLowerPost
                e μ C F rho δ hE hrho hpos P Q i‖ *
              ‖quadraticCompactW12Restriction I μ b F rho δ hE A
                (chartRegion I C (P i).chartIndex (P i).compact_buffer
                  (P i).buffer_subset_target) x‖))) := by
  dsimp only
  let Ln := boundaryNormalizerEquiv e C F (P i)
  let NG := normalizedUpperGreen e C F (P i) G
  let hz := normalizedUpperGreen_zero_traces e C F (P i) G hv ht
  let W := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
    NG hz.1 hz.2
  let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
  have hraw := eLpNorm_second_le_sum_standardSecond e C F (P i) G hv ht k l
  have hfact := sum_norm_standardSecond_le_factored_of_principalRhs
    e μ C F rho δ hE hrho hpos P Q i W x hbound
  dsimp only at hfact
  rw [Fintype.sum_prod_type] at hfact
  exact hraw.trans (mul_le_mul_of_nonneg_left hfact (by
    unfold inverseNormalizedHessianFactor
      WholePlaneWeakW22LinearTransport.secondTransportNormFactor
    positivity))


end SteklovLean.FullChartBoundaryPrincipalRhsOperator

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredRestrictedLaplacianPost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredRestrictedLaplacianPost

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredRestrictedLowerPost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredRestrictedLowerPost

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedOddRestrictedPost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedOddRestrictedPost

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedOddRestrictedPost_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedOddRestrictedPost_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryPrincipalRhsOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryPrincipalRhsOperator

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.norm_normalizedBoundaryPrincipalRhsOperator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.norm_normalizedBoundaryPrincipalRhsOperator_le

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredGeometricPrincipalRhsOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredGeometricPrincipalRhsOperator

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredGeometricPrincipalRhsOperator_eq_factored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredGeometricPrincipalRhsOperator_eq_factored

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryPrincipalRhsOperator_eq_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryPrincipalRhsOperator_eq_geometric

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredGeometricPrincipalRhsOperator_coe_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredGeometricPrincipalRhsOperator_coe_ae_ofRaw

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredRawPrincipalReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredRawPrincipalReading

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredPrincipalContractionReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredPrincipalContractionReading

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredGeometricPrincipalRhsOperator_coe_ae_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.centeredGeometricPrincipalRhsOperator_coe_ae_induced

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.supportedUpperContraction_eq_centeredPrincipalContractionReading_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.supportedUpperContraction_eq_centeredPrincipalContractionReading_of_mem

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedPrincipalContractionReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedPrincipalContractionReading

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedPrincipalContractionReading_eq_indicator_centered_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedPrincipalContractionReading_eq_indicator_centered_ae

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryPrincipalRhsOperator_coe_ae_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryPrincipalRhsOperator_coe_ae_induced

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.sum_norm_standardSecond_le_normalizedBoundaryPrincipalRhs_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.sum_norm_standardSecond_le_normalizedBoundaryPrincipalRhs_induced

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.sum_norm_standardSecond_le_factored_of_principalRhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.sum_norm_standardSecond_le_factored_of_principalRhs

/-- info: 'SteklovLean.FullChartBoundaryPrincipalRhsOperator.eLpNorm_second_le_factored_of_principalRhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalRhsOperator.eLpNorm_second_le_factored_of_principalRhs

end AxiomCheck
