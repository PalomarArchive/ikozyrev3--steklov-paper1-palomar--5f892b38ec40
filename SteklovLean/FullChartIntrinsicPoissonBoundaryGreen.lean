module

public import SteklovLean.FullChartIntrinsicPoissonGreen
public import SteklovLean.RiemannianPoissonFirstTraceLimit

@[expose] public section

/-! # Intrinsic Poisson Green identity with the canonical first trace

This file retains the boundary term in the one-sided Green identity for a
finite plateau Poisson field and identifies it with the canonical `LineL2`
first trace used by the simultaneous bulk/trace limiting construction.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicPoissonBoundaryGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartH32PoissonPlateauPush
open FullChartIntrinsicC1FluxCoefficients FullChartIntrinsicSmoothGreen
open HalfSpacePlateauJetMultiplier HalfSpaceBoundaryLimits
open HalfSpaceWithinGreen HalfSpaceWithinApprox HalfSpaceW22Extension
open HalfSpaceW22SeamClosure
open RiemannianPoissonFirstTraceLimit

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- The weak first trace of the localized physical Poisson field is represented
by the canonical coordinate `LineL2` trace used in the limiting construction. -/
theorem firstTrace_surfacePlateauLocalPoisson_ae
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    (j : Fin 2) :
    let u := surfacePlateauLocalPoisson e C P Q R ha scale g N i
    let G := interiorApprox
      (FullChartSmoothBoundaryScalar.contDiffOn_scalar e C (P i)
        (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i))
      (FullChartSmoothBoundaryScalar.hasCompactSupport_scalar e C (P i) u)
    firstTrace G j =ᵐ[volume]
      (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) := by
  dsimp only
  have hs := firstTrace_interiorApprox
    (FullChartSmoothBoundaryScalar.contDiffOn_scalar e C (P i)
      (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i))
    (FullChartSmoothBoundaryScalar.hasCompactSupport_scalar e C (P i)
      (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) j
  have hl := localFirstTrace_coe_ae e C P Q R ha scale g N i j
  filter_upwards [hs, hl] with t hst hlt
  rw [hst, hlt]
  have hx : boundaryPoint t ∈ upperHalfPlane := by
    simp [upperHalfPlane, boundaryPoint]
  have hj := withinJet_scalar_surfacePlateauLocalPoisson
    e C P Q R ha scale g N i hx
  simpa [localCoordinatePoisson, withinJet] using
    congrArg (fun J ↦ J.first j) hj

/-- A canonical finite Poisson first trace vanishes away from the physical
core of its construction patch.  This is the support fact needed to remove
the auxiliary chart cutoff from the normal row. -/
theorem localFirstTrace_zero_off_core_ae
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    (j : Fin 2) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ FullChartBoundaryParameter.parameterDomain e (P i).modelPoint
          (C.centres (P i).chartIndex) →
      FullChartBoundaryParameter.physicalPoint e (P i).modelPoint
          (C.centres (P i).chartIndex) t ∉ (P i).core →
      (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) t = 0 := by
  filter_upwards [localFirstTrace_coe_ae e C P Q R ha scale g N i j]
    with t ht
  intro htD hpC
  rw [ht]
  let T := AffineHaarWeakTransport.affine (FullChartAffineWeakJet.coordinateFrame e)
    (-FullChartAffineWeakJet.coordinateFrame e (P i).modelPoint)
  let p := FullChartBoundaryParameter.physicalPoint e (P i).modelPoint
    (C.centres (P i).chartIndex) t
  have hpS : p ∉ tsupport (R.cutoff i) := by
    intro hp
    exact hpC ((P i).region_subset_core (R.support_region i hp))
  have hR : R.cutoff i =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hpS
  have htT : FullChartBoundaryParameter.linePoint e (P i).modelPoint t ∈
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
        (C.centres (P i).chartIndex)).target := htD
  have hmap : Tendsto
      (fun x ↦ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres (P i).chartIndex)).symm (T.symm x))
      (𝓝 (boundaryPoint t)) (𝓝 p) := by
    have hTb : T.symm (boundaryPoint t) =
        FullChartBoundaryParameter.linePoint e (P i).modelPoint t :=
      (FullChartBoundaryParameter.linePoint_eq_inverse_affine
        e (P i).modelPoint t).symm
    have hpEq : p = (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
        (C.centres (P i).chartIndex)).symm (T.symm (boundaryPoint t)) := by
      simp only [p, FullChartBoundaryParameter.physicalPoint, hTb]
    rw [hpEq]
    have hs := continuousAt_extChartAt_symm'' htT
    rw [← hTb] at hs
    exact hs.comp T.symm.continuous.continuousAt
  have hRcomp :
      (fun x ↦ R.cutoff i
        ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres (P i).chartIndex)).symm (T.symm x))) =ᶠ[𝓝 (boundaryPoint t)] 0 :=
    hR.comp_tendsto hmap
  have hq : localCoordinatePoisson e C P Q R ha scale g N i =ᶠ[
      𝓝 (boundaryPoint t)] 0 := by
    filter_upwards [hRcomp] with x hx
    have hx' : R.cutoff i
        ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres (P i).chartIndex)).symm (T.symm x)) = 0 := by
      simpa using hx
    change (((P i).cutoff (T.symm x) ^ 2 *
        R.cutoff i ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres (P i).chartIndex)).symm (T.symm x))) *
        FinitePoissonClassicalJet.unscaledFinitePoisson ha g N i
          (ScaledClassicalJet.physicalAngleMap scale x)) = 0
    rw [hx', mul_zero, zero_mul]
  unfold withinPartial
  rw [hq.fderivWithin_eq_of_nhds]
  simp

/-- One-sided intrinsic Green for a finite local Poisson field and an arbitrary
smooth physical test, with the boundary term written using the canonical
`LineL2` first traces. -/
theorem green_surfacePlateauLocalPoisson_boundary
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    {v : M → ℝ}
    (hv : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 v) :
    let u := surfacePlateauLocalPoisson e C P Q R ha scale g N i
    let A := coefficient e C (P i)
    (∫ x, ∑ k, ∑ l,
        A k l x * withinPartial (FullChartSmoothBoundaryScalar.scalar e C (P i) u) l x *
          withinPartial (FullChartSmoothBoundaryScalar.scalar e C (P i) v) k x
        ∂(volume.restrict upperHalfPlane)) =
      -(∫ t, ∑ l, A 0 l (boundaryPoint t) *
        (localFirstTrace e C P Q R ha scale g N i l : ℝ → ℝ) t *
          FullChartSmoothBoundaryScalar.scalar e C (P i) v (boundaryPoint t)) -
      ∫ x, ∑ k, ∑ l,
        (A k l x * withinPartial
            (withinPartial (FullChartSmoothBoundaryScalar.scalar e C (P i) u) l) k x +
          withinPartial (A k l) k x *
            withinPartial (FullChartSmoothBoundaryScalar.scalar e C (P i) u) l x) *
              FullChartSmoothBoundaryScalar.scalar e C (P i) v x
        ∂(volume.restrict upperHalfPlane) := by
  dsimp only
  have H := green_localized e C (P i)
    (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i) hv
  dsimp only at H
  have htrace : ∀ l : Fin 2,
      firstTrace (interiorApprox
        (FullChartSmoothBoundaryScalar.contDiffOn_scalar e C (P i)
          (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i))
        (FullChartSmoothBoundaryScalar.hasCompactSupport_scalar e C (P i)
          (surfacePlateauLocalPoisson e C P Q R ha scale g N i))) l =ᵐ[volume]
        (localFirstTrace e C P Q R ha scale g N i l : ℝ → ℝ) :=
    fun l ↦ firstTrace_surfacePlateauLocalPoisson_ae
      e C P Q R ha scale g N i l
  have hboundary :
      (∫ t, ∑ l, coefficient e C (P i) 0 l (boundaryPoint t) *
        firstTrace (interiorApprox
          (FullChartSmoothBoundaryScalar.contDiffOn_scalar e C (P i)
            (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i))
          (FullChartSmoothBoundaryScalar.hasCompactSupport_scalar e C (P i)
            (surfacePlateauLocalPoisson e C P Q R ha scale g N i))) l t *
          FullChartSmoothBoundaryScalar.scalar e C (P i) v (boundaryPoint t)) =
      ∫ t, ∑ l, coefficient e C (P i) 0 l (boundaryPoint t) *
        (localFirstTrace e C P Q R ha scale g N i l : ℝ → ℝ) t *
          FullChartSmoothBoundaryScalar.scalar e C (P i) v (boundaryPoint t) := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.2 htrace] with t ht
    apply Finset.sum_congr rfl
    intro l _
    rw [ht l]
  rw [hboundary] at H
  exact H

end SteklovLean.FullChartIntrinsicPoissonBoundaryGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.FullChartIntrinsicPoissonBoundaryGreen.firstTrace_surfacePlateauLocalPoisson_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicPoissonBoundaryGreen.firstTrace_surfacePlateauLocalPoisson_ae

/-- info: 'SteklovLean.FullChartIntrinsicPoissonBoundaryGreen.localFirstTrace_zero_off_core_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicPoissonBoundaryGreen.localFirstTrace_zero_off_core_ae

/-- info: 'SteklovLean.FullChartIntrinsicPoissonBoundaryGreen.green_surfacePlateauLocalPoisson_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicPoissonBoundaryGreen.green_surfacePlateauLocalPoisson_boundary
