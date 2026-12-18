module

public import SteklovLean.RiemannianSourcedBoundaryBootstrap

@[expose] public section

/-!
# The initial H³ family of the actual finite-reflected state

Finite reflection of a depth-three physical jet already has global weak
links through order three. This constructs the initial bootstrap family
for that exact state, including the pair-coordinate round trip.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceFiniteReflectionExtension HalfSpaceFiniteReflectionSeam
open HalfSpaceFiniteWeakGreenJet HalfSpaceLocalWeakFiniteJet
open HalfSpaceUpperGreenGlobalWeakState HalfSpaceUpperGreenRetainedEquation
open HalfSpacePairNormalGainTransport HalfSpaceBoundaryH3FiniteJet
open HalfSpaceGlobalWeakH2InteriorApprox
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A genuine reflected depth-three jet supplies the whole order-zero H³
family. The family reads precisely the reflected scalar, gradient and
Hessian used by the sourced equation, without an extra regularity premise. -/
def reflectedSeedFamily
    {V : Set CoordinatePlane} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet 3 V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (U : Set CoordinatePlane) (center : CoordinatePlane) :
    BoundaryFiniteJetFamily 0
      (transportedLevel (FiniteGradientLevelData.base
        (U := pairToArrow.symm '' U)
        (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV []
          (by norm_num)))).level) center := by
  let green := (data.toCompact chi hchi hchic hchiV).toUpperGreenFiniteJet
  let state := ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV [] (by norm_num)
  let base := toInteriorApprox state
    (ofLocalUpperWeakFiniteJet_value_hasCompactSupport data chi hchi hchic hchiV
      [] (by norm_num))
  let H := fun i : Fin 2 ↦ extendJet 3 (localizedJet chi jet) [1, i, 1]
  let N := extendJet 3 (localizedJet chi jet) [0, 0, 1]
  let P := extendJet 3 (localizedJet chi jet) [0, 0, 0]
  have hHL (i : Fin 2) : MemLp (H i) 2 volume :=
    extendJet_memLp green [1, i, 1] (by norm_num)
  have hNL : MemLp N 2 volume := extendJet_memLp green [0, 0, 1] (by norm_num)
  have hPL : MemLp P 2 volume := extendJet_memLp green [0, 0, 0] (by norm_num)
  have hH (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (state.hessian 1 i) (H i) (coordinateAxis 1) univ :=
    global_weak_link_locallyL2 green [i, 1] 1 (by norm_num)
  have hH0 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (state.hessian 1 1) (H 0) (coordinateAxis 0) univ :=
    WeakMixedDerivativeRecovery.recover volume
      (global_weak_link_locallyL2 green [1] 0 (by norm_num))
      (global_weak_link_locallyL2 green [1] 1 (by norm_num)) (hH 0)
  have hN : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (state.hessian 1 0) N (coordinateAxis 0) univ :=
    global_weak_link_locallyL2 green [0, 1] 0 (by norm_num)
  have hP : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (state.hessian 0 0) P (coordinateAxis 0) univ :=
    global_weak_link_locallyL2 green [0, 0] 0 (by norm_num)
  refine { radius := fun _ ↦ 1
           H := fun _ ↦ H
           N := fun _ ↦ N
           Q := fun _ ↦ P
           radius_pos := fun _ ↦ by norm_num
           localJet := ?_
           symmetricJet := ?_ }
  · intro word
    simpa only [transportedLevel, FiniteGradientLevelData.base,
      transportedState_pairState] using of_fourBoundaryDerivatives base center 1 (by norm_num) H N P
      (fun i ↦ ((hHL i).restrict upperHalfPlane).restrict _)
      (fun i ↦ (hH i).restrict (subset_univ _))
      (hH0.restrict (subset_univ _)) (hNL.restrict _)
      (hN.restrict (subset_univ _)) (hPL.restrict _)
      (hP.restrict (subset_univ _))
  · intro word
    exact symmetricOf_fourBoundaryDerivatives base center 1 (by norm_num) H N P
      (fun i ↦ ((hHL i).restrict upperHalfPlane).restrict _)
      (fun i ↦ (hH i).restrict (subset_univ _))
      (hNL.restrict _) (hN.restrict (subset_univ _))
      (hPL.restrict _) (hP.restrict (subset_univ _))

/-- The reflected scalar keeps the zero Dirichlet trace of the original
physical H² representative. Compare the two normal Green identities on the
upper half-plane; no statement about the lower extension's boundary values
is assumed. -/
theorem reflectedSeed_valueTrace_zero
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hzero : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {H : Fin 2 → CoordinatePlane → ℝ} {N P : CoordinatePlane → ℝ}
    {V : Set CoordinatePlane}
    (data : LocalUpperWeakFiniteJet 3 V (boundaryJet f g h H N P))
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V) :
    valueTrace (toInteriorApprox
      (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV [] (by norm_num))
      (ofLocalUpperWeakFiniteJet_value_hasCompactSupport data chi hchi hchic hchiV
        [] (by norm_num))) =ᵐ[volume] (0 : ℝ → ℝ) := by
  let state := ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV [] (by norm_num)
  let A := toInteriorApprox state
    (ofLocalUpperWeakFiniteJet_value_hasCompactSupport data chi hchi hchic hchiV
      [] (by norm_num))
  let Q := HalfSpaceBoundaryLimits.toUpperGreenW22Data base
  let Qchi := HalfSpaceGreenCompactCutoff.of_compact Q chi hchi hchic
  have htrace : valueTrace A =ᵐ[volume] Qchi.valueTrace := by
    have eqtrace := HalfSpaceTraceLocality.trace_ae_eq_on_of_green
      ((HalfSpaceBoundaryLimits.toUpperGreenW22Data A).valueTrace_memLp)
      Qchi.valueTrace_memLp
      (fun φ hφ hφc ↦ by
        have hgreen := (HalfSpaceBoundaryLimits.toUpperGreenW22Data A).firstGreen
          0 φ hφ hφc
        simpa only [ite_true] using hgreen)
      (fun φ hφ hφc ↦ by
        have hgreen := Qchi.firstGreen 0 φ hφ hφc
        simpa only [ite_true] using hgreen)
      isOpen_univ
      (by
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro _
        have heq := ofLocalUpperWeakFiniteJet_eq_on_upper data chi hchi hchic
          hchiV [] (by norm_num) hx
        change state.value x = HalfSpaceGreenMultiplier.mulValue chi f x
        rw [heq.1]
        simp [localizedJet,
          WeakCompactLinearExpression.CompactLinearExpr.cutoffJetExpression,
          WeakCompactLinearExpression.CompactLinearExpr.eval, boundaryJet,
          HalfSpaceGreenMultiplier.mulValue,
          WeakCompactLinearExpression.CompactLinearExpr.iteratedDirectionalDerivative])
      (by
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro _
        have heq := ofLocalUpperWeakFiniteJet_eq_on_upper data chi hchi hchic
          hchiV [] (by norm_num) hx
        change state.gradient 0 x = HalfSpaceGreenMultiplier.mulFirst chi f g 0 x
        rw [heq.2.1 0]
        simp [localizedJet,
          WeakCompactLinearExpression.CompactLinearExpr.cutoffJetExpression,
          WeakCompactLinearExpression.CompactLinearExpr.iteratedDirectionalDerivative,
          WeakCompactLinearExpression.CompactLinearExpr.directionalDerivative,
          WeakCompactLinearExpression.CompactLinearExpr.eval, boundaryJet,
          HalfSpaceGreenMultiplier.mulFirst])
    exact eqtrace.mono fun t ht ↦ ht (mem_univ _)
  apply htrace.trans
  filter_upwards [hzero] with t ht
  change chi (boundaryPoint t) * valueTrace base t = 0
  simp [ht]

/-- The order-zero trace invariant is inherited from the original physical
Dirichlet data, including the exact pair-coordinate round trip. -/
theorem reflectedSeedTrace
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hzero : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {H : Fin 2 → CoordinatePlane → ℝ} {N P : CoordinatePlane → ℝ}
    {V : Set CoordinatePlane}
    (data : LocalUpperWeakFiniteJet 3 V (boundaryJet f g h H N P))
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (U : Set CoordinatePlane) :
    TangentialTraceInvariant 0
      (transportedLevel (FiniteGradientLevelData.base
        (U := pairToArrow.symm '' U)
        (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV []
          (by norm_num)))).level) := by
  change TangentialTraceInvariant 0
    { state := fun _ ↦ transportedState (pairState
        (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV [] (by norm_num))) }
  simp only [transportedState_pairState]
  exact { compact := ofLocalUpperWeakFiniteJet_value_hasCompactSupport
            data chi hchi hchic hchiV [] (by norm_num)
          zero := reflectedSeed_valueTrace_zero base hzero data chi hchi hchic hchiV }

/-- Start the sourced recursion directly from a physical finite H³ jet and
its H² zero trace. The reflected H³ family and trace invariant are built
here, rather than supplied by the caller. -/
theorem BoundaryRegularityStage.exists_of_sourced_boundaryJet
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hzero : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {H : Fin 2 → CoordinatePlane → ℝ} {N P : CoordinatePlane → ℝ}
    {V U : Set CoordinatePlane}
    (data : LocalUpperWeakFiniteJet 3 V (boundaryJet f g h H N P))
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hUupper : U ⊆ openUpperHalfPlane)
    (hplateau : ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ha : ∀ i j, ContinuousOn (a i j) U)
    (s : CoordinatePlane → ℝ)
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    (hequation : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      (∫ x in upperHalfPlane,
        ∑ i, VariableEllipticWeakDivergence.flux a g i x *
          fderiv ℝ phi x (coordinateAxis i)) =
          ∫ x in upperHalfPlane, s x * phi x)
    {W : Set CoordinatePlane} {center : CoordinatePlane}
    (hW : IsOpen W) (hcenter : center ∈ W)
    (hWU : W ∩ openUpperHalfPlane ⊆ U) :
    Nonempty (BoundaryRegularityStage 0 a
      (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV []
        (by norm_num))) center) := by
  exact BoundaryRegularityStage.exists_zero
    (BoundaryExpressionLevelInvariant.ofSourcedUpperIdentity data chi hchi hchic
      hchiV [] (by norm_num) a hUupper hplateau ha s hs hsc hequation)
    (reflectedSeedFamily data chi hchi hchic hchiV U center)
    (reflectedSeedTrace base hzero data chi hchi hchic hchiV U)
    hW hcenter hWU

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.reflectedSeedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.reflectedSeedFamily

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.reflectedSeed_valueTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.reflectedSeed_valueTrace_zero

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.reflectedSeedTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.reflectedSeedTrace

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryRegularityStage.exists_of_sourced_boundaryJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryRegularityStage.exists_of_sourced_boundaryJet
