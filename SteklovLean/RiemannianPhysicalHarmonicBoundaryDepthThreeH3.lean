module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthThreeEnergy

@[expose] public section

/-!
# Propagation of the depth-three boundary `H³` gain

The pure tangential state supplies the first complete local jet.  This file
begins its propagation through the symmetric local jet of each depth-two
parent and the retained equations of the other depth-three successors.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpacePairNormalGainTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits HalfSpaceWithinApprox
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceSymmetricWeakFiniteJet

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The symmetric third jet of a depth-two parent identifies the new
depth-three direction with the Hessian row index. -/
theorem RootData.DepthThreePackage.state_hessian_swap_next_row
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next j i : Fin 2) {x : CoordinatePlane} (hx : x ∈ D.core) :
    (transportedState (D.state e c z parent k next)).hessian j i x =
      (transportedState (D.state e c z parent k j)).hessian next i x := by
  change (D.state e c z parent k next).hessian j i (pairToArrow.symm x) =
    (D.state e c z parent k j).hessian next i (pairToArrow.symm x)
  rw [D.state_hessian e c z parent k next j i hx,
    D.state_hessian e c z parent k j next i hx]
  fin_cases next <;> fin_cases j <;> fin_cases i <;>
    simp [HalfSpaceBoundaryH3FiniteJet.thirdComponent]

/-- The same symmetric parent jet identifies the new depth-three direction
with the Hessian column index. -/
theorem RootData.DepthThreePackage.state_hessian_swap_next_column
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next j i : Fin 2) {x : CoordinatePlane} (hx : x ∈ D.core) :
    (transportedState (D.state e c z parent k next)).hessian j i x =
      (transportedState (D.state e c z parent k i)).hessian j next x := by
  change (D.state e c z parent k next).hessian j i (pairToArrow.symm x) =
    (D.state e c z parent k i).hessian j next (pairToArrow.symm x)
  rw [D.state_hessian e c z parent k next j i hx,
    D.state_hessian e c z parent k i j next hx]
  fin_cases next <;> fin_cases j <;> fin_cases i <;>
    simp [HalfSpaceBoundaryH3FiniteJet.thirdComponent]

/-- The complete local `H³` gain propagates from the pure tangential
state `[1,1,1]` to `[1,1,0]`.  Symmetry supplies its
tangential third column; its own retained equation supplies the two
remaining normal derivatives. -/
theorem RootData.DepthThreePackage.exists_tangentialNormalLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    let child := transportedState (D.state e c z 1 1 0)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ D.core ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
              openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
            openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 0) N (coordinateAxis 0)
            (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ Q : CoordinatePlane → ℝ,
            MemLp Q 2 (volume.restrict
              (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 0 0) Q (coordinateAxis 0)
              (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ openUpperHalfPlane) := by
  dsimp only
  let center := affine (coordinateFrame e) (-coordinateFrame e z) z
  let tangent := transportedState (D.state e c z 1 1 1)
  let child := transportedState (D.state e c z 1 1 0)
  let tangentBase := D.interiorApprox e c z 1 1 1
  let childBase := D.interiorApprox e c z 1 1 0
  obtain ⟨r₀, hr₀, A, hA, _hmixed, B, hBL, hBnormal, _Q, _hQL,
      _hQnormal⟩ := D.exists_tangentialLocalH3 e c z
  obtain ⟨S⟩ := D.exists_sourcePackage e c z
  let W := S.U ∩ data.coreCarrier ∩ D.carrier
  have hW : IsOpen W :=
    (S.U_open.inter data.coreCarrier_open).inter D.carrier_open
  have hcenterW : center ∈ W :=
    ⟨⟨S.center_mem, data.center_mem_coreCarrier⟩,
      D.center_mem_carrier⟩
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hcenterW)
  let r := min (r₀ / 8) (ε / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hrr₀ : r < r₀ / 4 := by
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrε : r < ε := by
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclosedW : closedBall center r ⊆ W := by
    intro x hx
    apply hεball
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hrε)
  have hclosedCore : closedBall center r ∩ openUpperHalfPlane ⊆
      D.core := by
    intro x hx
    exact D.carrier_upper ⟨(hclosedW hx.1).2, hx.2⟩
  let Vmix := ball center (r₀ / 2) ∩ openUpperHalfPlane
  have hrow (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.gradient 0) (tangent.hessian 0 i) (coordinateAxis i) Vmix :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox
        tangentBase 0) i).restrict inter_subset_right
  have hsymmν : tangent.hessian 1 0 =ᵐ[volume.restrict upperHalfPlane]
      tangent.hessian 0 1 :=
    HalfSpaceGreenTangentialTrace.second_symm
      (toUpperGreenW22Data tangentBase) 1 0
  have hsymmV : ∀ᵐ x ∂volume, x ∈ Vmix →
      tangent.hessian 1 0 x = tangent.hessian 0 1 x := by
    have hm := (ae_restrict_iff' measurableSet_upperHalfPlane).mp hsymmν
    filter_upwards [hm] with x hx hxV
    exact hx (HalfSpaceWithinApprox.open_upper_subset hxV.2)
  have h01B : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.hessian 0 1) B (coordinateAxis 0) Vmix :=
    (hBnormal.restrict (fun _ hx ↦ hx)).congr_ae_on hsymmV
      (.of_forall fun _ _ ↦ rfl)
  have h00B : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.hessian 0 0) B (coordinateAxis 1) Vmix :=
    WeakMixedDerivativeRecovery.recover volume (hrow 1) (hrow 0) h01B
  let H : Fin 2 → CoordinatePlane → ℝ :=
    fun i ↦ Fin.cases B (fun _ ↦ A 0) i
  have htargetV : closedBall center r ∩ openUpperHalfPlane ⊆ Vmix := by
    intro x hx
    exact ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt
      (hrr₀.trans (by linarith))), hx.2⟩
  have htan0 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) (H 0) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply (h00B.restrict htargetV).congr_on
    · intro x hx
      exact (D.state_hessian_swap_next_row
        e c z 1 1 0 1 0 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have htan1 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 1) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply ((hA 0).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩)).congr_on
    · intro x hx
      exact (D.state_hessian_swap_next_column
        e c z 1 1 0 1 1 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have hHL (i : Fin 2) : MemLp (H i) 2
      ((volume.restrict upperHalfPlane).restrict (closedBall center r)) := by
    fin_cases i
    · change MemLp B 2 ((volume.restrict upperHalfPlane).restrict
        (closedBall center r))
      have hsub : closedBall center r ∩ upperHalfPlane ⊆
          closedBall center (r₀ / 2) ∩ upperHalfPlane := by
        intro x hx
        exact ⟨closedBall_subset_closedBall (le_of_lt
          (hrr₀.trans (by linarith))) hx.1, hx.2⟩
      have hm := hBL.mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [Measure.restrict_restrict measurableSet_closedBall]
      simpa only [inter_comm] using hm
    · change MemLp (A 0) 2 ((volume.restrict upperHalfPlane).restrict
        (closedBall center r))
      exact (hA 0).1.mono_measure
        (Measure.restrict_mono (closedBall_subset_closedBall
          (by linarith [hrr₀])) le_rfl)
  have hmixed : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply (hBnormal.restrict (fun x hx ↦ ?_)).congr_on
    · intro x hx
      exact (D.state_hessian_swap_next_column
        e c z 1 1 0 1 1 (hclosedCore hx)).symm
    · intro _ _
      rfl
    · exact ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt
        (hrr₀.trans (by linarith))), hx.2⟩
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    fin_cases i
    · exact htan0
    · exact htan1
  have hhalfW : RiemannianCenteredTangentialH3Closure.centeredHalfBall
      center r ⊆ W := by
    intro x hx
    exact hclosedW (ball_subset_closedBall hx.2)
  have hplateau : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall center r,
      data.coefficientCutoff
        ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x) = 1 := by
    intro x hx
    exact data.coefficientPlateau_one x
      (data.coreCarrier_coefficientPlateau (hhalfW hx).1.2)
  have htarget : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall center r,
      (affine (coordinateFrame e) (-coordinateFrame e z)).symm x ∈
        (extChartAt I c).target := by
    intro x hx
    have hqr := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z data.center_boundary hx.1
    apply data.coefficientPlateau_chart _ hqr
    simpa only [Homeomorph.apply_symm_apply] using
      data.coreCarrier_coefficientPlateau (hhalfW hx).1.2
  let ρ : CoordinatePlane → ℝ := fun x ↦
    S.η x * P.depthThreeSource e c z 1 1 0 x
  have horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        RiemannianCenteredTangentialH3Closure.centeredHalfBall center r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, VariableEllipticWeakDivergence.flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient
              e c z data.coefficientCutoff) child.gradient i x *
              fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * φ x := by
    intro φ hφ hφc hφzero hφhalf
    have hφU : tsupport φ ∩ upperHalfPlane ⊆ S.U :=
      fun x hx ↦ (hhalfW (hφhalf hx)).1.1
    simpa only [ρ] using
      D.zeroBoundaryEquation e c z S 1 1 0 φ hφ hφc hφzero hφU
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 1 1 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 1 1 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, hclosedCore, H, ?_, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩


/-- Ordered fifth-root representative read by a depth-three state Hessian. -/
def RootData.DepthThreePackage.physicalFifthTensor
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (j parent k next r : Fin 2) : CoordinatePlane → ℝ :=
  (D.rootGradientLevelData e c z).jetData.jet j [r, next, k, parent] ∘
    pairToArrow.symm

/-- Adjacent interchange of the second and third depth directions is forced
almost everywhere by weak mixed-derivative uniqueness. -/
theorem RootData.DepthThreePackage.physicalFifthTensor_swap_k_next
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (j parent k next r : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ D.core →
      D.physicalFifthTensor e c z j parent k next r x =
        D.physicalFifthTensor e c z j parent next k r x := by
  let J := (D.rootGradientLevelData e c z).jetData
  let U := D.core
  let F : List (Fin 2) → CoordinatePlane → ℝ := fun directions ↦
    J.jet j directions ∘ pairToArrow.symm
  have hk : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [parent]) (F [k, parent]) (coordinateAxis k) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j k [parent] (by simp)
  have hn : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [parent]) (F [next, parent]) (coordinateAxis next) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j next [parent] (by simp)
  have hnk : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [k, parent]) (F [next, k, parent]) (coordinateAxis next) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j next [k, parent] (by simp)
  have hkn : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [next, parent]) (F [k, next, parent]) (coordinateAxis k) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j k [next, parent] (by simp)
  have hswap : ∀ᵐ x ∂volume, x ∈ U →
      F [next, k, parent] x = F [k, next, parent] x :=
    (WeakMixedDerivativeRecovery.recover volume hk hn hnk).unique_on
      D.core_open hkn
  have hl : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [next, k, parent]) (F [r, next, k, parent])
      (coordinateAxis r) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j r [next, k, parent] (by simp)
  have hr' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [k, next, parent]) (F [r, k, next, parent])
      (coordinateAxis r) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j r [k, next, parent] (by simp)
  have H := (hl.congr_ae_on hswap (.of_forall fun _ _ ↦ rfl)).unique_on
    D.core_open hr'
  simpa only [RootData.DepthThreePackage.physicalFifthTensor, F, U] using H

/-- Interchange of the two older depth directions also persists after the
newest direction and one Hessian direction are taken. -/
theorem RootData.DepthThreePackage.physicalFifthTensor_swap_parent_k
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (j parent k next r : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ D.core →
      D.physicalFifthTensor e c z j parent k next r x =
        D.physicalFifthTensor e c z j k parent next r x := by
  let J := (D.rootGradientLevelData e c z).jetData
  let U := D.core
  let F : List (Fin 2) → CoordinatePlane → ℝ := fun directions ↦
    J.jet j directions ∘ pairToArrow.symm
  have hp : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F []) (F [parent]) (coordinateAxis parent) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j parent [] (by simp)
  have hk : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F []) (F [k]) (coordinateAxis k) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j k [] (by simp)
  have hkp : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [parent]) (F [k, parent]) (coordinateAxis k) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j k [parent] (by simp)
  have hpk : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [k]) (F [parent, k]) (coordinateAxis parent) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j parent [k] (by simp)
  have hswap₂ : ∀ᵐ x ∂volume, x ∈ U →
      F [k, parent] x = F [parent, k] x :=
    (WeakMixedDerivativeRecovery.recover volume hp hk hkp).unique_on
      D.core_open hpk
  have hnLeft : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [k, parent]) (F [next, k, parent]) (coordinateAxis next) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j next [k, parent] (by simp)
  have hnRight : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [parent, k]) (F [next, parent, k]) (coordinateAxis next) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j next [parent, k] (by simp)
  have hswap₃ : ∀ᵐ x ∂volume, x ∈ U →
      F [next, k, parent] x = F [next, parent, k] x :=
    (hnLeft.congr_ae_on hswap₂ (.of_forall fun _ _ ↦ rfl)).unique_on
      D.core_open hnRight
  have hrLeft : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [next, k, parent]) (F [r, next, k, parent])
      (coordinateAxis r) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j r [next, k, parent] (by simp)
  have hrRight : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [next, parent, k]) (F [r, next, parent, k])
      (coordinateAxis r) U := by
    simpa only [F] using
      D.physicalRootGradientJet_weak e c z j r [next, parent, k] (by simp)
  have H := (hrLeft.congr_ae_on hswap₃ (.of_forall fun _ _ ↦ rfl)).unique_on
    D.core_open hrRight
  simpa only [RootData.DepthThreePackage.physicalFifthTensor, F, U] using H

/-- The Hessian of a depth-three state is its ordered fifth-root
representative. -/
theorem RootData.DepthThreePackage.state_hessian_eq_physicalFifthTensor
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next j r : Fin 2) (x : CoordinatePlane) :
    (transportedState (D.state e c z parent k next)).hessian j r x =
      D.physicalFifthTensor e c z j parent k next r x := by
  change (D.state e c z parent k next).hessian j r (pairToArrow.symm x) =
    (D.rootGradientLevelData e c z).jetData.jet j [r, next, k, parent]
      (pairToArrow.symm x)
  rw [(D.rootGradientLevelData e c z).top_hessian_eq
    j r [next, k, parent] (by simp)]
  fin_cases parent <;> fin_cases k <;> fin_cases next <;> rfl

/-- Swapping the two newest depth directions identifies actual state
Hessians almost everywhere on the common core. -/
theorem RootData.DepthThreePackage.state_hessian_swap_k_next
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next j r : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ D.core →
      (transportedState (D.state e c z parent k next)).hessian j r x =
        (transportedState (D.state e c z parent next k)).hessian j r x := by
  filter_upwards [D.physicalFifthTensor_swap_k_next
    e c z j parent k next r] with x hx hxU
  rw [D.state_hessian_eq_physicalFifthTensor e c z parent k next j r x,
    D.state_hessian_eq_physicalFifthTensor e c z parent next k j r x]
  exact hx hxU

/-- Swapping the two older depth directions identifies actual state Hessians
almost everywhere on the common core. -/
theorem RootData.DepthThreePackage.state_hessian_swap_parent_k
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next j r : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ D.core →
      (transportedState (D.state e c z parent k next)).hessian j r x =
        (transportedState (D.state e c z k parent next)).hessian j r x := by
  filter_upwards [D.physicalFifthTensor_swap_parent_k
    e c z j parent k next r] with x hx hxU
  rw [D.state_hessian_eq_physicalFifthTensor e c z parent k next j r x,
    D.state_hessian_eq_physicalFifthTensor e c z k parent next j r x]
  exact hx hxU


/-- The permuted one-normal state `[1,0,1]` has the same local `H³` jet as
`[1,1,0]`.  Equality of the two weak second derivatives is obtained from the
absolute depth-three jet, so the transfer is independent of representatives. -/
theorem RootData.DepthThreePackage.exists_tangentialNormalTangentialLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    let child := transportedState (D.state e c z 1 0 1)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ D.core ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
              openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
            openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 0) N (coordinateAxis 0)
            (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ Q : CoordinatePlane → ℝ,
            MemLp Q 2 (volume.restrict
              (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 0 0) Q (coordinateAxis 0)
              (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ openUpperHalfPlane) := by
  dsimp only
  let center := affine (coordinateFrame e) (-coordinateFrame e z) z
  let source := transportedState (D.state e c z 1 1 0)
  let child := transportedState (D.state e c z 1 0 1)
  obtain ⟨r, hr, hcore, H, hH, hmixed, N, hNL, hnormal,
      Q, hQL, hQnormal⟩ := D.exists_tangentialNormalLocalH3 e c z
  have heq (j i : Fin 2) : ∀ᵐ x ∂volume,
      x ∈ closedBall center r ∩ openUpperHalfPlane →
        source.hessian j i x = child.hessian j i x := by
    filter_upwards [D.state_hessian_swap_k_next
      e c z 1 1 0 j i] with x hx hxU
    exact hx (hcore hxU)
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) :=
    (hH i).2.congr_ae_on (heq 1 i) (.of_forall fun _ _ ↦ rfl)
  have hmixed' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall center r ∩ openUpperHalfPlane) :=
    hmixed.congr_ae_on (heq 1 1) (.of_forall fun _ _ ↦ rfl)
  have heqHalf : ∀ᵐ x ∂volume,
      x ∈ ball center (r / 2) ∩ openUpperHalfPlane →
        source.hessian 1 0 x = child.hessian 1 0 x := by
    filter_upwards [D.state_hessian_swap_k_next
      e c z 1 1 0 1 0] with x hx hxU
    apply hx
    apply hcore
    exact ⟨ball_subset_closedBall
      (ball_subset_ball (by linarith [hr]) hxU.1), hxU.2⟩
  have hnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) N (coordinateAxis 0)
      (ball center (r / 2) ∩ openUpperHalfPlane) :=
    hnormal.congr_ae_on heqHalf (.of_forall fun _ _ ↦ rfl)
  have heqQuarter : ∀ᵐ x ∂volume,
      x ∈ ball center (r / 4) ∩ openUpperHalfPlane →
        source.hessian 0 0 x = child.hessian 0 0 x := by
    filter_upwards [D.state_hessian_swap_k_next
      e c z 1 1 0 0 0] with x hx hxU
    apply hx
    apply hcore
    exact ⟨ball_subset_closedBall
      (ball_subset_ball (by linarith [hr]) hxU.1), hxU.2⟩
  have hQnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 0 0) Q (coordinateAxis 0)
      (ball center (r / 4) ∩ openUpperHalfPlane) :=
    hQnormal.congr_ae_on heqQuarter (.of_forall fun _ _ ↦ rfl)
  exact ⟨r, hr, hcore, H, fun i ↦ ⟨(hH i).1, htan i⟩,
    hmixed', N, hNL, hnormal', Q, hQL, hQnormal'⟩


/-- The remaining one-normal state `[0,1,1]` has the same local `H³` jet as
`[1,0,1]`.  Equality of the two weak second derivatives is obtained from the
absolute depth-three jet, so the transfer is independent of representatives. -/
theorem RootData.DepthThreePackage.exists_normalTangentialTangentialLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    let child := transportedState (D.state e c z 0 1 1)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ D.core ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
              openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
            openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 0) N (coordinateAxis 0)
            (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ Q : CoordinatePlane → ℝ,
            MemLp Q 2 (volume.restrict
              (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 0 0) Q (coordinateAxis 0)
              (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ openUpperHalfPlane) := by
  dsimp only
  let center := affine (coordinateFrame e) (-coordinateFrame e z) z
  let source := transportedState (D.state e c z 1 0 1)
  let child := transportedState (D.state e c z 0 1 1)
  obtain ⟨r, hr, hcore, H, hH, hmixed, N, hNL, hnormal,
      Q, hQL, hQnormal⟩ := D.exists_tangentialNormalTangentialLocalH3 e c z
  have heq (j i : Fin 2) : ∀ᵐ x ∂volume,
      x ∈ closedBall center r ∩ openUpperHalfPlane →
        source.hessian j i x = child.hessian j i x := by
    filter_upwards [D.state_hessian_swap_parent_k
      e c z 1 0 1 j i] with x hx hxU
    exact hx (hcore hxU)
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) :=
    (hH i).2.congr_ae_on (heq 1 i) (.of_forall fun _ _ ↦ rfl)
  have hmixed' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall center r ∩ openUpperHalfPlane) :=
    hmixed.congr_ae_on (heq 1 1) (.of_forall fun _ _ ↦ rfl)
  have heqHalf : ∀ᵐ x ∂volume,
      x ∈ ball center (r / 2) ∩ openUpperHalfPlane →
        source.hessian 1 0 x = child.hessian 1 0 x := by
    filter_upwards [D.state_hessian_swap_parent_k
      e c z 1 0 1 1 0] with x hx hxU
    apply hx
    apply hcore
    exact ⟨ball_subset_closedBall
      (ball_subset_ball (by linarith [hr]) hxU.1), hxU.2⟩
  have hnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) N (coordinateAxis 0)
      (ball center (r / 2) ∩ openUpperHalfPlane) :=
    hnormal.congr_ae_on heqHalf (.of_forall fun _ _ ↦ rfl)
  have heqQuarter : ∀ᵐ x ∂volume,
      x ∈ ball center (r / 4) ∩ openUpperHalfPlane →
        source.hessian 0 0 x = child.hessian 0 0 x := by
    filter_upwards [D.state_hessian_swap_parent_k
      e c z 1 0 1 0 0] with x hx hxU
    apply hx
    apply hcore
    exact ⟨ball_subset_closedBall
      (ball_subset_ball (by linarith [hr]) hxU.1), hxU.2⟩
  have hQnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 0 0) Q (coordinateAxis 0)
      (ball center (r / 4) ∩ openUpperHalfPlane) :=
    hQnormal.congr_ae_on heqQuarter (.of_forall fun _ _ ↦ rfl)
  exact ⟨r, hr, hcore, H, fun i ↦ ⟨(hH i).1, htan i⟩,
    hmixed', N, hNL, hnormal', Q, hQL, hQnormal'⟩


/-- The complete local `H³` gain propagates from the pure tangential
state `[0,1,1]` to `[0,1,0]`.  Symmetry supplies its
tangential third column; its own retained equation supplies the two
remaining normal derivatives. -/
theorem RootData.DepthThreePackage.exists_normalTangentialNormalLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    let child := transportedState (D.state e c z 0 1 0)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ D.core ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
              openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
            openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 0) N (coordinateAxis 0)
            (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ Q : CoordinatePlane → ℝ,
            MemLp Q 2 (volume.restrict
              (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 0 0) Q (coordinateAxis 0)
              (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ openUpperHalfPlane) := by
  dsimp only
  let center := affine (coordinateFrame e) (-coordinateFrame e z) z
  let tangent := transportedState (D.state e c z 0 1 1)
  let child := transportedState (D.state e c z 0 1 0)
  let tangentBase := D.interiorApprox e c z 0 1 1
  let childBase := D.interiorApprox e c z 0 1 0
  obtain ⟨r₀, hr₀, _hsourceCore, A, hA, _hmixed, B, hBL, hBnormal, _Q, _hQL,
      _hQnormal⟩ := D.exists_normalTangentialTangentialLocalH3 e c z
  obtain ⟨S⟩ := D.exists_sourcePackage e c z
  let W := S.U ∩ data.coreCarrier ∩ D.carrier
  have hW : IsOpen W :=
    (S.U_open.inter data.coreCarrier_open).inter D.carrier_open
  have hcenterW : center ∈ W :=
    ⟨⟨S.center_mem, data.center_mem_coreCarrier⟩,
      D.center_mem_carrier⟩
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hcenterW)
  let r := min (r₀ / 8) (ε / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hrr₀ : r < r₀ / 4 := by
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrε : r < ε := by
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclosedW : closedBall center r ⊆ W := by
    intro x hx
    apply hεball
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hrε)
  have hclosedCore : closedBall center r ∩ openUpperHalfPlane ⊆
      D.core := by
    intro x hx
    exact D.carrier_upper ⟨(hclosedW hx.1).2, hx.2⟩
  let Vmix := ball center (r₀ / 2) ∩ openUpperHalfPlane
  have hrow (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.gradient 0) (tangent.hessian 0 i) (coordinateAxis i) Vmix :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox
        tangentBase 0) i).restrict inter_subset_right
  have hsymmν : tangent.hessian 1 0 =ᵐ[volume.restrict upperHalfPlane]
      tangent.hessian 0 1 :=
    HalfSpaceGreenTangentialTrace.second_symm
      (toUpperGreenW22Data tangentBase) 1 0
  have hsymmV : ∀ᵐ x ∂volume, x ∈ Vmix →
      tangent.hessian 1 0 x = tangent.hessian 0 1 x := by
    have hm := (ae_restrict_iff' measurableSet_upperHalfPlane).mp hsymmν
    filter_upwards [hm] with x hx hxV
    exact hx (HalfSpaceWithinApprox.open_upper_subset hxV.2)
  have h01B : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.hessian 0 1) B (coordinateAxis 0) Vmix :=
    (hBnormal.restrict (fun _ hx ↦ hx)).congr_ae_on hsymmV
      (.of_forall fun _ _ ↦ rfl)
  have h00B : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.hessian 0 0) B (coordinateAxis 1) Vmix :=
    WeakMixedDerivativeRecovery.recover volume (hrow 1) (hrow 0) h01B
  let H : Fin 2 → CoordinatePlane → ℝ :=
    fun i ↦ Fin.cases B (fun _ ↦ A 0) i
  have htargetV : closedBall center r ∩ openUpperHalfPlane ⊆ Vmix := by
    intro x hx
    exact ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt
      (hrr₀.trans (by linarith))), hx.2⟩
  have htan0 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) (H 0) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply (h00B.restrict htargetV).congr_on
    · intro x hx
      exact (D.state_hessian_swap_next_row
        e c z 0 1 0 1 0 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have htan1 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 1) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply ((hA 0).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩)).congr_on
    · intro x hx
      exact (D.state_hessian_swap_next_column
        e c z 0 1 0 1 1 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have hHL (i : Fin 2) : MemLp (H i) 2
      ((volume.restrict upperHalfPlane).restrict (closedBall center r)) := by
    fin_cases i
    · change MemLp B 2 ((volume.restrict upperHalfPlane).restrict
        (closedBall center r))
      have hsub : closedBall center r ∩ upperHalfPlane ⊆
          closedBall center (r₀ / 2) ∩ upperHalfPlane := by
        intro x hx
        exact ⟨closedBall_subset_closedBall (le_of_lt
          (hrr₀.trans (by linarith))) hx.1, hx.2⟩
      have hm := hBL.mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [Measure.restrict_restrict measurableSet_closedBall]
      simpa only [inter_comm] using hm
    · change MemLp (A 0) 2 ((volume.restrict upperHalfPlane).restrict
        (closedBall center r))
      exact (hA 0).1.mono_measure
        (Measure.restrict_mono (closedBall_subset_closedBall
          (by linarith [hrr₀])) le_rfl)
  have hmixed : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply (hBnormal.restrict (fun x hx ↦ ?_)).congr_on
    · intro x hx
      exact (D.state_hessian_swap_next_column
        e c z 0 1 0 1 1 (hclosedCore hx)).symm
    · intro _ _
      rfl
    · exact ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt
        (hrr₀.trans (by linarith))), hx.2⟩
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    fin_cases i
    · exact htan0
    · exact htan1
  have hhalfW : RiemannianCenteredTangentialH3Closure.centeredHalfBall
      center r ⊆ W := by
    intro x hx
    exact hclosedW (ball_subset_closedBall hx.2)
  have hplateau : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall center r,
      data.coefficientCutoff
        ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x) = 1 := by
    intro x hx
    exact data.coefficientPlateau_one x
      (data.coreCarrier_coefficientPlateau (hhalfW hx).1.2)
  have htarget : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall center r,
      (affine (coordinateFrame e) (-coordinateFrame e z)).symm x ∈
        (extChartAt I c).target := by
    intro x hx
    have hqr := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z data.center_boundary hx.1
    apply data.coefficientPlateau_chart _ hqr
    simpa only [Homeomorph.apply_symm_apply] using
      data.coreCarrier_coefficientPlateau (hhalfW hx).1.2
  let ρ : CoordinatePlane → ℝ := fun x ↦
    S.η x * P.depthThreeSource e c z 0 1 0 x
  have horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        RiemannianCenteredTangentialH3Closure.centeredHalfBall center r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, VariableEllipticWeakDivergence.flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient
              e c z data.coefficientCutoff) child.gradient i x *
              fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * φ x := by
    intro φ hφ hφc hφzero hφhalf
    have hφU : tsupport φ ∩ upperHalfPlane ⊆ S.U :=
      fun x hx ↦ (hhalfW (hφhalf hx)).1.1
    simpa only [ρ] using
      D.zeroBoundaryEquation e c z S 0 1 0 φ hφ hφc hφzero hφU
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 0 1 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 0 1 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, hclosedCore, H, ?_, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩




/-- The two-normal state `[0,0,1]` inherits the local `H³` jet of
`[0,1,0]`.  Equality of the two weak second derivatives is obtained from the
absolute depth-three jet, so the transfer is independent of representatives. -/
theorem RootData.DepthThreePackage.exists_normalNormalTangentialLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    let child := transportedState (D.state e c z 0 0 1)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ D.core ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
              openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
            openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 0) N (coordinateAxis 0)
            (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ Q : CoordinatePlane → ℝ,
            MemLp Q 2 (volume.restrict
              (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 0 0) Q (coordinateAxis 0)
              (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ openUpperHalfPlane) := by
  dsimp only
  let center := affine (coordinateFrame e) (-coordinateFrame e z) z
  let source := transportedState (D.state e c z 0 1 0)
  let child := transportedState (D.state e c z 0 0 1)
  obtain ⟨r, hr, hcore, H, hH, hmixed, N, hNL, hnormal,
      Q, hQL, hQnormal⟩ := D.exists_normalTangentialNormalLocalH3 e c z
  have heq (j i : Fin 2) : ∀ᵐ x ∂volume,
      x ∈ closedBall center r ∩ openUpperHalfPlane →
        source.hessian j i x = child.hessian j i x := by
    filter_upwards [D.state_hessian_swap_k_next
      e c z 0 1 0 j i] with x hx hxU
    exact hx (hcore hxU)
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) :=
    (hH i).2.congr_ae_on (heq 1 i) (.of_forall fun _ _ ↦ rfl)
  have hmixed' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall center r ∩ openUpperHalfPlane) :=
    hmixed.congr_ae_on (heq 1 1) (.of_forall fun _ _ ↦ rfl)
  have heqHalf : ∀ᵐ x ∂volume,
      x ∈ ball center (r / 2) ∩ openUpperHalfPlane →
        source.hessian 1 0 x = child.hessian 1 0 x := by
    filter_upwards [D.state_hessian_swap_k_next
      e c z 0 1 0 1 0] with x hx hxU
    apply hx
    apply hcore
    exact ⟨ball_subset_closedBall
      (ball_subset_ball (by linarith [hr]) hxU.1), hxU.2⟩
  have hnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) N (coordinateAxis 0)
      (ball center (r / 2) ∩ openUpperHalfPlane) :=
    hnormal.congr_ae_on heqHalf (.of_forall fun _ _ ↦ rfl)
  have heqQuarter : ∀ᵐ x ∂volume,
      x ∈ ball center (r / 4) ∩ openUpperHalfPlane →
        source.hessian 0 0 x = child.hessian 0 0 x := by
    filter_upwards [D.state_hessian_swap_k_next
      e c z 0 1 0 0 0] with x hx hxU
    apply hx
    apply hcore
    exact ⟨ball_subset_closedBall
      (ball_subset_ball (by linarith [hr]) hxU.1), hxU.2⟩
  have hQnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 0 0) Q (coordinateAxis 0)
      (ball center (r / 4) ∩ openUpperHalfPlane) :=
    hQnormal.congr_ae_on heqQuarter (.of_forall fun _ _ ↦ rfl)
  exact ⟨r, hr, hcore, H, fun i ↦ ⟨(hH i).1, htan i⟩,
    hmixed', N, hNL, hnormal', Q, hQL, hQnormal'⟩



/-- The two-normal state `[1,0,0]` inherits the local `H³` jet of
`[0,1,0]`.  Equality of the two weak second derivatives is obtained from the
absolute depth-three jet, so the transfer is independent of representatives. -/
theorem RootData.DepthThreePackage.exists_tangentialNormalNormalLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    let child := transportedState (D.state e c z 1 0 0)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ D.core ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
              openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
            openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 0) N (coordinateAxis 0)
            (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ Q : CoordinatePlane → ℝ,
            MemLp Q 2 (volume.restrict
              (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 0 0) Q (coordinateAxis 0)
              (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ openUpperHalfPlane) := by
  dsimp only
  let center := affine (coordinateFrame e) (-coordinateFrame e z) z
  let source := transportedState (D.state e c z 0 1 0)
  let child := transportedState (D.state e c z 1 0 0)
  obtain ⟨r, hr, hcore, H, hH, hmixed, N, hNL, hnormal,
      Q, hQL, hQnormal⟩ := D.exists_normalTangentialNormalLocalH3 e c z
  have heq (j i : Fin 2) : ∀ᵐ x ∂volume,
      x ∈ closedBall center r ∩ openUpperHalfPlane →
        source.hessian j i x = child.hessian j i x := by
    filter_upwards [D.state_hessian_swap_parent_k
      e c z 0 1 0 j i] with x hx hxU
    exact hx (hcore hxU)
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) :=
    (hH i).2.congr_ae_on (heq 1 i) (.of_forall fun _ _ ↦ rfl)
  have hmixed' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall center r ∩ openUpperHalfPlane) :=
    hmixed.congr_ae_on (heq 1 1) (.of_forall fun _ _ ↦ rfl)
  have heqHalf : ∀ᵐ x ∂volume,
      x ∈ ball center (r / 2) ∩ openUpperHalfPlane →
        source.hessian 1 0 x = child.hessian 1 0 x := by
    filter_upwards [D.state_hessian_swap_parent_k
      e c z 0 1 0 1 0] with x hx hxU
    apply hx
    apply hcore
    exact ⟨ball_subset_closedBall
      (ball_subset_ball (by linarith [hr]) hxU.1), hxU.2⟩
  have hnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) N (coordinateAxis 0)
      (ball center (r / 2) ∩ openUpperHalfPlane) :=
    hnormal.congr_ae_on heqHalf (.of_forall fun _ _ ↦ rfl)
  have heqQuarter : ∀ᵐ x ∂volume,
      x ∈ ball center (r / 4) ∩ openUpperHalfPlane →
        source.hessian 0 0 x = child.hessian 0 0 x := by
    filter_upwards [D.state_hessian_swap_parent_k
      e c z 0 1 0 0 0] with x hx hxU
    apply hx
    apply hcore
    exact ⟨ball_subset_closedBall
      (ball_subset_ball (by linarith [hr]) hxU.1), hxU.2⟩
  have hQnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 0 0) Q (coordinateAxis 0)
      (ball center (r / 4) ∩ openUpperHalfPlane) :=
    hQnormal.congr_ae_on heqQuarter (.of_forall fun _ _ ↦ rfl)
  exact ⟨r, hr, hcore, H, fun i ↦ ⟨(hH i).1, htan i⟩,
    hmixed', N, hNL, hnormal', Q, hQL, hQnormal'⟩




/-- The complete local `H³` gain propagates from the pure tangential
state `[0,0,1]` to `[0,0,0]`.  Symmetry supplies its
tangential third column; its own retained equation supplies the two
remaining normal derivatives. -/
theorem RootData.DepthThreePackage.exists_normalNormalNormalLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    let child := transportedState (D.state e c z 0 0 0)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ D.core ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
              openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
            openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 0) N (coordinateAxis 0)
            (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
              (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ Q : CoordinatePlane → ℝ,
            MemLp Q 2 (volume.restrict
              (closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 0 0) Q (coordinateAxis 0)
              (ball (affine (coordinateFrame e) (-coordinateFrame e z) z)
                (r / 4) ∩ openUpperHalfPlane) := by
  dsimp only
  let center := affine (coordinateFrame e) (-coordinateFrame e z) z
  let tangent := transportedState (D.state e c z 0 0 1)
  let child := transportedState (D.state e c z 0 0 0)
  let tangentBase := D.interiorApprox e c z 0 0 1
  let childBase := D.interiorApprox e c z 0 0 0
  obtain ⟨r₀, hr₀, _hsourceCore, A, hA, _hmixed, B, hBL, hBnormal, _Q, _hQL,
      _hQnormal⟩ := D.exists_normalNormalTangentialLocalH3 e c z
  obtain ⟨S⟩ := D.exists_sourcePackage e c z
  let W := S.U ∩ data.coreCarrier ∩ D.carrier
  have hW : IsOpen W :=
    (S.U_open.inter data.coreCarrier_open).inter D.carrier_open
  have hcenterW : center ∈ W :=
    ⟨⟨S.center_mem, data.center_mem_coreCarrier⟩,
      D.center_mem_carrier⟩
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hcenterW)
  let r := min (r₀ / 8) (ε / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hrr₀ : r < r₀ / 4 := by
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrε : r < ε := by
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclosedW : closedBall center r ⊆ W := by
    intro x hx
    apply hεball
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hrε)
  have hclosedCore : closedBall center r ∩ openUpperHalfPlane ⊆
      D.core := by
    intro x hx
    exact D.carrier_upper ⟨(hclosedW hx.1).2, hx.2⟩
  let Vmix := ball center (r₀ / 2) ∩ openUpperHalfPlane
  have hrow (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.gradient 0) (tangent.hessian 0 i) (coordinateAxis i) Vmix :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox
        tangentBase 0) i).restrict inter_subset_right
  have hsymmν : tangent.hessian 1 0 =ᵐ[volume.restrict upperHalfPlane]
      tangent.hessian 0 1 :=
    HalfSpaceGreenTangentialTrace.second_symm
      (toUpperGreenW22Data tangentBase) 1 0
  have hsymmV : ∀ᵐ x ∂volume, x ∈ Vmix →
      tangent.hessian 1 0 x = tangent.hessian 0 1 x := by
    have hm := (ae_restrict_iff' measurableSet_upperHalfPlane).mp hsymmν
    filter_upwards [hm] with x hx hxV
    exact hx (HalfSpaceWithinApprox.open_upper_subset hxV.2)
  have h01B : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.hessian 0 1) B (coordinateAxis 0) Vmix :=
    (hBnormal.restrict (fun _ hx ↦ hx)).congr_ae_on hsymmV
      (.of_forall fun _ _ ↦ rfl)
  have h00B : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.hessian 0 0) B (coordinateAxis 1) Vmix :=
    WeakMixedDerivativeRecovery.recover volume (hrow 1) (hrow 0) h01B
  let H : Fin 2 → CoordinatePlane → ℝ :=
    fun i ↦ Fin.cases B (fun _ ↦ A 0) i
  have htargetV : closedBall center r ∩ openUpperHalfPlane ⊆ Vmix := by
    intro x hx
    exact ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt
      (hrr₀.trans (by linarith))), hx.2⟩
  have htan0 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) (H 0) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply (h00B.restrict htargetV).congr_on
    · intro x hx
      exact (D.state_hessian_swap_next_row
        e c z 0 0 0 1 0 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have htan1 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 1) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply ((hA 0).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩)).congr_on
    · intro x hx
      exact (D.state_hessian_swap_next_column
        e c z 0 0 0 1 1 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have hHL (i : Fin 2) : MemLp (H i) 2
      ((volume.restrict upperHalfPlane).restrict (closedBall center r)) := by
    fin_cases i
    · change MemLp B 2 ((volume.restrict upperHalfPlane).restrict
        (closedBall center r))
      have hsub : closedBall center r ∩ upperHalfPlane ⊆
          closedBall center (r₀ / 2) ∩ upperHalfPlane := by
        intro x hx
        exact ⟨closedBall_subset_closedBall (le_of_lt
          (hrr₀.trans (by linarith))) hx.1, hx.2⟩
      have hm := hBL.mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [Measure.restrict_restrict measurableSet_closedBall]
      simpa only [inter_comm] using hm
    · change MemLp (A 0) 2 ((volume.restrict upperHalfPlane).restrict
        (closedBall center r))
      exact (hA 0).1.mono_measure
        (Measure.restrict_mono (closedBall_subset_closedBall
          (by linarith [hrr₀])) le_rfl)
  have hmixed : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply (hBnormal.restrict (fun x hx ↦ ?_)).congr_on
    · intro x hx
      exact (D.state_hessian_swap_next_column
        e c z 0 0 0 1 1 (hclosedCore hx)).symm
    · intro _ _
      rfl
    · exact ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt
        (hrr₀.trans (by linarith))), hx.2⟩
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    fin_cases i
    · exact htan0
    · exact htan1
  have hhalfW : RiemannianCenteredTangentialH3Closure.centeredHalfBall
      center r ⊆ W := by
    intro x hx
    exact hclosedW (ball_subset_closedBall hx.2)
  have hplateau : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall center r,
      data.coefficientCutoff
        ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x) = 1 := by
    intro x hx
    exact data.coefficientPlateau_one x
      (data.coreCarrier_coefficientPlateau (hhalfW hx).1.2)
  have htarget : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall center r,
      (affine (coordinateFrame e) (-coordinateFrame e z)).symm x ∈
        (extChartAt I c).target := by
    intro x hx
    have hqr := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z data.center_boundary hx.1
    apply data.coefficientPlateau_chart _ hqr
    simpa only [Homeomorph.apply_symm_apply] using
      data.coreCarrier_coefficientPlateau (hhalfW hx).1.2
  let ρ : CoordinatePlane → ℝ := fun x ↦
    S.η x * P.depthThreeSource e c z 0 0 0 x
  have horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        RiemannianCenteredTangentialH3Closure.centeredHalfBall center r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, VariableEllipticWeakDivergence.flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient
              e c z data.coefficientCutoff) child.gradient i x *
              fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * φ x := by
    intro φ hφ hφc hφzero hφhalf
    have hφU : tsupport φ ∩ upperHalfPlane ⊆ S.U :=
      fun x hx ↦ (hhalfW (hφhalf hx)).1.1
    simpa only [ρ] using
      D.zeroBoundaryEquation e c z S 0 0 0 φ hφ hφc hφzero hφU
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 0 0 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 0 0 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, hclosedCore, H, ?_, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩







/-- Every depth-three state now carries both finite-jet interfaces required
to construct the common depth-four reflected package. -/
theorem RootData.DepthThreePackage.exists_stateLocalFiniteJets
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    let child := transportedState (D.state e c z parent k next)
    ∃ (r : ℝ) (H : Fin 2 → CoordinatePlane → ℝ)
        (N Q : CoordinatePlane → ℝ),
      0 < r ∧
      let K := closedBall
        (affine (coordinateFrame e) (-coordinateFrame e z) z) (r / 4) ∩
          upperHalfPlane
      let V := ball
        (affine (coordinateFrame e) (-coordinateFrame e z) z) (r / 4) ∩
          openUpperHalfPlane
      Nonempty (LocalUpperWeakFiniteJet 3 V
        (boundaryJet child.value child.gradient child.hessian
          (fun i ↦ K.indicator (H i)) (K.indicator N) (K.indicator Q))) ∧
      Nonempty (SymmetricUpperWeakFiniteJet 3 V) := by
  dsimp only
  fin_cases parent <;> fin_cases k <;> fin_cases next
  · let child := transportedState (D.state e c z 0 0 0)
    let base := D.interiorApprox e c z 0 0 0
    obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
        Q, hQL, hQnormal⟩ := D.exists_normalNormalNormalLocalH3 e c z
    refine ⟨r, H, N, Q, hr, ?_, ?_⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hmixed hNL hnormal hQL hQnormal⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hNL hnormal hQL hQnormal⟩
  · let child := transportedState (D.state e c z 0 0 1)
    let base := D.interiorApprox e c z 0 0 1
    obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
        Q, hQL, hQnormal⟩ := D.exists_normalNormalTangentialLocalH3 e c z
    refine ⟨r, H, N, Q, hr, ?_, ?_⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hmixed hNL hnormal hQL hQnormal⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hNL hnormal hQL hQnormal⟩
  · let child := transportedState (D.state e c z 0 1 0)
    let base := D.interiorApprox e c z 0 1 0
    obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
        Q, hQL, hQnormal⟩ := D.exists_normalTangentialNormalLocalH3 e c z
    refine ⟨r, H, N, Q, hr, ?_, ?_⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hmixed hNL hnormal hQL hQnormal⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hNL hnormal hQL hQnormal⟩
  · let child := transportedState (D.state e c z 0 1 1)
    let base := D.interiorApprox e c z 0 1 1
    obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
        Q, hQL, hQnormal⟩ := D.exists_normalTangentialTangentialLocalH3 e c z
    refine ⟨r, H, N, Q, hr, ?_, ?_⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hmixed hNL hnormal hQL hQnormal⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hNL hnormal hQL hQnormal⟩
  · let child := transportedState (D.state e c z 1 0 0)
    let base := D.interiorApprox e c z 1 0 0
    obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
        Q, hQL, hQnormal⟩ := D.exists_tangentialNormalNormalLocalH3 e c z
    refine ⟨r, H, N, Q, hr, ?_, ?_⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hmixed hNL hnormal hQL hQnormal⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hNL hnormal hQL hQnormal⟩
  · let child := transportedState (D.state e c z 1 0 1)
    let base := D.interiorApprox e c z 1 0 1
    obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
        Q, hQL, hQnormal⟩ := D.exists_tangentialNormalTangentialLocalH3 e c z
    refine ⟨r, H, N, Q, hr, ?_, ?_⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hmixed hNL hnormal hQL hQnormal⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hNL hnormal hQL hQnormal⟩
  · let child := transportedState (D.state e c z 1 1 0)
    let base := D.interiorApprox e c z 1 1 0
    obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
        Q, hQL, hQnormal⟩ := D.exists_tangentialNormalLocalH3 e c z
    refine ⟨r, H, N, Q, hr, ?_, ?_⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hmixed hNL hnormal hQL hQnormal⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hNL hnormal hQL hQnormal⟩
  · exact D.exists_tangentialLocalFiniteJets e c z


end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.state_hessian_swap_next_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.state_hessian_swap_next_row

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.state_hessian_swap_next_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.state_hessian_swap_next_column

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.exists_stateLocalFiniteJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.exists_stateLocalFiniteJets

end AxiomCheck
