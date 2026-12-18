module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthTwoEnergy

@[expose] public section

/-!
# Propagation of the depth-two boundary `H³` gain

The pure tangential grandchild supplies the first complete fifth-order
local layer of the original scalar.  Before using the retained equations
for the other grandchildren, we record the representative-independent
commutation statement which identifies the two orders of the parent and
child directions.  The proof uses weak mixed-derivative recovery and
uniqueness twice; no pointwise choice of a symmetric higher derivative is
assumed.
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
open VariableEllipticWeakJetLevel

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

/-- Swapping the two depth-two direction choices does not change the next
physical weak derivative.  This is an AE conclusion forced by uniqueness,
rather than an equality imposed on the chosen representatives. -/
theorem RootData.DepthTwoPackage.physicalFourthTensor_swap_parent_child
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (j parent k r : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ P.commonCore →
      P.physicalFourthTensor e c z j parent k r x =
        P.physicalFourthTensor e c z j k parent r x := by
  let J := (P.rootGradientLevelData e c z).jetData
  let U := P.commonCore
  let F : List (Fin 2) → CoordinatePlane → ℝ := fun directions ↦
    J.jet j directions ∘ pairToArrow.symm
  have hp : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F []) (F [parent]) (coordinateAxis parent) U := by
    simpa only [F] using
      P.physicalRootGradientJet_weak e c z j parent [] (by simp)
  have hk : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F []) (F [k]) (coordinateAxis k) U := by
    simpa only [F] using
      P.physicalRootGradientJet_weak e c z j k [] (by simp)
  have hkp : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [parent]) (F [k, parent]) (coordinateAxis k) U := by
    simpa only [F] using
      P.physicalRootGradientJet_weak e c z j k [parent] (by simp)
  have hpk : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [k]) (F [parent, k]) (coordinateAxis parent) U := by
    simpa only [F] using
      P.physicalRootGradientJet_weak e c z j parent [k] (by simp)
  have hswap : ∀ᵐ x ∂volume, x ∈ U →
      F [k, parent] x = F [parent, k] x :=
    (WeakMixedDerivativeRecovery.recover volume hp hk hkp).unique_on
      P.commonCore_open hpk
  have hleft : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [k, parent]) (F [r, k, parent]) (coordinateAxis r) U := by
    simpa only [F] using
      P.physicalRootGradientJet_weak e c z j r [k, parent] (by simp)
  have hright : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F [parent, k]) (F [r, parent, k]) (coordinateAxis r) U := by
    simpa only [F] using
      P.physicalRootGradientJet_weak e c z j r [parent, k] (by simp)
  have hderiv : ∀ᵐ x ∂volume, x ∈ U →
      F [r, k, parent] x = F [r, parent, k] x :=
    (hleft.congr_ae_on hswap (.of_forall fun _ _ ↦ rfl)).unique_on
      P.commonCore_open hright
  simpa only [RootData.DepthTwoPackage.physicalFourthTensor, F, U] using hderiv

/-- The Hessian of a selected grandchild is exactly the corresponding
ordered fourth-root representative. -/
theorem RootData.DepthTwoPackage.grandchild_hessian_eq_physicalFourthTensor
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k j r : Fin 2)
    (x : CoordinatePlane) :
    (transportedState (P.state e c z parent k)).hessian j r x =
      P.physicalFourthTensor e c z j parent k r x := by
  change (P.state e c z parent k).hessian j r (pairToArrow.symm x) =
    (P.rootGradientLevelData e c z).jetData.jet j [r, k, parent]
      (pairToArrow.symm x)
  rw [(P.rootGradientLevelData e c z).top_hessian_eq
    j r [k, parent] (by simp)]
  fin_cases parent <;> fin_cases k <;> rfl

/-- Consequently, swapping the parent and child choices identifies the
actual grandchild Hessians almost everywhere on the common physical core. -/
theorem RootData.DepthTwoPackage.grandchild_hessian_swap_parent_child
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k j r : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ P.commonCore →
      (transportedState (P.state e c z parent k)).hessian j r x =
        (transportedState (P.state e c z k parent)).hessian j r x := by
  filter_upwards [P.physicalFourthTensor_swap_parent_child
    e c z j parent k r] with x hx hxU
  rw [P.grandchild_hessian_eq_physicalFourthTensor e c z parent k j r x,
    P.grandchild_hessian_eq_physicalFourthTensor e c z k parent j r x]
  exact hx hxU

/-- On the physical core, the symmetric third jet of either first-level
parent identifies the grandchild direction with the Hessian row index. -/
theorem RootData.DepthTwoPackage.grandchild_hessian_swap_child_row
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k j i : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ P.commonCore) :
    (transportedState (P.state e c z parent k)).hessian j i x =
      (transportedState (P.state e c z parent j)).hessian k i x := by
  change (P.state e c z parent k).hessian j i (pairToArrow.symm x) =
    (P.state e c z parent j).hessian k i (pairToArrow.symm x)
  fin_cases parent
  · change (P.normal.state e c z k).hessian j i (pairToArrow.symm x) =
      (P.normal.state e c z j).hessian k i (pairToArrow.symm x)
    rw [P.normal.state_hessian e c z k j i hx.1,
      P.normal.state_hessian e c z j k i hx.1]
    fin_cases k <;> fin_cases j <;> fin_cases i <;>
      simp [HalfSpaceBoundaryH3FiniteJet.thirdComponent]
  · change (P.tangential.state e c z k).hessian j i (pairToArrow.symm x) =
      (P.tangential.state e c z j).hessian k i (pairToArrow.symm x)
    rw [P.tangential.state_hessian e c z k j i hx.2,
      P.tangential.state_hessian e c z j k i hx.2]
    fin_cases k <;> fin_cases j <;> fin_cases i <;>
      simp [HalfSpaceBoundaryH3FiniteJet.thirdComponent]

/-- The same symmetric parent jet identifies the grandchild direction with
the Hessian column index. -/
theorem RootData.DepthTwoPackage.grandchild_hessian_swap_child_column
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k j i : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ P.commonCore) :
    (transportedState (P.state e c z parent k)).hessian j i x =
      (transportedState (P.state e c z parent i)).hessian j k x := by
  change (P.state e c z parent k).hessian j i (pairToArrow.symm x) =
    (P.state e c z parent i).hessian j k (pairToArrow.symm x)
  fin_cases parent
  · change (P.normal.state e c z k).hessian j i (pairToArrow.symm x) =
      (P.normal.state e c z i).hessian j k (pairToArrow.symm x)
    rw [P.normal.state_hessian e c z k j i hx.1,
      P.normal.state_hessian e c z i j k hx.1]
    fin_cases k <;> fin_cases j <;> fin_cases i <;>
      simp [HalfSpaceBoundaryH3FiniteJet.thirdComponent]
  · change (P.tangential.state e c z k).hessian j i (pairToArrow.symm x) =
      (P.tangential.state e c z i).hessian j k (pairToArrow.symm x)
    rw [P.tangential.state_hessian e c z k j i hx.2,
      P.tangential.state_hessian e c z i j k hx.2]
    fin_cases k <;> fin_cases j <;> fin_cases i <;>
      simp [HalfSpaceBoundaryH3FiniteJet.thirdComponent]

/-- The complete local `H³` gain propagates from the pure tangential
grandchild `[1,1]` to the mixed grandchild `[1,0]`.  Symmetry supplies its
tangential third column; its own retained equation supplies the two
remaining normal derivatives. -/
theorem RootData.DepthTwoPackage.exists_tangentialNormalLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    let child := transportedState (P.state e c z 1 0)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ P.commonCore ∧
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
  let tangent := transportedState (P.state e c z 1 1)
  let child := transportedState (P.state e c z 1 0)
  let tangentBase := P.grandchildInteriorApprox e c z 1 1
  let childBase := P.grandchildInteriorApprox e c z 1 0
  obtain ⟨r₀, hr₀, A, hA, _hmixed, B, hBL, hBnormal, _Q, _hQL,
      _hQnormal⟩ := P.exists_tangentialTangentialLocalH3 e c z
  obtain ⟨S⟩ := P.exists_sourcePackage e c z
  let W := S.U ∩ data.coreCarrier ∩ P.commonCarrier
  have hW : IsOpen W :=
    (S.U_open.inter data.coreCarrier_open).inter P.commonCarrier_open
  have hcenterW : center ∈ W :=
    ⟨⟨S.center_mem, data.center_mem_coreCarrier⟩,
      P.center_mem_commonCarrier⟩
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
      P.commonCore := by
    intro x hx
    exact P.commonCarrier_upper e c z ⟨(hclosedW hx.1).2, hx.2⟩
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
      exact (P.grandchild_hessian_swap_child_row
        e c z 1 0 1 0 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have htan1 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 1) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply ((hA 0).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩)).congr_on
    · intro x hx
      exact (P.grandchild_hessian_swap_child_column
        e c z 1 0 1 1 (hclosedCore hx)).symm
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
      exact (P.grandchild_hessian_swap_child_column
        e c z 1 0 1 1 (hclosedCore hx)).symm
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
    S.η x * P.boundaryGrandchildSource e c z 1 0 x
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
      P.grandchildZeroBoundaryEquation e c z 1 0 S.η S.η_smooth
        S.η_compact S.U_open S.U_core
        (fun x hx ↦ S.η_one x hx.1) φ hφ hφc hφzero hφU
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 1 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 1 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, hclosedCore, H, ?_, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩

/-- The opposite mixed grandchild `[0,1]` has the same local `H³` jet as
`[1,0]`.  Equality of the two weak second derivatives is obtained from the
absolute depth-two jet, so the transfer is independent of representatives. -/
theorem RootData.DepthTwoPackage.exists_normalTangentialLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    let child := transportedState (P.state e c z 0 1)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ P.commonCore ∧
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
  let source := transportedState (P.state e c z 1 0)
  let child := transportedState (P.state e c z 0 1)
  obtain ⟨r, hr, hcore, H, hH, hmixed, N, hNL, hnormal,
      Q, hQL, hQnormal⟩ := P.exists_tangentialNormalLocalH3 e c z
  have heq (j i : Fin 2) : ∀ᵐ x ∂volume,
      x ∈ closedBall center r ∩ openUpperHalfPlane →
        source.hessian j i x = child.hessian j i x := by
    filter_upwards [P.grandchild_hessian_swap_parent_child
      e c z 1 0 j i] with x hx hxU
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
    filter_upwards [P.grandchild_hessian_swap_parent_child
      e c z 1 0 1 0] with x hx hxU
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
    filter_upwards [P.grandchild_hessian_swap_parent_child
      e c z 1 0 0 0] with x hx hxU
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

/-- The last depth-two branch `[0,0]` obtains a complete local `H³` jet
from `[0,1]` and its own retained equation.  This closes the whole
depth-two reflected level. -/
theorem RootData.DepthTwoPackage.exists_normalNormalLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) :
    let child := transportedState (P.state e c z 0 0)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ P.commonCore ∧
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
  let source := transportedState (P.state e c z 0 1)
  let child := transportedState (P.state e c z 0 0)
  let sourceBase := P.grandchildInteriorApprox e c z 0 1
  let childBase := P.grandchildInteriorApprox e c z 0 0
  obtain ⟨r₀, hr₀, _hsourceCore, A, hA, _hmixed, B, hBL,
      hBnormal, _Q, _hQL, _hQnormal⟩ :=
    P.exists_normalTangentialLocalH3 e c z
  obtain ⟨S⟩ := P.exists_sourcePackage e c z
  let W := S.U ∩ data.coreCarrier ∩ P.commonCarrier
  have hW : IsOpen W :=
    (S.U_open.inter data.coreCarrier_open).inter P.commonCarrier_open
  have hcenterW : center ∈ W :=
    ⟨⟨S.center_mem, data.center_mem_coreCarrier⟩,
      P.center_mem_commonCarrier⟩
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
      P.commonCore := by
    intro x hx
    exact P.commonCarrier_upper e c z ⟨(hclosedW hx.1).2, hx.2⟩
  let Vmix := ball center (r₀ / 2) ∩ openUpperHalfPlane
  have hrow (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (source.gradient 0) (source.hessian 0 i) (coordinateAxis i) Vmix :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox
        sourceBase 0) i).restrict inter_subset_right
  have hsymmν : source.hessian 1 0 =ᵐ[volume.restrict upperHalfPlane]
      source.hessian 0 1 :=
    HalfSpaceGreenTangentialTrace.second_symm
      (toUpperGreenW22Data sourceBase) 1 0
  have hsymmV : ∀ᵐ x ∂volume, x ∈ Vmix →
      source.hessian 1 0 x = source.hessian 0 1 x := by
    have hm := (ae_restrict_iff' measurableSet_upperHalfPlane).mp hsymmν
    filter_upwards [hm] with x hx hxV
    exact hx (HalfSpaceWithinApprox.open_upper_subset hxV.2)
  have h01B : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (source.hessian 0 1) B (coordinateAxis 0) Vmix :=
    (hBnormal.restrict (fun _ hx ↦ hx)).congr_ae_on hsymmV
      (.of_forall fun _ _ ↦ rfl)
  have h00B : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (source.hessian 0 0) B (coordinateAxis 1) Vmix :=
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
      exact (P.grandchild_hessian_swap_child_row
        e c z 0 0 1 0 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have htan1 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 1) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply ((hA 0).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩)).congr_on
    · intro x hx
      exact (P.grandchild_hessian_swap_child_column
        e c z 0 0 1 1 (hclosedCore hx)).symm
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
      exact (P.grandchild_hessian_swap_child_column
        e c z 0 0 1 1 (hclosedCore hx)).symm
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
    S.η x * P.boundaryGrandchildSource e c z 0 0 x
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
      P.grandchildZeroBoundaryEquation e c z 0 0 S.η S.η_smooth
        S.η_compact S.U_open S.U_core
        (fun x hx ↦ S.η_one x hx.1) φ hφ hφc hφzero hφU
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 0 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 0 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, hclosedCore, H, ?_, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩

/-- Every one of the four depth-two grandchildren now carries both finite
jet interfaces required by the recursive reflection step. -/
theorem RootData.DepthTwoPackage.exists_grandchildLocalFiniteJets
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.DepthTwoPackage) (parent k : Fin 2) :
    let child := transportedState (P.state e c z parent k)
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
  fin_cases parent <;> fin_cases k
  · let child := transportedState (P.state e c z 0 0)
    let base := P.grandchildInteriorApprox e c z 0 0
    obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
        Q, hQL, hQnormal⟩ := P.exists_normalNormalLocalH3 e c z
    refine ⟨r, H, N, Q, hr, ?_, ?_⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hmixed hNL hnormal hQL hQnormal⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hNL hnormal hQL hQnormal⟩
  · let child := transportedState (P.state e c z 0 1)
    let base := P.grandchildInteriorApprox e c z 0 1
    obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
        Q, hQL, hQnormal⟩ := P.exists_normalTangentialLocalH3 e c z
    refine ⟨r, H, N, Q, hr, ?_, ?_⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hmixed hNL hnormal hQL hQnormal⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hNL hnormal hQL hQnormal⟩
  · let child := transportedState (P.state e c z 1 0)
    let base := P.grandchildInteriorApprox e c z 1 0
    obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
        Q, hQL, hQnormal⟩ := P.exists_tangentialNormalLocalH3 e c z
    refine ⟨r, H, N, Q, hr, ?_, ?_⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hmixed hNL hnormal hQL hQnormal⟩
    · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
        base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
        hNL hnormal hQL hQnormal⟩
  · exact P.exists_tangentialTangentialLocalFiniteJets e c z

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.physicalFourthTensor_swap_parent_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.physicalFourthTensor_swap_parent_child

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.grandchild_hessian_eq_physicalFourthTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.grandchild_hessian_eq_physicalFourthTensor

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.grandchild_hessian_swap_parent_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.grandchild_hessian_swap_parent_child

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.grandchild_hessian_swap_child_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.grandchild_hessian_swap_child_row

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.grandchild_hessian_swap_child_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.grandchild_hessian_swap_child_column

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_tangentialNormalLocalH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_tangentialNormalLocalH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_normalTangentialLocalH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_normalTangentialLocalH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_normalNormalLocalH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_normalNormalLocalH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_grandchildLocalFiniteJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthTwoPackage.exists_grandchildLocalFiniteJets

end AxiomCheck
