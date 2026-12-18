module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthFourH3Transfer

@[expose] public section

/-!
# First equation closure at boundary depth four

The pure tangential local jet supplies the tangential column for the sibling
`[1,1,1,0]`; the sibling's own retained equation closes its normal slots.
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

/-- Generic equation closure from a depth-four sibling with newest
direction `1` to the sibling with newest direction `0`.  The known sibling
supplies the tangential third column through the symmetric parent jet; the
new sibling's own retained equation supplies both normal closures. -/
theorem RootData.DepthFourPackage.lastZero_localH3_of_lastOne
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) (parent k next : Fin 2)
    (hsource : RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z parent k next 1))
      (affine (coordinateFrame e) (-coordinateFrame e z) z)) :
    RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z parent k next 0))
      (affine (coordinateFrame e) (-coordinateFrame e z) z):= by
  let center := affine (coordinateFrame e) (-coordinateFrame e z) z
  let tangent := transportedState (F.state e c z parent k next 1)
  let child := transportedState (F.state e c z parent k next 0)
  let tangentBase := F.interiorApprox e c z parent k next 1
  let childBase := F.interiorApprox e c z parent k next 0
  obtain ⟨r₀, hr₀, _hsourceCore, A, hA, _hmixed, B, hBL,
      hBnormal, _Q, _hQL, _hQnormal⟩ := hsource
  obtain ⟨S⟩ := F.exists_sourcePackage e c z
  let W := S.U ∩ data.coreCarrier ∩ F.carrier
  have hW : IsOpen W :=
    (S.U_open.inter data.coreCarrier_open).inter F.carrier_open
  have hcenterW : center ∈ W :=
    ⟨⟨S.center_mem, data.center_mem_coreCarrier⟩,
      F.center_mem_carrier⟩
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
      F.core := by
    intro x hx
    exact F.carrier_upper ⟨(hclosedW hx.1).2, hx.2⟩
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
      exact (F.state_hessian_swap_last_row
        e c z parent k next 0 1 0 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have htan1 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 1) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply ((hA 0).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩)).congr_on
    · intro x hx
      exact (F.state_hessian_swap_last_column
        e c z parent k next 0 1 1 (hclosedCore hx)).symm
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
      exact (F.state_hessian_swap_last_column
        e c z parent k next 0 1 1 (hclosedCore hx)).symm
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
    S.η x * D.depthFourSource e c z parent k next 0 x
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
      F.zeroBoundaryEquation e c z S parent k next 0 φ hφ hφc hφzero hφU
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox parent k next 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox parent k next 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, hclosedCore, H, ?_, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩



/-- The complete local `H³` gain propagates from the pure tangential
state `[1,1,1]` to `[1,1,0]`.  Symmetry supplies its
tangential third column; its own retained equation supplies the two
remaining normal derivatives. -/
theorem RootData.DepthFourPackage.exists_tangentialNormalLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    let child := transportedState (F.state e c z 1 1 1 0)
    ∃ r : ℝ, 0 < r ∧
      closedBall (affine (coordinateFrame e) (-coordinateFrame e z) z) r ∩
        openUpperHalfPlane ⊆ F.core ∧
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
  let tangent := transportedState (F.state e c z 1 1 1 1)
  let child := transportedState (F.state e c z 1 1 1 0)
  let tangentBase := F.interiorApprox e c z 1 1 1 1
  let childBase := F.interiorApprox e c z 1 1 1 0
  obtain ⟨r₀, hr₀, A, hA, _hmixed, B, hBL, hBnormal, _Q, _hQL,
      _hQnormal⟩ := F.exists_tangentialLocalH3 e c z
  obtain ⟨S⟩ := F.exists_sourcePackage e c z
  let W := S.U ∩ data.coreCarrier ∩ F.carrier
  have hW : IsOpen W :=
    (S.U_open.inter data.coreCarrier_open).inter F.carrier_open
  have hcenterW : center ∈ W :=
    ⟨⟨S.center_mem, data.center_mem_coreCarrier⟩,
      F.center_mem_carrier⟩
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
      F.core := by
    intro x hx
    exact F.carrier_upper ⟨(hclosedW hx.1).2, hx.2⟩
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
      exact (F.state_hessian_swap_last_row
        e c z 1 1 1 0 1 0 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have htan1 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 1) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply ((hA 0).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩)).congr_on
    · intro x hx
      exact (F.state_hessian_swap_last_column
        e c z 1 1 1 0 1 1 (hclosedCore hx)).symm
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
      exact (F.state_hessian_swap_last_column
        e c z 1 1 1 0 1 1 (hclosedCore hx)).symm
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
    S.η x * D.depthFourSource e c z 1 1 1 0 x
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
      F.zeroBoundaryEquation e c z S 1 1 1 0 φ hφ hφc hφzero hφU
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 1 1 1 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox 1 1 1 0)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, hclosedCore, H, ?_, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩

/-- The first equation closure, in the reusable local-data interface. -/
theorem RootData.DepthFourPackage.lastNormal_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z 1 1 1 0))
      (affine (coordinateFrame e) (-coordinateFrame e z) z) := by
  simpa [RootData.DepthFourLocalH3] using
    F.exists_tangentialNormalLocalH3 e c z

/-- Move the unique normal direction from `last` to `next`. -/
theorem RootData.DepthFourPackage.nextNormal_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z 1 1 0 1))
      (affine (coordinateFrame e) (-coordinateFrame e z) z) :=
  RootData.DepthFourLocalH3.congr_hessian
    (F.lastNormal_localH3 e c z)
    (fun j i ↦ F.state_hessian_swap_next_last e c z 1 1 1 0 j i)

/-- Move the unique normal direction from `next` to `k`. -/
theorem RootData.DepthFourPackage.kNormal_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z 1 0 1 1))
      (affine (coordinateFrame e) (-coordinateFrame e z) z) :=
  RootData.DepthFourLocalH3.congr_hessian
    (F.nextNormal_localH3 e c z)
    (fun j i ↦ F.state_hessian_swap_k_next e c z 1 1 0 1 j i)

/-- Move the unique normal direction from `k` to `parent`. -/
theorem RootData.DepthFourPackage.parentNormal_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z 0 1 1 1))
      (affine (coordinateFrame e) (-coordinateFrame e z) z) :=
  RootData.DepthFourLocalH3.congr_hessian
    (F.kNormal_localH3 e c z)
    (fun j i ↦ F.state_hessian_swap_parent_k e c z 1 0 1 1 j i)

/-- Transfer local data across interchange of `last` and `next`. -/
theorem RootData.DepthFourPackage.localH3_swap_next_last
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2)
    (H : RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z parent k next last))
      (affine (coordinateFrame e) (-coordinateFrame e z) z)) :
    RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z parent k last next))
      (affine (coordinateFrame e) (-coordinateFrame e z) z) :=
  H.congr_hessian
    (fun j i ↦ F.state_hessian_swap_next_last
      e c z parent k next last j i)

/-- Transfer local data across interchange of `next` and `k`. -/
theorem RootData.DepthFourPackage.localH3_swap_k_next
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2)
    (H : RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z parent k next last))
      (affine (coordinateFrame e) (-coordinateFrame e z) z)) :
    RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z parent next k last))
      (affine (coordinateFrame e) (-coordinateFrame e z) z) :=
  H.congr_hessian
    (fun j i ↦ F.state_hessian_swap_k_next
      e c z parent k next last j i)

/-- Transfer local data across interchange of `k` and `parent`. -/
theorem RootData.DepthFourPackage.localH3_swap_parent_k
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2)
    (H : RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z parent k next last))
      (affine (coordinateFrame e) (-coordinateFrame e z) z)) :
    RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z k parent next last))
      (affine (coordinateFrame e) (-coordinateFrame e z) z) :=
  H.congr_hessian
    (fun j i ↦ F.state_hessian_swap_parent_k
      e c z parent k next last j i)

/-- Every one of the sixteen depth-four words has complete local third-order
boundary data.  Four equation closures change the normal count; adjacent
history swaps fill each fixed-count class. -/
theorem RootData.DepthFourPackage.state_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2) :
    RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z parent k next last))
      (affine (coordinateFrame e) (-coordinateFrame e z) z) := by
  have h1111 := F.tangential_localH3 e c z
  have h1110 := F.lastZero_localH3_of_lastOne e c z 1 1 1 h1111
  have h1101 := F.localH3_swap_next_last e c z 1 1 1 0 h1110
  have h1011 := F.localH3_swap_k_next e c z 1 1 0 1 h1101
  have h0111 := F.localH3_swap_parent_k e c z 1 0 1 1 h1011
  have h1100 := F.lastZero_localH3_of_lastOne e c z 1 1 0 h1101
  have h1010 := F.localH3_swap_k_next e c z 1 1 0 0 h1100
  have h1001 := F.localH3_swap_next_last e c z 1 0 1 0 h1010
  have h0110 := F.localH3_swap_parent_k e c z 1 0 1 0 h1010
  have h0101 := F.localH3_swap_next_last e c z 0 1 1 0 h0110
  have h0011 := F.localH3_swap_k_next e c z 0 1 0 1 h0101
  have h1000 := F.lastZero_localH3_of_lastOne e c z 1 0 0 h1001
  have h0100 := F.localH3_swap_parent_k e c z 1 0 0 0 h1000
  have h0010 := F.localH3_swap_k_next e c z 0 1 0 0 h0100
  have h0001 := F.localH3_swap_next_last e c z 0 0 1 0 h0010
  have h0000 := F.lastZero_localH3_of_lastOne e c z 0 0 0 h0001
  fin_cases parent <;> fin_cases k <;> fin_cases next <;> fin_cases last
  · exact h0000
  · exact h0001
  · exact h0010
  · exact h0011
  · exact h0100
  · exact h0101
  · exact h0110
  · exact h0111
  · exact h1000
  · exact h1001
  · exact h1010
  · exact h1011
  · exact h1100
  · exact h1101
  · exact h1110
  · exact h1111

/-- Every depth-four state carries the two finite-jet interfaces required to
construct the next reflected level. -/
theorem RootData.DepthFourPackage.exists_stateLocalFiniteJets
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last : Fin 2) :
    let child := transportedState (F.state e c z parent k next last)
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
  let base := F.interiorApprox e c z parent k next last
  obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
      Q, hQL, hQnormal⟩ := F.state_localH3 e c z parent k next last
  refine ⟨r, H, N, Q, hr, ?_, ?_⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
      base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hmixed hNL hnormal hQL hQnormal⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
      base _ r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hNL hnormal hQL hQnormal⟩



end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.lastZero_localH3_of_lastOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.lastZero_localH3_of_lastOne

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.lastNormal_localH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.lastNormal_localH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.parentNormal_localH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.parentNormal_localH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_stateLocalFiniteJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_stateLocalFiniteJets

end AxiomCheck
