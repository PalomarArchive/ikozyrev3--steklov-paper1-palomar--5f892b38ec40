module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetEnergy
public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthFourH3Transfer

@[expose] public section

/-!
# Word-indexed boundary H³ propagation

This module packages the direct all-tangential depth-five gain in the local
H³ predicate and records the two newest-direction symmetries needed for the
generic sibling closure.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpacePairNormalGainTransport
open HalfSpaceUpperGreenRetainedEquation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits HalfSpaceWithinApprox
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceSymmetricWeakFiniteJet
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel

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
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- The symmetric third jet of an arbitrary parent identifies the newest
successor direction with the Hessian row index on the common core. -/
theorem BoundaryReflectionPackage.state_hessian_swap_newest_row
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k j i : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ package.core) :
    (package.state word k).hessian j i x =
      (package.state word j).hessian k i x := by
  rw [package.state_hessian word k j i hx,
    package.state_hessian word j k i hx]
  fin_cases k <;> fin_cases j <;> fin_cases i <;>
    simp [HalfSpaceBoundaryH3FiniteJet.thirdComponent]

/-- The same local symmetric jet identifies the newest successor direction
with the Hessian column index on the common core. -/
theorem BoundaryReflectionPackage.state_hessian_swap_newest_column
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k j i : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ package.core) :
    (package.state word k).hessian j i x =
      (package.state word i).hessian j k x := by
  rw [package.state_hessian word k j i hx,
    package.state_hessian word i j k hx]
  fin_cases k <;> fin_cases j <;> fin_cases i <;>
    simp [HalfSpaceBoundaryH3FiniteJet.thirdComponent]

/-- The direct all-tangential depth-five gain, shrunk into the common
reflection core, is an instance of the reusable local H³ predicate. -/
theorem RootData.DepthFourPackage.depthFiveTangential_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (S : BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore)) :
    let word := BoundaryFiniteJetFamily.tangentialWord 4
    RootData.DepthFourLocalH3 package.core (package.state word 1) (T z) := by
  dsimp only
  let word := BoundaryFiniteJetFamily.tangentialWord 4
  let child := package.state word 1
  obtain ⟨r₀, hr₀, H, hH, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩ :=
      F.depthFiveTangentialLocalH3 e c z package hcore S
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp package.carrier_open
    (T z) package.center_mem_carrier
  let r := min r₀ (ε / 2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrε : r < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcore' : closedBall (T z) r ∩ openUpperHalfPlane ⊆ package.core := by
    intro x hx
    apply package.carrier_upper
    exact ⟨hball (mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt hrε)), hx.2⟩
  have hHL (i : Fin 2) : MemLp (H i) 2
      ((volume.restrict upperHalfPlane).restrict (closedBall (T z) r)) :=
    (hH i).1.mono_measure
      (Measure.restrict_mono (closedBall_subset_closedBall hrr₀) le_rfl)
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall (T z) r ∩ openUpperHalfPlane) :=
    (hH i).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall hrr₀ hx.1, hx.2⟩)
  have hmixed' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall (T z) r ∩ openUpperHalfPlane) :=
    hmixed.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall hrr₀ hx.1, hx.2⟩)
  have hhalf : closedBall (T z) (r / 2) ∩ upperHalfPlane ⊆
      closedBall (T z) (r₀ / 2) ∩ upperHalfPlane := by
    intro x hx
    exact ⟨closedBall_subset_closedBall (by gcongr) hx.1, hx.2⟩
  have hNL' : MemLp N 2 (volume.restrict
      (closedBall (T z) (r / 2) ∩ upperHalfPlane)) :=
    hNL.mono_measure (Measure.restrict_mono hhalf le_rfl)
  have hnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) N (coordinateAxis 0)
      (ball (T z) (r / 2) ∩ openUpperHalfPlane) :=
    hnormal.restrict (fun _ hx ↦
      ⟨ball_subset_ball (by gcongr) hx.1, hx.2⟩)
  have hquarter : closedBall (T z) (r / 4) ∩ upperHalfPlane ⊆
      closedBall (T z) (r₀ / 4) ∩ upperHalfPlane := by
    intro x hx
    exact ⟨closedBall_subset_closedBall (by gcongr) hx.1, hx.2⟩
  have hQL' : MemLp Q 2 (volume.restrict
      (closedBall (T z) (r / 4) ∩ upperHalfPlane)) :=
    hQL.mono_measure (Measure.restrict_mono hquarter le_rfl)
  have hQnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 0 0) Q (coordinateAxis 0)
      (ball (T z) (r / 4) ∩ openUpperHalfPlane) :=
    hQnormal.restrict (fun _ hx ↦
      ⟨ball_subset_ball (by gcongr) hx.1, hx.2⟩)
  exact ⟨r, hr, hcore', H, fun i ↦ ⟨hHL i, htan i⟩,
    hmixed', N, hNL', hnormal', Q, hQL', hQnormal'⟩

/-- Generic depth-five sibling closure.  If the tangential child of a
four-letter parent has complete local H³ data, the normal child obtains the
same data from parent-jet symmetry and its own retained equation. -/
theorem RootData.DepthFourPackage.depthFiveLastZero_localH3_of_lastOne
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (S : BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore))
    (word : DirectionWord 4)
    (hsource : RootData.DepthFourLocalH3 package.core
      (package.state word 1) (T z)) :
    RootData.DepthFourLocalH3 package.core
      (package.state word 0) (T z) := by
  let center := T z
  let tangent := package.state word 1
  let child := package.state word 0
  let tangentBase := package.interiorApprox word 1
  let childBase := package.interiorApprox word 0
  let childWord := DirectionWord.cons (0 : Fin 2) word
  let index := DepthFiveDirections.ofWord childWord
  obtain ⟨r₀, hr₀, _hsourceCore, A, hA, _hmixed, B, hBL,
      hBnormal, _Q, _hQL, _hQnormal⟩ := hsource
  let W := S.U ∩ data.coreCarrier ∩ package.carrier
  have hW : IsOpen W :=
    (S.U_open.inter data.coreCarrier_open).inter package.carrier_open
  have hcenterW : center ∈ W :=
    ⟨⟨S.center_mem, data.center_mem_coreCarrier⟩,
      package.center_mem_carrier⟩
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hcenterW)
  let r := min (r₀ / 8) (ε / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hrr₀ : r < r₀ / 4 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrε : r < ε :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclosedW : closedBall center r ⊆ W := by
    intro x hx
    apply hεball
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hrε)
  have hclosedCore : closedBall center r ∩ openUpperHalfPlane ⊆
      package.core := by
    intro x hx
    exact package.carrier_upper ⟨(hclosedW hx.1).2, hx.2⟩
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
      exact (package.state_hessian_swap_newest_row
        word 0 1 0 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have htan1 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 1) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply ((hA 0).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩)).congr_on
    · intro x hx
      exact (package.state_hessian_swap_newest_column
        word 0 1 1 (hclosedCore hx)).symm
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
      exact (package.state_hessian_swap_newest_column
        word 0 1 1 (hclosedCore hx)).symm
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
    S.η x * F.depthFiveSourceFamily e c z index x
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
    have Heq := F.depthFiveZeroBoundaryEquation e c z package hcore S
      childWord φ hφ hφc hφzero hφU
    simpa only [ρ, child, childWord, index,
      BoundaryReflectionPackage.level,
      DirectionWord.tail_cons, DirectionWord.head_cons] using Heq
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox index)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox index)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, hclosedCore, H, ?_, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩

/-- Adjacent historical directions may be interchanged in the absolute
depth-five root jet after an arbitrary newer prefix. -/
theorem RootData.DepthFourPackage.depthFivePhysicalRootGradientJet_swap_adjacent
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (j a b : Fin 2) (newerPrefix tail : List (Fin 2))
    (hlength : newerPrefix.length + tail.length ≤ 4) :
    ∀ᵐ x ∂volume, x ∈ package.core →
      ((F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet j
          (newerPrefix ++ b :: a :: tail) ∘ pairToArrow.symm) x =
        ((F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet j
          (newerPrefix ++ a :: b :: tail) ∘ pairToArrow.symm) x := by
  let J := (F.depthFiveRootGradientLevelData e c z package hcore).jetData
  let U := package.core
  let G : List (Fin 2) → CoordinatePlane → ℝ := fun directions ↦
    J.jet j directions ∘ pairToArrow.symm
  have htail : tail.length ≤ 4 := by omega
  have ha : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G tail) (G (a :: tail)) (coordinateAxis a) U := by
    simpa only [G] using
      F.depthFivePhysicalRootGradientJet_weak e c z package hcore
        j a tail (by omega)
  have hb : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G tail) (G (b :: tail)) (coordinateAxis b) U := by
    simpa only [G] using
      F.depthFivePhysicalRootGradientJet_weak e c z package hcore
        j b tail (by omega)
  have hba : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G (a :: tail)) (G (b :: a :: tail)) (coordinateAxis b) U := by
    simpa only [G] using
      F.depthFivePhysicalRootGradientJet_weak e c z package hcore
        j b (a :: tail) (by simp; omega)
  have hab : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G (b :: tail)) (G (a :: b :: tail)) (coordinateAxis a) U := by
    simpa only [G] using
      F.depthFivePhysicalRootGradientJet_weak e c z package hcore
        j a (b :: tail) (by simp; omega)
  have hbase : ∀ᵐ x ∂volume, x ∈ U →
      G (b :: a :: tail) x = G (a :: b :: tail) x :=
    (WeakMixedDerivativeRecovery.recover volume ha hb hba).unique_on
      package.core_open hab
  have hpropagate : ∀ (newer : List (Fin 2)),
      newer.length + tail.length ≤ 4 →
      ∀ᵐ x ∂volume, x ∈ U →
        G (newer ++ b :: a :: tail) x =
          G (newer ++ a :: b :: tail) x := by
    intro newer
    induction newer with
    | nil =>
        intro _
        simpa using hbase
    | cons q newer ih =>
        intro hnewer
        have hold := ih (by simp only [List.length_cons] at hnewer; omega)
        have hleft : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (G (newer ++ b :: a :: tail))
            (G (q :: (newer ++ b :: a :: tail)))
            (coordinateAxis q) U := by
          simpa only [G] using
            F.depthFivePhysicalRootGradientJet_weak e c z package hcore j q
              (newer ++ b :: a :: tail) (by
                simp only [List.length_append, List.length_cons]
                simp only [List.length_cons] at hnewer
                omega)
        have hright : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (G (newer ++ a :: b :: tail))
            (G (q :: (newer ++ a :: b :: tail)))
            (coordinateAxis q) U := by
          simpa only [G] using
            F.depthFivePhysicalRootGradientJet_weak e c z package hcore j q
              (newer ++ a :: b :: tail) (by
                simp only [List.length_append, List.length_cons]
                simp only [List.length_cons] at hnewer
                omega)
        have H := (hleft.congr_ae_on hold (.of_forall fun _ _ ↦ rfl)).unique_on
          package.core_open hright
        simpa only [List.cons_append] using H
  simpa only [G, U] using hpropagate newerPrefix hlength

/-- A depth-five state Hessian is the corresponding ordered length-six
representative of the absolute root jet. -/
theorem RootData.DepthFourPackage.depthFiveState_hessian_eq_rootJet
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core) (word : DirectionWord 5)
    (j r : Fin 2) (x : CoordinatePlane) :
    (package.level.state word).hessian j r x =
      (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
        j (r :: word.1) (pairToArrow.symm x) := by
  have H := congrFun
    ((F.depthFiveRootGradientLevelData e c z package hcore).top_hessian_eq
      j r word.1 word.2) (pairToArrow.symm x)
  unfold RootData.DepthFourPackage.depthFiveRootGradientLevelData at H
  change _ = (pairState (package.state
    (DirectionWord.tail word) (DirectionWord.head word))).hessian j r
      (pairToArrow.symm x) at H
  simp only [pairState, Function.comp_apply,
    pairToArrow.apply_symm_apply] at H
  change (package.state (DirectionWord.tail word)
      (DirectionWord.head word)).hessian j r x = _
  exact H.symm

/-- Swapping any adjacent pair inside a five-letter word identifies all
Hessian components of the corresponding physical states almost everywhere
on the common core. -/
theorem RootData.DepthFourPackage.depthFiveState_hessian_swap_adjacent
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (a b j r : Fin 2) (newerPrefix tail : List (Fin 2))
    (hlength : newerPrefix.length + tail.length = 3) :
    let left : DirectionWord 5 :=
      ⟨newerPrefix ++ b :: a :: tail, by simp; omega⟩
    let right : DirectionWord 5 :=
      ⟨newerPrefix ++ a :: b :: tail, by simp; omega⟩
    ∀ᵐ x ∂volume, x ∈ package.core →
      (package.level.state left).hessian j r x =
        (package.level.state right).hessian j r x := by
  dsimp only
  let left : DirectionWord 5 :=
    ⟨newerPrefix ++ b :: a :: tail, by simp; omega⟩
  let right : DirectionWord 5 :=
    ⟨newerPrefix ++ a :: b :: tail, by simp; omega⟩
  filter_upwards [F.depthFivePhysicalRootGradientJet_swap_adjacent
    e c z package hcore j a b (r :: newerPrefix) tail (by simp; omega)]
      with x hx hxU
  rw [F.depthFiveState_hessian_eq_rootJet e c z package hcore left j r x,
    F.depthFiveState_hessian_eq_rootJet e c z package hcore right j r x]
  exact hx hxU

/-- Complete local H³ data is invariant under an adjacent interchange of
historical directions in a depth-five word. -/
theorem RootData.DepthFourPackage.depthFiveLocalH3_swap_adjacent
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (a b : Fin 2) (newerPrefix tail : List (Fin 2))
    (hlength : newerPrefix.length + tail.length = 3) :
    let left : DirectionWord 5 :=
      ⟨newerPrefix ++ b :: a :: tail, by simp; omega⟩
    let right : DirectionWord 5 :=
      ⟨newerPrefix ++ a :: b :: tail, by simp; omega⟩
    RootData.DepthFourLocalH3 package.core
      (package.level.state left) (T z) →
    RootData.DepthFourLocalH3 package.core
      (package.level.state right) (T z) := by
  dsimp only
  let left : DirectionWord 5 :=
    ⟨newerPrefix ++ b :: a :: tail, by simp; omega⟩
  let right : DirectionWord 5 :=
    ⟨newerPrefix ++ a :: b :: tail, by simp; omega⟩
  intro hleft
  apply RootData.DepthFourLocalH3.congr_hessian hleft
  intro j i
  exact F.depthFiveState_hessian_swap_adjacent e c z package hcore
    a b j i newerPrefix tail hlength

def word4 (a b c d : Fin 2) : DirectionWord 4 :=
  ⟨[a, b, c, d], by simp⟩

def word5 (a b c d k : Fin 2) : DirectionWord 5 :=
  ⟨[a, b, c, d, k], by simp⟩

private theorem word5_eq_cons_word4 (a b c d k : Fin 2) :
    word5 a b c d k = DirectionWord.cons a (word4 b c d k) := by
  apply Subtype.ext
  rfl

/-- Equation closure in tuple notation: replace the newest tangential
direction by a normal direction. -/
theorem RootData.DepthFourPackage.depthFiveHeadZero_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (S : BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore))
    (b c₁ d k : Fin 2)
    (H : RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 1 b c₁ d k)) (T z)) :
    RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 0 b c₁ d k)) (T z) := by
  have H' : RootData.DepthFourLocalH3 package.core
      (package.state (word4 b c₁ d k) 1) (T z) := by
    rw [word5_eq_cons_word4] at H
    simpa [BoundaryReflectionPackage.level] using H
  have R := F.depthFiveLastZero_localH3_of_lastOne
    e c z package hcore S (word4 b c₁ d k) H'
  rw [word5_eq_cons_word4]
  simpa [BoundaryReflectionPackage.level] using R

/-- Move the first direction one position to the right. -/
theorem RootData.DepthFourPackage.depthFiveLocalH3_swap01
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core) (a b c₁ d k : Fin 2)
    (H : RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 a b c₁ d k)) (T z)) :
    RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 b a c₁ d k)) (T z) := by
  have R := F.depthFiveLocalH3_swap_adjacent e c z package hcore
    b a [] [c₁, d, k] (by simp) H
  simpa [word5] using R

/-- Swap positions one and two in a depth-five word. -/
theorem RootData.DepthFourPackage.depthFiveLocalH3_swap12
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core) (a b c₁ d k : Fin 2)
    (H : RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 a b c₁ d k)) (T z)) :
    RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 a c₁ b d k)) (T z) := by
  have R := F.depthFiveLocalH3_swap_adjacent e c z package hcore
    c₁ b [a] [d, k] (by simp) H
  simpa [word5] using R

/-- Swap positions two and three in a depth-five word. -/
theorem RootData.DepthFourPackage.depthFiveLocalH3_swap23
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core) (a b c₁ d k : Fin 2)
    (H : RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 a b c₁ d k)) (T z)) :
    RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 a b d c₁ k)) (T z) := by
  have R := F.depthFiveLocalH3_swap_adjacent e c z package hcore
    d c₁ [a, b] [k] (by simp) H
  simpa [word5] using R

/-- Swap positions three and four in a depth-five word. -/
theorem RootData.DepthFourPackage.depthFiveLocalH3_swap34
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core) (a b c₁ d k : Fin 2)
    (H : RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 a b c₁ d k)) (T z)) :
    RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 a b c₁ k d)) (T z) := by
  have R := F.depthFiveLocalH3_swap_adjacent e c z package hcore
    k d [a, b, c₁] [] (by simp) H
  simpa [word5] using R

/-- All thirty-two depth-five states have complete local third-order
boundary data.  Five equation closures change the number of normal
directions; adjacent swaps fill each fixed-count class. -/
theorem RootData.DepthFourPackage.depthFiveTuple_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (S : BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore))
    (a b c₁ d k : Fin 2) :
    RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 a b c₁ d k)) (T z) := by
  have htangentialWord : BoundaryFiniteJetFamily.tangentialWord 4 =
      word4 1 1 1 1 := by
    apply Subtype.ext
    simp [BoundaryFiniteJetFamily.tangentialWord, word4]
  have h11111 : RootData.DepthFourLocalH3 package.core
      (package.level.state (word5 1 1 1 1 1)) (T z) := by
    have H := F.depthFiveTangential_localH3 e c z package hcore S
    rw [htangentialWord] at H
    rw [word5_eq_cons_word4]
    simpa [BoundaryReflectionPackage.level] using H
  have h01111 := F.depthFiveHeadZero_localH3
    e c z package hcore S 1 1 1 1 h11111
  have h10111 := F.depthFiveLocalH3_swap01
    e c z package hcore 0 1 1 1 1 h01111
  have h11011 := F.depthFiveLocalH3_swap12
    e c z package hcore 1 0 1 1 1 h10111
  have h11101 := F.depthFiveLocalH3_swap23
    e c z package hcore 1 1 0 1 1 h11011
  have h11110 := F.depthFiveLocalH3_swap34
    e c z package hcore 1 1 1 0 1 h11101
  have h00111 := F.depthFiveHeadZero_localH3
    e c z package hcore S 0 1 1 1 h10111
  have h01011 := F.depthFiveLocalH3_swap12
    e c z package hcore 0 0 1 1 1 h00111
  have h01101 := F.depthFiveLocalH3_swap23
    e c z package hcore 0 1 0 1 1 h01011
  have h01110 := F.depthFiveLocalH3_swap34
    e c z package hcore 0 1 1 0 1 h01101
  have h10011 := F.depthFiveLocalH3_swap01
    e c z package hcore 0 1 0 1 1 h01011
  have h10101 := F.depthFiveLocalH3_swap23
    e c z package hcore 1 0 0 1 1 h10011
  have h10110 := F.depthFiveLocalH3_swap34
    e c z package hcore 1 0 1 0 1 h10101
  have h11001 := F.depthFiveLocalH3_swap12
    e c z package hcore 1 0 1 0 1 h10101
  have h11010 := F.depthFiveLocalH3_swap34
    e c z package hcore 1 1 0 0 1 h11001
  have h11100 := F.depthFiveLocalH3_swap23
    e c z package hcore 1 1 0 1 0 h11010
  have h00011 := F.depthFiveHeadZero_localH3
    e c z package hcore S 0 0 1 1 h10011
  have h00101 := F.depthFiveLocalH3_swap23
    e c z package hcore 0 0 0 1 1 h00011
  have h00110 := F.depthFiveLocalH3_swap34
    e c z package hcore 0 0 1 0 1 h00101
  have h01001 := F.depthFiveLocalH3_swap12
    e c z package hcore 0 0 1 0 1 h00101
  have h01010 := F.depthFiveLocalH3_swap34
    e c z package hcore 0 1 0 0 1 h01001
  have h01100 := F.depthFiveLocalH3_swap23
    e c z package hcore 0 1 0 1 0 h01010
  have h10001 := F.depthFiveLocalH3_swap01
    e c z package hcore 0 1 0 0 1 h01001
  have h10010 := F.depthFiveLocalH3_swap34
    e c z package hcore 1 0 0 0 1 h10001
  have h10100 := F.depthFiveLocalH3_swap23
    e c z package hcore 1 0 0 1 0 h10010
  have h11000 := F.depthFiveLocalH3_swap12
    e c z package hcore 1 0 1 0 0 h10100
  have h00001 := F.depthFiveHeadZero_localH3
    e c z package hcore S 0 0 0 1 h10001
  have h00010 := F.depthFiveLocalH3_swap34
    e c z package hcore 0 0 0 0 1 h00001
  have h00100 := F.depthFiveLocalH3_swap23
    e c z package hcore 0 0 0 1 0 h00010
  have h01000 := F.depthFiveLocalH3_swap12
    e c z package hcore 0 0 1 0 0 h00100
  have h10000 := F.depthFiveLocalH3_swap01
    e c z package hcore 0 1 0 0 0 h01000
  have h00000 := F.depthFiveHeadZero_localH3
    e c z package hcore S 0 0 0 0 h10000
  fin_cases a <;> fin_cases b <;> fin_cases c₁ <;> fin_cases d <;>
    fin_cases k
  · exact h00000
  · exact h00001
  · exact h00010
  · exact h00011
  · exact h00100
  · exact h00101
  · exact h00110
  · exact h00111
  · exact h01000
  · exact h01001
  · exact h01010
  · exact h01011
  · exact h01100
  · exact h01101
  · exact h01110
  · exact h01111
  · exact h10000
  · exact h10001
  · exact h10010
  · exact h10011
  · exact h10100
  · exact h10101
  · exact h10110
  · exact h10111
  · exact h11000
  · exact h11001
  · exact h11010
  · exact h11011
  · exact h11100
  · exact h11101
  · exact h11110
  · exact h11111

private theorem DirectionWord.exists_eq_word5 (word : DirectionWord 5) :
    ∃ a b c d k : Fin 2, word = word5 a b c d k := by
  rcases word with ⟨directions, hlength⟩
  rcases directions with _ | ⟨a, directions⟩
  · simp at hlength
  rcases directions with _ | ⟨b, directions⟩
  · simp at hlength
  rcases directions with _ | ⟨c, directions⟩
  · simp at hlength
  rcases directions with _ | ⟨d, directions⟩
  · simp at hlength
  rcases directions with _ | ⟨k, directions⟩
  · simp at hlength
  have hnil : directions = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hlength
    omega
  subst directions
  exact ⟨a, b, c, d, k, by
    apply Subtype.ext
    rfl⟩

/-- Word-indexed form of the complete depth-five boundary gain. -/
theorem RootData.DepthFourPackage.depthFiveState_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (S : BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore))
    (word : DirectionWord 5) :
    RootData.DepthFourLocalH3 package.core
      (package.level.state word) (T z) := by
  obtain ⟨a, b, c₁, d, k, rfl⟩ := DirectionWord.exists_eq_word5 word
  exact F.depthFiveTuple_localH3 e c z package hcore S a b c₁ d k

/-- Every depth-five state carries both finite-jet interfaces required by
the next simultaneous reflection. -/
theorem RootData.DepthFourPackage.exists_depthFiveStateLocalFiniteJets
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (S : BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore))
    (word : DirectionWord 5) :
    let child := package.level.state word
    ∃ (r : ℝ) (H : Fin 2 → CoordinatePlane → ℝ)
        (N Q : CoordinatePlane → ℝ),
      0 < r ∧
      let K := closedBall (T z) (r / 4) ∩ upperHalfPlane
      let V := ball (T z) (r / 4) ∩ openUpperHalfPlane
      Nonempty (LocalUpperWeakFiniteJet 3 V
        (boundaryJet child.value child.gradient child.hessian
          (fun i ↦ K.indicator (H i)) (K.indicator N) (K.indicator Q))) ∧
      Nonempty (SymmetricUpperWeakFiniteJet 3 V) := by
  dsimp only
  let child := package.level.state word
  let base : InteriorApprox child.value child.gradient child.hessian := by
    simpa [child, BoundaryReflectionPackage.level] using
      package.interiorApprox (DirectionWord.tail word) (DirectionWord.head word)
  obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
      Q, hQL, hQnormal⟩ :=
    F.depthFiveState_localH3 e c z package hcore S word
  refine ⟨r, H, N, Q, hr, ?_, ?_⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
      base (T z) r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hmixed hNL hnormal hQL hQnormal⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
      base (T z) r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hNL hnormal hQL hQnormal⟩

/-- The complete depth-five level is again a simultaneous finite-jet family,
so the arbitrary successor constructor may be applied once more. -/
theorem RootData.DepthFourPackage.exists_depthFiveBoundaryFiniteJetFamily
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (S : BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore)) :
    Nonempty (BoundaryFiniteJetFamily 5 package.level (T z)) := by
  classical
  choose r H N Q hr hlocal hsymm using fun word ↦
    F.exists_depthFiveStateLocalFiniteJets e c z package hcore S word
  exact ⟨
    { radius := r
      H := H
      N := N
      Q := Q
      radius_pos := hr
      localJet := fun word ↦ Classical.choice (hlocal word)
      symmetricJet := fun word ↦ Classical.choice (hsymm word) }⟩

/-- A second application of the arbitrary successor builds all sixty-four
depth-six weak H² states while retaining the inclusion of the new equation
core in the depth-five core. -/
theorem RootData.DepthFourPackage.exists_depthSixReflectionPackageWithCore
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (S : BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore)) :
    Nonempty { next : BoundaryReflectionPackage 5 package.level (T z) //
      next.core ⊆ package.core } := by
  obtain ⟨family⟩ :=
    F.exists_depthFiveBoundaryFiniteJetFamily e c z package hcore S
  obtain ⟨next, hcarrier⟩ := BoundaryReflectionPackage.nonemptyWithin
    family package.carrier_open package.center_mem_carrier
  exact ⟨⟨next, fun x hx ↦
    package.carrier_upper ⟨hcarrier hx, next.core_upper hx⟩⟩⟩

/-- The depth-six successor retains the exact differentiated weak equation
for every one of its sixty-four states. -/
theorem RootData.DepthFourPackage.exists_depthSixReflectionPackageAndEquations
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (S : BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore)) :
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    Nonempty { next : { next : BoundaryReflectionPackage 5
        package.level (T z) // next.core ⊆ package.core } //
      ∀ child : DirectionWord 6,
        BoundarySuccessorEquation A
          (package.level.state (DirectionWord.tail child))
          (next.1.level.state child)
          (F.depthFiveLocalEquationFirstJet e c z package hcore
            (DirectionWord.tail child))
          (DirectionWord.head child) next.1.core } := by
  dsimp only
  obtain ⟨next, hnextCore⟩ :=
    F.exists_depthSixReflectionPackageWithCore e c z package hcore S
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  have hA (i j : Fin 2) : ContDiffOn ℝ 2 (A i j) next.core := by
    exact ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).mono
      (fun x hx ↦ HalfSpaceWithinApprox.open_upper_subset
        (next.core_upper hx))
  refine ⟨⟨⟨next, hnextCore⟩, ?_⟩⟩
  exact next.successorEquationFamily A
    (fun word ↦ F.depthFiveLocalEquationFirstJet e c z package hcore word)
    hnextCore hA

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.state_hessian_swap_newest_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.state_hessian_swap_newest_row

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveTangential_localH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveTangential_localH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveLastZero_localH3_of_lastOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveLastZero_localH3_of_lastOne

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveState_hessian_swap_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveState_hessian_swap_adjacent

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveLocalH3_swap_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveLocalH3_swap_adjacent

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveTuple_localH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveTuple_localH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveState_localH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveState_localH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthFiveBoundaryFiniteJetFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthFiveBoundaryFiniteJetFamily

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthSixReflectionPackageWithCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthSixReflectionPackageWithCore

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthSixReflectionPackageAndEquations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthSixReflectionPackageAndEquations

end AxiomCheck
