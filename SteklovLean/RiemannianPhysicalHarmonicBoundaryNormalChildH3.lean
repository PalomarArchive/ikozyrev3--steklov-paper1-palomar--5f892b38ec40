module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryTangentialGrandchild

@[expose] public section

/-!
# Full local third-order closure for the reflected normal child

The tangential child's fourth-order jet already contains, by weak mixed
derivative symmetry, every fourth-order component needed for the normal
child except the pure-normal one.  The retained equation for the normal
child supplies that last component by one normal-flux inversion.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open HalfSpaceBoundaryLimits
open HalfSpaceWithinApprox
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
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "q" => Homeomorph.symm T
local notation "ν" => volume.restrict upperHalfPlane

/-- Arrow-coordinate state of the reflected normal child. -/
abbrev RootData.normalChild
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :=
  transportedState (RootData.reflectedChildState e c z data 0)

/-- The normal child's `11` Hessian slot is the tangential child's `10`
slot on the physical core. -/
theorem RootData.normalChild_hessian_one_one
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    {x : CoordinatePlane} (hx : x ∈ data.core) :
    data.normalChild.hessian 1 1 x = data.tangentialChild.hessian 1 0 x := by
  change (RootData.reflectedChildState e c z data 0).hessian 1 1
      (pairToArrow.symm x) =
    (RootData.reflectedChildState e c z data 1).hessian 1 0
      (pairToArrow.symm x)
  rw [RootData.reflectedChildState_hessian e c z data 0 1 1 hx,
    RootData.reflectedChildState_hessian e c z data 1 1 0 hx]
  rfl

/-- The normal child's `10` Hessian slot is the tangential child's `00`
slot on the physical core. -/
theorem RootData.normalChild_hessian_one_zero
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    {x : CoordinatePlane} (hx : x ∈ data.core) :
    data.normalChild.hessian 1 0 x = data.tangentialChild.hessian 0 0 x := by
  change (RootData.reflectedChildState e c z data 0).hessian 1 0
      (pairToArrow.symm x) =
    (RootData.reflectedChildState e c z data 1).hessian 0 0
      (pairToArrow.symm x)
  rw [RootData.reflectedChildState_hessian e c z data 0 1 0 hx,
    RootData.reflectedChildState_hessian e c z data 1 0 0 hx]
  rfl

/-- The retained normal-child equation gives all four local third-order
components of that child.  The first three are transported from the already
closed tangential-child jet; only the pure-normal component uses a new flux
inversion. -/
theorem RootData.exists_reflectedNormalChildLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    let child := data.normalChild
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((ν).restrict (closedBall (T z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (closedBall (T z) r ∩ openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (closedBall (T z) r ∩ openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (closedBall (T z) (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 0) N (coordinateAxis 0)
            (ball (T z) (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ Q : CoordinatePlane → ℝ,
            MemLp Q 2 (volume.restrict
              (closedBall (T z) (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 0 0) Q (coordinateAxis 0)
              (ball (T z) (r / 4) ∩ openUpperHalfPlane) := by
  dsimp only
  let tangent := data.tangentialChild
  let child := data.normalChild
  let tangentBase := RootData.reflectedChildInteriorApprox e c z data 1
  let childBase := RootData.reflectedChildInteriorApprox e c z data 0
  obtain ⟨r₀, hr₀, A, hA, _hmixed, B, hBL, hBnormal, C, hCL, hCnormal⟩ :=
    RootData.exists_reflectedTangentialChildLocalH3 e c z data
  obtain ⟨P⟩ := RootData.exists_boundarySourcePackage e c z data 0
  obtain ⟨ε, hε, hεball⟩ :=
    Metric.mem_nhds_iff.mp (P.U_open.mem_nhds P.center_mem)
  let r := min (r₀ / 8) (ε / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hrr₀ : r < r₀ / 4 := by
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrε : r < ε := by
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclosedU : closedBall (T z) r ⊆ P.U := by
    intro x hx
    apply hεball
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hrε)
  have hclosedCore : closedBall (T z) r ∩ openUpperHalfPlane ⊆ data.core := by
    intro x hx
    exact P.U_core ⟨hclosedU hx.1, hx.2⟩
  let Vmix := ball (T z) (r₀ / 2) ∩ openUpperHalfPlane
  have hrow (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.gradient 0) (tangent.hessian 0 i) (coordinateAxis i) Vmix :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox
        tangentBase 0) i).restrict inter_subset_right
  have hsymmν : tangent.hessian 1 0 =ᵐ[ν] tangent.hessian 0 1 :=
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
  have htargetV : closedBall (T z) r ∩ openUpperHalfPlane ⊆ Vmix := by
    intro x hx
    exact ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt
      (hrr₀.trans (by linarith))), hx.2⟩
  have htan0 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) (H 0) (coordinateAxis 1)
      (closedBall (T z) r ∩ openUpperHalfPlane) := by
    apply (h00B.restrict htargetV).congr_on
    · intro x hx
      exact (RootData.normalChild_hessian_one_zero e c z data (hclosedCore hx)).symm
    · intro _ _
      rfl
  have htan1 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 1) (coordinateAxis 1)
      (closedBall (T z) r ∩ openUpperHalfPlane) := by
    apply ((hA 0).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩)).congr_on
    · intro x hx
      exact (RootData.normalChild_hessian_one_one e c z data (hclosedCore hx)).symm
    · intro _ _
      rfl
  have hHL (i : Fin 2) : MemLp (H i) 2 ((ν).restrict (closedBall (T z) r)) := by
    fin_cases i
    · change MemLp B 2 ((volume.restrict upperHalfPlane).restrict
        (closedBall (T z) r))
      have hsub : closedBall (T z) r ∩ upperHalfPlane ⊆
          closedBall (T z) (r₀ / 2) ∩ upperHalfPlane := by
        intro x hx
        exact ⟨closedBall_subset_closedBall (le_of_lt
          (hrr₀.trans (by linarith))) hx.1, hx.2⟩
      have hm := hBL.mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [Measure.restrict_restrict measurableSet_closedBall]
      simpa only [inter_comm] using hm
    · change MemLp (A 0) 2 ((volume.restrict upperHalfPlane).restrict
        (closedBall (T z) r))
      exact (hA 0).1.mono_measure
        (Measure.restrict_mono (closedBall_subset_closedBall
          (by linarith [hrr₀])) le_rfl)
  have hhalfU : RiemannianCenteredTangentialH3Closure.centeredHalfBall
      (T z) r ⊆ P.U := by
    intro x hx
    exact hclosedU (ball_subset_closedBall hx.2)
  have hplateau : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r,
      data.coefficientCutoff (q x) = 1 := by
    intro x hx
    exact data.coefficientPlateau_one x
      (data.coreCarrier_coefficientPlateau (P.U_carrier (hhalfU hx)))
  have htarget : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r,
      q x ∈ (extChartAt I c).target := by
    intro x hx
    have hqr := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z data.center_boundary hx.1
    apply data.coefficientPlateau_chart (q x) hqr
    simpa only [Homeomorph.apply_symm_apply] using
      data.coreCarrier_coefficientPlateau (P.U_carrier (hhalfU hx))
  let ρ : CoordinatePlane → ℝ := fun x ↦ P.η x *
    RootData.reflectedChildSource e c z data 0 (pairToArrow.symm x)
  have horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, VariableEllipticWeakDivergence.flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient
              e c z data.coefficientCutoff) child.gradient i x *
              fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * φ x := by
    intro φ hφ hφc hφzero hφhalf
    have hφU : tsupport φ ∩ upperHalfPlane ⊆ P.U := hφhalf.trans hhalfU
    simpa only [ρ, VariableEllipticWeakDivergence.flux, Finset.sum_mul] using
      P.equation φ hφ hφc hφzero hφU
  have hCnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) C (coordinateAxis 0)
      (ball (T z) (r / 2) ∩ openUpperHalfPlane) := by
    apply (hCnormal.restrict (fun x hx ↦ ?_)).congr_on
    · intro x hx
      exact (RootData.normalChild_hessian_one_zero e c z data
        (P.U_core ⟨hclosedU (ball_subset_closedBall
          (mem_ball.mpr ((mem_ball.mp hx.1).trans (by linarith)))), hx.2⟩)).symm
    · intro _ _
      rfl
    · exact ⟨mem_ball.mpr ((mem_ball.mp hx.1).trans
        (lt_of_lt_of_le (by linarith) (le_of_lt hrr₀))), hx.2⟩
  have hCL' : MemLp C 2 (volume.restrict
      (closedBall (T z) (r / 2) ∩ upperHalfPlane)) := by
    apply hCL.mono_measure
    apply Measure.restrict_mono
    · intro x hx
      exact ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩
    · exact le_rfl
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary childBase P.sourceApprox
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL
      (fun i ↦ by fin_cases i <;> assumption) C hCL' hCnormal' horig
  refine ⟨r, hr, H, ?_, ?_, C, hCL', hCnormal', Q, hQL, hQnormal⟩
  · intro i
    refine ⟨hHL i, ?_⟩
    fin_cases i
    · exact htan0
    · exact htan1
  · change WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) B (coordinateAxis 0)
      (closedBall (T z) r ∩ openUpperHalfPlane)
    apply (hBnormal.restrict (fun _ hx ↦
      ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt
        (hrr₀.trans (by linarith))), hx.2⟩)).congr_on
    · intro x hx
      exact (RootData.normalChild_hessian_one_one e c z data (hclosedCore hx)).symm
    · intro _ _
      rfl

/-- Package the normal child's analytic `H³` gain in the same two finite-jet
interfaces used by the reflected successor construction. -/
theorem RootData.exists_reflectedNormalChildLocalFiniteJets
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    let child := data.normalChild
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
  let child := data.normalChild
  let base := RootData.reflectedChildInteriorApprox e c z data 0
  obtain ⟨r, hr, H, hH, hmixed, N, hNL, hnormal, Q, hQL, hQnormal⟩ :=
    RootData.exists_reflectedNormalChildLocalH3 e c z data
  refine ⟨r, H, N, Q, hr, ?_, ?_⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
      base (T z) r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hmixed hNL hnormal hQL hQnormal⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
      base (T z) r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hNL hnormal hQL hQnormal⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedNormalChildLocalH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedNormalChildLocalH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedNormalChildLocalFiniteJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedNormalChildLocalFiniteJets

end AxiomCheck
