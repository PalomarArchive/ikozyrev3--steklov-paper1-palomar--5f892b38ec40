module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryEnergyCycle
public import SteklovLean.RiemannianCenteredTangentialH3Closure
public import SteklovLean.RiemannianCenteredNormalH3Closure

@[expose] public section

/-!
# Full local third-order closure for the reflected tangential child

The tangential energy output is shrunk to a half-ball contained in one
source plateau.  The inhomogeneous tangential and normal closure theorems can
then be applied successively to the retained physical child equation.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open HalfSpaceDirichletDifference HalfSpaceTangentialTranslation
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

/-- The retained equation gives all four local third-order components of the
reflected tangential child.  The load is the genuine differentiated physical
source, localized by a seam-crossing cutoff with an actual first-order
approximation. -/
theorem RootData.exists_reflectedTangentialChildLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    let child := transportedState (RootData.reflectedChildState e c z data 1)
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
  let child := transportedState (RootData.reflectedChildState e c z data 1)
  let base := RootData.reflectedChildInteriorApprox e c z data 1
  obtain ⟨r₀, hr₀, H, hH, hmixed⟩ :=
    RootData.exists_reflectedTangentialLocalThirdDerivativesWithMixed
      e c z data
  obtain ⟨P⟩ := RootData.exists_boundarySourcePackage e c z data 1
  obtain ⟨ε, hε, hεball⟩ :=
    Metric.mem_nhds_iff.mp (P.U_open.mem_nhds P.center_mem)
  let r := min (r₀ / 2) (ε / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hrr₀ : r ≤ r₀ := by
    exact (min_le_left _ _).trans (by linarith)
  have hrε : r < ε := by
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclosedR : closedBall (T z) r ⊆ closedBall (T z) r₀ :=
    closedBall_subset_closedBall hrr₀
  have hclosedU : closedBall (T z) r ⊆ P.U := by
    intro x hx
    apply hεball
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hrε)
  have hHL (i : Fin 2) : MemLp (H i) 2 ((ν).restrict (closedBall (T z) r)) :=
    (hH i).1.mono_measure (Measure.restrict_mono hclosedR le_rfl)
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall (T z) r ∩ openUpperHalfPlane) :=
    (hH i).2.restrict (fun _ hx ↦ ⟨hclosedR hx.1, hx.2⟩)
  have hmixed' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall (T z) r ∩ openUpperHalfPlane) :=
    hmixed.restrict (fun _ hx ↦ ⟨hclosedR hx.1, hx.2⟩)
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
    RootData.reflectedChildSource e c z data 1 (pairToArrow.symm x)
  let dρ : Fin 2 → CoordinatePlane → ℝ := fun direction x ↦
    P.η x * RootData.reflectedChildSourceDerivative e c z data 1 direction x +
      RootData.reflectedChildSource e c z data 1 (pairToArrow.symm x) *
        fderiv ℝ P.η x (coordinateAxis direction)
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
    have hφU : tsupport φ ∩ upperHalfPlane ⊆ P.U :=
      hφhalf.trans hhalfU
    simpa only [ρ, VariableEllipticWeakDivergence.flux, Finset.sum_mul] using
      P.equation φ hφ hφc hφzero hφU
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary base P.sourceApprox
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed' horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary base P.sourceApprox
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, H, ?_, hmixed', N, hNL, hnormal, Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩

/-- Package the analytic child `H³` gain in the two finite-jet interfaces
used by the recursive bootstrap.  Both jets use exactly the same smallest
closed half-ball and the same zero-extended representatives. -/
theorem RootData.exists_reflectedTangentialChildLocalFiniteJets
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    let child := transportedState (RootData.reflectedChildState e c z data 1)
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
  let child := transportedState (RootData.reflectedChildState e c z data 1)
  let base := RootData.reflectedChildInteriorApprox e c z data 1
  obtain ⟨r, hr, H, hH, hmixed, N, hNL, hnormal, Q, hQL, hQnormal⟩ :=
    RootData.exists_reflectedTangentialChildLocalH3 e c z data
  refine ⟨r, H, N, Q, hr, ?_, ?_⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
      base (T z) r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hmixed hNL hnormal hQL hQnormal⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
      base (T z) r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hNL hnormal hQL hQnormal⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedTangentialChildLocalH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedTangentialChildLocalH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedTangentialChildLocalFiniteJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedTangentialChildLocalFiniteJets

end AxiomCheck
