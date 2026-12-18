module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthFourTrace
public import SteklovLean.RiemannianHalfSpaceGeometricBoundaryEnergy
public import SteklovLean.NestedInteriorCutoffs
public import SteklovLean.HalfSpaceEnergyCutoff
public import SteklovLean.BoundaryEnergyLocalization
public import SteklovLean.RiemannianCenteredTangentialH3Closure
public import SteklovLean.RiemannianCenteredNormalH3Closure

@[expose] public section

/-!
# Boundary energy for the pure tangential depth-four state

The complete localized depth-four source, retained equation, compact odd
support, and zero trace are fed into the geometric difference-quotient
theorem.  Only the pure tangential word `[1, 1, 1]` enters this step directly.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open HalfSpaceDirichletDifference HalfSpaceDirichletOddExtension
open HalfSpaceTangentialTranslation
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

/-- The pure tangential depth-four state satisfies the uniform localized
difference-quotient estimate for its Hessian.  Its source is the complete
depth-four load, not merely the derivative of the preceding load. -/
theorem RootData.DepthFourPackage.exists_tangentialUniformEnergy
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    let child := transportedState (F.state e c z 1 1 1 1)
    ∃ (η : CoordinatePlane → ℝ) (δ N : ℝ),
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (η =ᶠ[nhds (T z)] fun _ ↦ (1 : ℝ)) ∧ 0 < δ ∧ 0 < N ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        Integrable (fun x ↦ η x ^ 2 *
          ∑ i : Fin 2, (difference (child.hessian 1 i) s x) ^ 2)
          (volume.restrict upperHalfPlane) ∧
        (∫ x, η x ^ 2 * ∑ i : Fin 2,
          (difference (child.hessian 1 i) s x) ^ 2
          ∂(volume.restrict upperHalfPlane)) ≤ N := by
  dsimp only
  let child := transportedState (F.state e c z 1 1 1 1)
  obtain ⟨S⟩ := F.exists_sourcePackage e c z
  let W := S.U ∩ data.coreCarrier
  have hW : IsOpen W := S.U_open.inter data.coreCarrier_open
  have hcenterW : T z ∈ W := ⟨S.center_mem, data.center_mem_coreCarrier⟩
  obtain ⟨r, η, _ψ, hr, hballCompact, hballConvex, hballW,
      hη, hηc, hηsupport, hηone, hηrange, _hψ, _hψc, _hψsupport,
      _hψone, _hψrange, hηthree, hshift⟩ :=
    NestedInteriorCutoffs.nested hW hcenterW
  obtain ⟨B, hB, hηderiv⟩ :=
    HalfSpaceEnergyCutoff.derivative_bound η (hη.of_le (by norm_num)) hηc
  obtain ⟨K₀, hK₀, hz₀⟩ :=
    F.exists_tangentialOddSupport e c z 1 1 1 1
  let C : Set CoordinatePlane :=
    Metric.closedBall (T z) (4 * r) ∩ upperHalfPlane
  let K : Set E := q '' C
  have hupperClosed : IsClosed upperHalfPlane :=
    isClosed_le continuous_const (continuous_apply 0)
  have hupperConvex : Convex ℝ upperHalfPlane := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ (a • x + b • y) 0
    change 0 ≤ x 0 at hx
    change 0 ≤ y 0 at hy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  have hCcompact : IsCompact C := hballCompact.inter_right hupperClosed
  have hCconvex : Convex ℝ C := hballConvex.inter hupperConvex
  have hK : IsCompact K := hCcompact.image
    (affine (coordinateFrame e) (-coordinateFrame e z)).symm.continuous
  have hconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨x, hx, rfl⟩
    rcases hy with ⟨y, hy, rfl⟩
    refine ⟨a • x + b • y, hCconvex hx hy ha hb hab, ?_⟩
    simp only [affine_symm_apply, sub_eq_add_neg, map_add, map_smul]
    have hc : (coordinateFrame e).symm (- -coordinateFrame e z) =
        a • (coordinateFrame e).symm (- -coordinateFrame e z) +
          b • (coordinateFrame e).symm (- -coordinateFrame e z) := by
      rw [← add_smul, hab, one_smul]
    calc
      _ = a • (coordinateFrame e).symm x +
          b • (coordinateFrame e).symm y +
          (a • (coordinateFrame e).symm (- -coordinateFrame e z) +
            b • (coordinateFrame e).symm (- -coordinateFrame e z)) :=
        congrArg (fun w ↦ a • (coordinateFrame e).symm x +
          b • (coordinateFrame e).symm y + w) hc
      _ = _ := by module
  have hKT : K ⊆ (extChartAt I c).target := by
    rintro _ ⟨x, hxC, rfl⟩
    have hxW : x ∈ W := hballW hxC.1
    have hqr := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z data.center_boundary hxC.2
    apply data.coefficientPlateau_chart (q x) hqr
    simpa only [Homeomorph.apply_symm_apply] using
      data.coreCarrier_coefficientPlateau hxW.2
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    BoundaryEnergyLocalization.small_step (coordinateAxis (1 : Fin 2)) hr hr
  have hηU : tsupport η ∩ upperHalfPlane ⊆ S.U := by
    intro x hx
    exact (hballW (Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp (hηsupport hx.1)).le.trans (by linarith)))).1
  have hend : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ → q x ∈ K ∧ q (tangentShift s x) ∈ K := by
    intro x hx s hs
    have hs' : ‖s • coordinateAxis (1 : Fin 2)‖ < r := by
      have H := (hsmall s hs).2.2
      linarith
    have hx3 := hηthree hx.1
    have hxs3 := hshift x hx.1 (coordinateAxis (1 : Fin 2)) s hs'
    have hclosed (y : CoordinatePlane)
        (hy : y ∈ Metric.closedBall (T z) (3 * r))
        (hyUpper : y ∈ upperHalfPlane) : y ∈ C :=
      ⟨Metric.mem_closedBall.mpr
        ((Metric.mem_closedBall.mp hy).trans (by linarith)), hyUpper⟩
    have hshiftUpper : tangentShift s x ∈ upperHalfPlane := by
      simpa [tangentShift, upperHalfPlane, boundaryPoint] using hx.2
    constructor
    · exact ⟨x, hclosed x hx3 hx.2, rfl⟩
    · refine ⟨tangentShift s x, ?_, rfl⟩
      apply hclosed _ _ hshiftUpper
      have heq : boundaryPoint s = s • coordinateAxis (1 : Fin 2) := by
        ext i
        fin_cases i <;> simp [boundaryPoint, coordinateAxis]
      simpa only [tangentShift, heq] using hxs3
  have hplateau : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ →
        data.coefficientCutoff (q x) = 1 ∧
          data.coefficientCutoff (q (tangentShift s x)) = 1 := by
    intro x hx s hs
    have he := hend x hx s hs
    constructor
    · rcases he.1 with ⟨y, hy, hxy⟩
      rw [← hxy]
      exact data.coefficientPlateau_one y
        (data.coreCarrier_coefficientPlateau (hballW hy.1).2)
    · rcases he.2 with ⟨y, hy, hxy⟩
      rw [← hxy]
      exact data.coefficientPlateau_one y
        (data.coreCarrier_coefficientPlateau (hballW hy.1).2)
  let ρ : CoordinatePlane → ℝ := fun x ↦
    S.η x * D.depthFourSource e c z 1 1 1 1 x
  let dρ : Fin 2 → CoordinatePlane → ℝ := fun direction x ↦
    S.η x * F.physicalSourceExpressionDerivative e c z 1 1 1 1 direction x +
      D.depthFourSource e c z 1 1 1 1 x *
        fderiv ℝ S.η x (coordinateAxis direction)
  have horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ S.U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, VariableEllipticWeakDivergence.flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient
              e c z data.coefficientCutoff) child.gradient i x *
              fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * φ x := by
    intro φ hφ hφc hφzero hφU
    simpa only [ρ, child] using
      F.zeroBoundaryEquation e c z S 1 1 1 1 φ hφ hφc hφzero hφU
  obtain ⟨δ, N, hδ, hN, _hδle, henergy⟩ :=
    RiemannianHalfSpaceGeometricBoundaryEnergy.uniform_of_localized_metric
      e c z (F.interiorApprox e c z 1 1 1 1)
      (F.tangential_valueTrace_zero e c z)
      hK₀ hz₀ η hη hηc S.U S.U_open hηU B hB.le
      (fun x ↦ by
        have hx := hηrange x
        nlinarith [hx.1, hx.2])
      hηderiv data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      ρ dρ (S.sourceApprox 1 1 1 1) horig hK hconv hKT δ₀ hδ₀ hend
      hplateau data.center_boundary
  exact ⟨η, δ, N, hη, hηc, hηone (T z)
    (Metric.mem_closedBall.mpr (by simp [hr.le])), hδ, hN, henergy⟩

/-- The uniform difference-quotient estimate produces local `L²` weak
tangential derivatives of both Hessian components of the `[1,1,1]`
depth-four state. -/
theorem RootData.DepthFourPackage.exists_tangentialLocalThirdDerivatives
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    let child := transportedState (F.state e c z 1 1 1 1)
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ, ∀ i : Fin 2,
        MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
          (Metric.closedBall (T z) r)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 i) (H i) (coordinateAxis 1)
          (Metric.closedBall (T z) r ∩ openUpperHalfPlane) := by
  dsimp only
  let child := transportedState (F.state e c z 1 1 1 1)
  obtain ⟨η, δ, N, hη, hηc, hηone, hδ, hN, henergy⟩ :=
    F.exists_tangentialUniformEnergy e c z
  have hJ (i : Fin 2) : MemLp (child.hessian 1 i) 2
      (volume.restrict upperHalfPlane) :=
    (F.interiorApprox e c z 1 1 1 1).second_memLp 1 i
  have hJ1 (i : Fin 2) : Integrable (child.hessian 1 i)
      (volume.restrict upperHalfPlane) :=
    HalfSpaceCompactReadingL1.integrable
      (transportedState_hessian_hasCompactSupport
        (F.state e c z 1 1 1 1)
        (fun j i ↦ F.state_hessian_hasCompactSupport e c z 1 1 1 1 j i) 1 i)
      (hJ i)
  obtain ⟨r, hr, _hplateau, H, hH⟩ :=
    HalfSpaceUniformEnergyTangentialDerivative.exists_local_weak_derivatives_finite
      η (hη.of_le (by norm_num)) hηc (T z) hηone
      (fun i ↦ child.hessian 1 i) hJ hJ1 δ N hδ hN.le
      (fun s hs ↦ (henergy s hs).2)
  exact ⟨r, hr, H, hH⟩

/-- Weak mixed-derivative symmetry turns the tangential derivative of the
mixed Hessian component into the normal derivative of the pure tangential
component. -/
theorem RootData.DepthFourPackage.exists_tangentialLocalThirdDerivativesWithMixed
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    let child := transportedState (F.state e c z 1 1 1 1)
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (Metric.closedBall (T z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (Metric.closedBall (T z) r ∩ openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (Metric.closedBall (T z) r ∩ openUpperHalfPlane) := by
  dsimp only
  let child := transportedState (F.state e c z 1 1 1 1)
  obtain ⟨r, hr, H, hH⟩ :=
    F.exists_tangentialLocalThirdDerivatives e c z
  let U := Metric.closedBall (T z) r ∩ openUpperHalfPlane
  have hrow (i : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (child.gradient 1) (child.hessian 1 i) (coordinateAxis i) U :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox
        (F.interiorApprox e c z 1 1 1 1) 1) i).restrict
          inter_subset_right
  have hmixed : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0) U :=
    WeakMixedDerivativeRecovery.recover volume (hrow 0) (hrow 1) (hH 0).2
  exact ⟨r, hr, H, hH, hmixed⟩


/-- The retained depth-four equation recovers the two remaining normal
third derivatives.  Thus the pure tangential depth-four state has a complete
local third-order weak jet at the boundary point. -/
theorem RootData.DepthFourPackage.exists_tangentialLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    let child := transportedState (F.state e c z 1 1 1 1)
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (Metric.closedBall (T z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (Metric.closedBall (T z) r ∩ openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (Metric.closedBall (T z) r ∩ openUpperHalfPlane) ∧
        ∃ N : CoordinatePlane → ℝ,
          MemLp N 2 (volume.restrict
            (Metric.closedBall (T z) (r / 2) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 0) N (coordinateAxis 0)
            (Metric.ball (T z) (r / 2) ∩ openUpperHalfPlane) ∧
          ∃ Q : CoordinatePlane → ℝ,
            MemLp Q 2 (volume.restrict
              (Metric.closedBall (T z) (r / 4) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 0 0) Q (coordinateAxis 0)
              (Metric.ball (T z) (r / 4) ∩ openUpperHalfPlane) := by
  dsimp only
  let child := transportedState (F.state e c z 1 1 1 1)
  let base := F.interiorApprox e c z 1 1 1 1
  obtain ⟨r₀, hr₀, H, hH, hmixed⟩ :=
    F.exists_tangentialLocalThirdDerivativesWithMixed e c z
  obtain ⟨S⟩ := F.exists_sourcePackage e c z
  let W := S.U ∩ data.coreCarrier
  have hW : IsOpen W := S.U_open.inter data.coreCarrier_open
  have hcenterW : T z ∈ W := ⟨S.center_mem, data.center_mem_coreCarrier⟩
  obtain ⟨ε, hε, hεball⟩ :=
    Metric.mem_nhds_iff.mp (hW.mem_nhds hcenterW)
  let r := min (r₀ / 2) (ε / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hrr₀ : r ≤ r₀ := by
    exact (min_le_left _ _).trans (by linarith)
  have hrε : r < ε := by
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclosedR : Metric.closedBall (T z) r ⊆
      Metric.closedBall (T z) r₀ :=
    Metric.closedBall_subset_closedBall hrr₀
  have hclosedW : Metric.closedBall (T z) r ⊆ W := by
    intro x hx
    apply hεball
    exact Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hx).trans_lt hrε)
  have hHL (i : Fin 2) : MemLp (H i) 2
      ((volume.restrict upperHalfPlane).restrict
        (Metric.closedBall (T z) r)) :=
    (hH i).1.mono_measure (Measure.restrict_mono hclosedR le_rfl)
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (Metric.closedBall (T z) r ∩ openUpperHalfPlane) :=
    (hH i).2.restrict (fun _ hx ↦ ⟨hclosedR hx.1, hx.2⟩)
  have hmixed' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (Metric.closedBall (T z) r ∩ openUpperHalfPlane) :=
    hmixed.restrict (fun _ hx ↦ ⟨hclosedR hx.1, hx.2⟩)
  have hhalfW : RiemannianCenteredTangentialH3Closure.centeredHalfBall
      (T z) r ⊆ W := by
    intro x hx
    exact hclosedW (Metric.ball_subset_closedBall hx.2)
  have hplateau : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r,
      data.coefficientCutoff (q x) = 1 := by
    intro x hx
    exact data.coefficientPlateau_one x
      (data.coreCarrier_coefficientPlateau (hhalfW hx).2)
  have htarget : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r,
      q x ∈ (extChartAt I c).target := by
    intro x hx
    have hqr := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z data.center_boundary hx.1
    apply data.coefficientPlateau_chart (q x) hqr
    simpa only [Homeomorph.apply_symm_apply] using
      data.coreCarrier_coefficientPlateau (hhalfW hx).2
  let ρ : CoordinatePlane → ℝ := fun x ↦
    S.η x * D.depthFourSource e c z 1 1 1 1 x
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
    have hφU : tsupport φ ∩ upperHalfPlane ⊆ S.U :=
      fun x hx ↦ (hhalfW (hφhalf hx)).1
    simpa only [ρ] using
      F.zeroBoundaryEquation e c z S 1 1 1 1 φ hφ hφc hφzero hφU
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary base (S.sourceApprox 1 1 1 1)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed' horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary base (S.sourceApprox 1 1 1 1)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, H, ?_, hmixed', N, hNL, hnormal, Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩

/-- Package the complete local third-order gain for the `[1,1,1]` state
in the finite-jet interfaces used by the recursive reflection machinery. -/
theorem RootData.DepthFourPackage.exists_tangentialLocalFiniteJets
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    let child := transportedState (F.state e c z 1 1 1 1)
    ∃ (r : ℝ) (H : Fin 2 → CoordinatePlane → ℝ)
        (N Q : CoordinatePlane → ℝ),
      0 < r ∧
      let K := Metric.closedBall (T z) (r / 4) ∩ upperHalfPlane
      let V := Metric.ball (T z) (r / 4) ∩ openUpperHalfPlane
      Nonempty (LocalUpperWeakFiniteJet 3 V
        (boundaryJet child.value child.gradient child.hessian
          (fun i ↦ K.indicator (H i)) (K.indicator N) (K.indicator Q))) ∧
      Nonempty (SymmetricUpperWeakFiniteJet 3 V) := by
  dsimp only
  let child := transportedState (F.state e c z 1 1 1 1)
  let base := F.interiorApprox e c z 1 1 1 1
  obtain ⟨r, hr, H, hH, hmixed, N, hNL, hnormal, Q, hQL, hQnormal⟩ :=
    F.exists_tangentialLocalH3 e c z
  refine ⟨r, H, N, Q, hr, ?_, ?_⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
      base (T z) r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hmixed hNL hnormal hQL hQnormal⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
      base (T z) r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hNL hnormal hQL hQnormal⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_tangentialUniformEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_tangentialUniformEnergy

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_tangentialLocalThirdDerivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_tangentialLocalThirdDerivatives

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_tangentialLocalThirdDerivativesWithMixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_tangentialLocalThirdDerivativesWithMixed

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_tangentialLocalH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_tangentialLocalH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_tangentialLocalFiniteJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_tangentialLocalFiniteJets

end AxiomCheck
