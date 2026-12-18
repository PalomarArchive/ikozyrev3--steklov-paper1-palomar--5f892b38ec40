module

public import SteklovLean.RiemannianPhysicalHarmonicBoundarySourceApprox
public import SteklovLean.RiemannianHalfSpaceGeometricBoundaryEnergy
public import SteklovLean.NestedInteriorCutoffs
public import SteklovLean.HalfSpaceEnergyCutoff
public import SteklovLean.BoundaryEnergyLocalization
public import SteklovLean.HalfSpaceUniformEnergyTangentialDerivative
public import SteklovLean.HalfSpaceCompactReadingL1
public import SteklovLean.WeakMixedDerivativeRecovery

@[expose] public section

/-!
# The retained boundary child enters the tangential energy cycle

The cutoff which localizes the differentiated source cannot also be the
energy cutoff: the source cutoff must be one on the equation region, whereas
the energy cutoff must be compactly supported inside it.  This file makes the
two levels explicit and applies the geometric half-space energy theorem to
the genuine reflected tangential child.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open HalfSpaceDirichletDifference HalfSpaceDirichletOddExtension
open HalfSpaceTangentialTranslation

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

/-- The tangential reflected child satisfies a uniform localized difference
quotient estimate for its second derivatives.  All equation, load,
coefficient, endpoint, and compact-convex hypotheses are constructed from
`RootData`; no planar PDE premise remains. -/
theorem RootData.exists_reflectedTangentialUniformEnergy
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    let child := transportedState (RootData.reflectedChildState e c z data 1)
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
  let child := transportedState (RootData.reflectedChildState e c z data 1)
  obtain ⟨P⟩ := RootData.exists_boundarySourcePackage e c z data 1
  obtain ⟨r, η, _ψ, hr, hballCompact, hballConvex, hballU,
      hη, hηc, hηsupport, hηone, hηrange, _hψ, _hψc, _hψsupport,
      _hψone, _hψrange, hηthree, hshift⟩ :=
    NestedInteriorCutoffs.nested P.U_open P.center_mem
  obtain ⟨D, hD, hηderiv⟩ :=
    HalfSpaceEnergyCutoff.derivative_bound η (hη.of_le (by norm_num)) hηc
  obtain ⟨K₀, hK₀, hz₀⟩ :=
    RootData.exists_reflectedChildTangentialOddSupport e c z data 1
  let C : Set CoordinatePlane :=
    Metric.closedBall (T z) (4 * r) ∩ upperHalfPlane
  let K : Set E := q '' C
  have hupperClosed : IsClosed upperHalfPlane := by
    exact isClosed_le continuous_const (continuous_apply 0)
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
    have hxU : x ∈ P.U := hballU hxC.1
    have hxUpper : x ∈ upperHalfPlane := hxC.2
    have hqr := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z data.center_boundary hxUpper
    apply data.coefficientPlateau_chart (q x) hqr
    simpa only [Homeomorph.apply_symm_apply] using
      data.coreCarrier_coefficientPlateau (P.U_carrier hxU)
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    BoundaryEnergyLocalization.small_step (coordinateAxis (1 : Fin 2)) hr hr
  have hηU : tsupport η ∩ upperHalfPlane ⊆ P.U := by
    intro x hx
    apply hballU
    exact Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp (hηsupport hx.1)).le.trans (by linarith))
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
        (hyUpper : y ∈ upperHalfPlane) : y ∈ C := by
      exact ⟨Metric.mem_closedBall.mpr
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
        (data.coreCarrier_coefficientPlateau (P.U_carrier (hballU hy.1)))
    · rcases he.2 with ⟨y, hy, hxy⟩
      rw [← hxy]
      exact data.coefficientPlateau_one y
        (data.coreCarrier_coefficientPlateau (P.U_carrier (hballU hy.1)))
  obtain ⟨δ, N, hδ, hN, _hδle, henergy⟩ :=
    RiemannianHalfSpaceGeometricBoundaryEnergy.uniform_of_localized_metric
      e c z (RootData.reflectedChildInteriorApprox e c z data 1)
      (RootData.reflectedTangentialChild_valueTrace_zero e c z data)
      hK₀ hz₀ η hη hηc P.U P.U_open hηU D hD.le
      (fun x ↦ by
        have hx := hηrange x
        nlinarith [hx.1, hx.2])
      hηderiv data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      (fun x ↦ P.η x *
        RootData.reflectedChildSource e c z data 1 (pairToArrow.symm x))
      (fun direction x ↦ P.η x *
          RootData.reflectedChildSourceDerivative e c z data 1 direction x +
        RootData.reflectedChildSource e c z data 1 (pairToArrow.symm x) *
          fderiv ℝ P.η x (coordinateAxis direction))
      P.sourceApprox
      (by
        intro φ hφ hφc hφzero hφU
        simpa only [VariableEllipticWeakDivergence.flux, Finset.sum_mul] using
          P.equation φ hφ hφc hφzero hφU)
      hK hconv hKT δ₀ hδ₀ hend hplateau data.center_boundary
  exact ⟨η, δ, N, hη, hηc, hηone (T z)
    (Metric.mem_closedBall.mpr (by simp [hr.le])), hδ, hN, henergy⟩

/-- The energy cycle has an actual analytic output: both Hessian components
of the reflected tangential child acquire local `L²` weak tangential
derivatives.  This is the compactness step needed before mixed-derivative
recovery and the next normal-flux inversion. -/
theorem RootData.exists_reflectedTangentialLocalThirdDerivatives
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    let child := transportedState (RootData.reflectedChildState e c z data 1)
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ, ∀ i : Fin 2,
        MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
          (Metric.closedBall (T z) r)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 i) (H i) (coordinateAxis 1)
          (Metric.closedBall (T z) r ∩ openUpperHalfPlane) := by
  dsimp only
  let child := transportedState (RootData.reflectedChildState e c z data 1)
  obtain ⟨η, δ, N, hη, hηc, hηone, hδ, hN, henergy⟩ :=
    RootData.exists_reflectedTangentialUniformEnergy e c z data
  have hJ (i : Fin 2) : MemLp (child.hessian 1 i) 2
      (volume.restrict upperHalfPlane) :=
    (RootData.reflectedChildInteriorApprox e c z data 1).second_memLp 1 i
  have hJ1 (i : Fin 2) : Integrable (child.hessian 1 i)
      (volume.restrict upperHalfPlane) :=
    HalfSpaceCompactReadingL1.integrable
      (RootData.reflectedChildArrow_hessian_hasCompactSupport e c z data 1 1 i)
      (hJ i)
  obtain ⟨r, hr, _hplateau, H, hH⟩ :=
    HalfSpaceUniformEnergyTangentialDerivative.exists_local_weak_derivatives_finite
      η (hη.of_le (by norm_num)) hηc (T z) hηone
      (fun i ↦ child.hessian 1 i) hJ hJ1 δ N hδ hN.le
      (fun s hs ↦ (henergy s hs).2)
  exact ⟨r, hr, H, hH⟩

/-- Symmetry of weak mixed derivatives supplies the missing normal derivative
of the tangential-tangential Hessian component.  Thus the energy output is
already the full pair of third-order slots with at least two tangential
indices. -/
theorem RootData.exists_reflectedTangentialLocalThirdDerivativesWithMixed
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
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (Metric.closedBall (T z) r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (Metric.closedBall (T z) r ∩ openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (Metric.closedBall (T z) r ∩ openUpperHalfPlane) := by
  dsimp only
  let child := transportedState (RootData.reflectedChildState e c z data 1)
  obtain ⟨r, hr, H, hH⟩ :=
    RootData.exists_reflectedTangentialLocalThirdDerivatives e c z data
  let U := Metric.closedBall (T z) r ∩ openUpperHalfPlane
  have hrow (i : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (child.gradient 1) (child.hessian 1 i) (coordinateAxis i) U :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox
        (RootData.reflectedChildInteriorApprox e c z data 1) 1) i).restrict
          inter_subset_right
  have hmixed : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0) U :=
    WeakMixedDerivativeRecovery.recover volume (hrow 0) (hrow 1) (hH 0).2
  exact ⟨r, hr, H, hH, hmixed⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedTangentialUniformEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedTangentialUniformEnergy

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedTangentialLocalThirdDerivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedTangentialLocalThirdDerivatives

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedTangentialLocalThirdDerivativesWithMixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedTangentialLocalThirdDerivativesWithMixed

end AxiomCheck
