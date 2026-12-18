module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetEnergy
public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetH3Successor

@[expose] public section

/-!
# Level-polymorphic tangential boundary energy

This module connects the arbitrary-level source/equation invariant to the
geometric boundary difference-quotient estimate.  The only inductive trace
input is the zero value trace of the all-tangential parent.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpacePairNormalGainTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceDirichletDifference HalfSpaceDirichletOddExtension
open HalfSpaceTangentialTranslation
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceSymmetricWeakFiniteJet
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly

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

namespace BoundaryExpressionLevelInvariant

/-- At every finite level, the all-tangential successor satisfies the same
localized uniform difference-quotient estimate as the former depth-five
special case.  The parent zero trace is explicit, so this theorem can be
iterated without hiding a boundary hypothesis. -/
theorem succTangentialUniformEnergy
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    {n : ℕ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff)
      baseState U root level)
    (package : BoundaryReflectionPackage n level (T z))
    (hcore : package.core ⊆ U)
    (hparentCompact : HasCompactSupport
      (level.state (BoundaryFiniteJetFamily.tangentialWord n)).value)
    (hparentTrace : valueTrace
      (HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
        (level.state (BoundaryFiniteJetFamily.tangentialWord n))
        hparentCompact) =ᵐ[volume] (0 : ℝ → ℝ))
    (S :
      let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff
      let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
        fun i j ↦
          (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
            e c z data.center_boundary data.coefficientCutoff_smooth
              data.coefficientSupport_chart i j).mono fun _x hx ↦
            HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
      let nextInvariant := invariant.succ package hcore hasCore
      BoundaryEnergySourcePackage (DirectionWord (n + 1)) (T z)
        package.carrier package.core
        (fun word ↦ (nextInvariant.equationData word).source)
        (fun word ↦ (nextInvariant.equationData word).sourceDerivative)) :
    let parentWord := BoundaryFiniteJetFamily.tangentialWord n
    let child := package.state parentWord 1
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
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let hac : ∀ i j, HasCompactSupport (a i j) := fun i j ↦
    RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact i j
  let has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane := fun i j ↦
    RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j
  let parentWord := BoundaryFiniteJetFamily.tangentialWord n
  let childWord := BoundaryFiniteJetFamily.tangentialWord (n + 1)
  obtain ⟨K₀, hK₀, hz₀⟩ :=
    package.exists_tangentialOddSupport parentWord 1
  have htrace : valueTrace (package.interiorApprox parentWord 1) =ᵐ[volume]
      (0 : ℝ → ℝ) :=
    package.tangential_valueTrace_zero parentWord hparentCompact hparentTrace
  apply data.exists_boundaryUniformEnergy e c z
    (package.interiorApprox parentWord 1) htrace hK₀ hz₀ S childWord
  intro φ hφ hφc hφzero hφU
  have H := invariant.succZeroBoundaryEquation package hcore hac has S
    childWord φ hφ hφc hφzero hφU
  dsimp [a, parentWord, childWord,
    BoundaryFiniteJetFamily.tangentialWord,
    BoundaryReflectionPackage.level] at H ⊢
  convert H using 1 <;> rfl

end BoundaryExpressionLevelInvariant

/-- A uniform tangential difference-quotient estimate yields local weak
tangential derivatives of both Hessian components.  This analytic step is
independent of the word length and of the geometric origin of the estimate. -/
theorem BoundaryReflectionPackage.tangentialLocalThirdDerivatives_of_uniformEnergy
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n)
    (henergy :
      let child := package.state word 1
      ∃ (η : CoordinatePlane → ℝ) (δ N : ℝ),
        ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        (η =ᶠ[nhds center] fun _ ↦ (1 : ℝ)) ∧ 0 < δ ∧ 0 < N ∧
        ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
          Integrable (fun x ↦ η x ^ 2 *
            ∑ i : Fin 2, (difference (child.hessian 1 i) s x) ^ 2)
            (volume.restrict upperHalfPlane) ∧
          (∫ x, η x ^ 2 * ∑ i : Fin 2,
            (difference (child.hessian 1 i) s x) ^ 2
            ∂(volume.restrict upperHalfPlane)) ≤ N) :
    let child := package.state word 1
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ, ∀ i : Fin 2,
        MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
          (Metric.closedBall center r)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 i) (H i) (coordinateAxis 1)
          (Metric.closedBall center r ∩ openUpperHalfPlane) := by
  dsimp only at henergy ⊢
  let child := package.state word 1
  obtain ⟨η, δ, N, hη, hηc, hηone, hδ, hN, henergy⟩ := henergy
  have hJ (i : Fin 2) : MemLp (child.hessian 1 i) 2
      (volume.restrict upperHalfPlane) :=
    (package.interiorApprox word 1).second_memLp 1 i
  have hJ1 (i : Fin 2) : Integrable (child.hessian 1 i)
      (volume.restrict upperHalfPlane) :=
    HalfSpaceCompactReadingL1.integrable
      (package.state_hessian_hasCompactSupport word 1 1 i) (hJ i)
  obtain ⟨r, hr, _hplateau, H, hH⟩ :=
    HalfSpaceUniformEnergyTangentialDerivative.exists_local_weak_derivatives_finite
      η (hη.of_le (by norm_num)) hηc center hηone
      (fun i ↦ child.hessian 1 i) hJ hJ1 δ N hδ hN.le
      (fun s hs ↦ (henergy s hs).2)
  exact ⟨r, hr, H, hH⟩

/-- Mixed-derivative uniqueness supplies the normal derivative of the pure
tangential Hessian component at every successor depth. -/
theorem BoundaryReflectionPackage.tangentialLocalThirdDerivativesWithMixed_of_uniformEnergy
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n)
    (henergy :
      let child := package.state word 1
      ∃ (η : CoordinatePlane → ℝ) (δ N : ℝ),
        ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        (η =ᶠ[nhds center] fun _ ↦ (1 : ℝ)) ∧ 0 < δ ∧ 0 < N ∧
        ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
          Integrable (fun x ↦ η x ^ 2 *
            ∑ i : Fin 2, (difference (child.hessian 1 i) s x) ^ 2)
            (volume.restrict upperHalfPlane) ∧
          (∫ x, η x ^ 2 * ∑ i : Fin 2,
            (difference (child.hessian 1 i) s x) ^ 2
            ∂(volume.restrict upperHalfPlane)) ≤ N) :
    let child := package.state word 1
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
        (∀ i : Fin 2,
          MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
            (Metric.closedBall center r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 i) (H i) (coordinateAxis 1)
            (Metric.closedBall center r ∩ openUpperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 1) (H 0) (coordinateAxis 0)
          (Metric.closedBall center r ∩ openUpperHalfPlane) := by
  dsimp only at henergy ⊢
  let child := package.state word 1
  obtain ⟨r, hr, H, hH⟩ :=
    package.tangentialLocalThirdDerivatives_of_uniformEnergy word henergy
  let V := Metric.closedBall center r ∩ openUpperHalfPlane
  have hrow (i : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (child.gradient 1) (child.hessian 1 i) (coordinateAxis i) V :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox
        (package.interiorApprox word 1) 1) i).restrict inter_subset_right
  have hmixed : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0) V :=
    WeakMixedDerivativeRecovery.recover volume (hrow 0) (hrow 1) (hH 0).2
  exact ⟨r, hr, H, hH, hmixed⟩

namespace BoundaryExpressionLevelInvariant

/-- The retained successor equation closes the two missing normal third
derivatives.  Thus the all-tangential child has a complete local third-order
weak jet at an arbitrary finite depth. -/
theorem succTangentialLocalH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    {n : ℕ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff)
      baseState U root level)
    (package : BoundaryReflectionPackage n level (T z))
    (hcore : package.core ⊆ U)
    (hparentCompact : HasCompactSupport
      (level.state (BoundaryFiniteJetFamily.tangentialWord n)).value)
    (hparentTrace : valueTrace
      (HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
        (level.state (BoundaryFiniteJetFamily.tangentialWord n))
        hparentCompact) =ᵐ[volume] (0 : ℝ → ℝ))
    (S :
      let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff
      let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
        fun i j ↦
          (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
            e c z data.center_boundary data.coefficientCutoff_smooth
              data.coefficientSupport_chart i j).mono fun _x hx ↦
            HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
      let nextInvariant := invariant.succ package hcore hasCore
      BoundaryEnergySourcePackage (DirectionWord (n + 1)) (T z)
        package.carrier package.core
        (fun word ↦ (nextInvariant.equationData word).source)
        (fun word ↦ (nextInvariant.equationData word).sourceDerivative)) :
    let parentWord := BoundaryFiniteJetFamily.tangentialWord n
    let child := package.state parentWord 1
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
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let hac : ∀ i j, HasCompactSupport (a i j) := fun i j ↦
    RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact i j
  let has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane := fun i j ↦
    RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j
  let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
    fun i j ↦ (has i j).mono fun _x hx ↦
      HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
  let nextInvariant := invariant.succ package hcore hasCore
  let parentWord := BoundaryFiniteJetFamily.tangentialWord n
  let childWord := BoundaryFiniteJetFamily.tangentialWord (n + 1)
  let child := package.state parentWord 1
  let base := package.interiorApprox parentWord 1
  have henergy := invariant.succTangentialUniformEnergy e c z data package
    hcore hparentCompact hparentTrace S
  obtain ⟨r₀, hr₀, H, hH, hmixed⟩ :=
    package.tangentialLocalThirdDerivativesWithMixed_of_uniformEnergy
      parentWord henergy
  let W := S.U ∩ data.coreCarrier
  have hW : IsOpen W := S.U_open.inter data.coreCarrier_open
  have hcenterW : T z ∈ W := ⟨S.center_mem, data.center_mem_coreCarrier⟩
  obtain ⟨ε, hε, hεball⟩ :=
    Metric.mem_nhds_iff.mp (hW.mem_nhds hcenterW)
  let r := min (r₀ / 2) (ε / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hrr₀ : r ≤ r₀ :=
    (min_le_left _ _).trans (by linarith)
  have hrε : r < ε :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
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
      data.coefficientCutoff ((T).symm x) = 1 := by
    intro x hx
    exact data.coefficientPlateau_one x
      (data.coreCarrier_coefficientPlateau (hhalfW hx).2)
  have htarget : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r,
      (T).symm x ∈ (extChartAt I c).target := by
    intro x hx
    have hqr := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z data.center_boundary hx.1
    apply data.coefficientPlateau_chart ((T).symm x) hqr
    simpa only [Homeomorph.apply_symm_apply] using
      data.coreCarrier_coefficientPlateau (hhalfW hx).2
  let ρ : CoordinatePlane → ℝ := fun x ↦
    S.η x * (nextInvariant.equationData childWord).source x
  have horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, VariableEllipticWeakDivergence.flux
            a child.gradient i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * φ x := by
    intro φ hφ hφc hφzero hφhalf
    have hφU : tsupport φ ∩ upperHalfPlane ⊆ S.U :=
      fun x hx ↦ (hhalfW (hφhalf hx)).1
    have HE := invariant.succZeroBoundaryEquation package hcore hac has S
      childWord φ hφ hφc hφzero hφU
    dsimp [a, hasCore, nextInvariant, parentWord, childWord, child, ρ,
      BoundaryFiniteJetFamily.tangentialWord,
      BoundaryReflectionPackage.level] at HE ⊢
    convert HE using 1 <;> rfl
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary base (S.sourceApprox childWord)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed' horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary base (S.sourceApprox childWord)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, H, ?_, hmixed', N, hNL, hnormal, Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩

end BoundaryExpressionLevelInvariant

/-- Complete third-derivative data on a centered half-ball restricts to the
common reflection core and hence gives the reusable local `H³` predicate. -/
theorem BoundaryReflectionPackage.tangential_localH3_of_complete
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n)
    (hcomplete :
      let child := package.state word 1
      ∃ r : ℝ, 0 < r ∧
        ∃ H : Fin 2 → CoordinatePlane → ℝ,
          (∀ i : Fin 2,
            MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
              (Metric.closedBall center r)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 1 i) (H i) (coordinateAxis 1)
              (Metric.closedBall center r ∩ openUpperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 1 1) (H 0) (coordinateAxis 0)
            (Metric.closedBall center r ∩ openUpperHalfPlane) ∧
          ∃ N : CoordinatePlane → ℝ,
            MemLp N 2 (volume.restrict
              (Metric.closedBall center (r / 2) ∩ upperHalfPlane)) ∧
            WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
              (child.hessian 1 0) N (coordinateAxis 0)
              (Metric.ball center (r / 2) ∩ openUpperHalfPlane) ∧
            ∃ Q : CoordinatePlane → ℝ,
              MemLp Q 2 (volume.restrict
                (Metric.closedBall center (r / 4) ∩ upperHalfPlane)) ∧
              WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
                (child.hessian 0 0) Q (coordinateAxis 0)
                (Metric.ball center (r / 4) ∩ openUpperHalfPlane)) :
    RootData.DepthFourLocalH3 package.core (package.state word 1) center := by
  dsimp only at hcomplete
  let child := package.state word 1
  obtain ⟨r₀, hr₀, H, hH, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩ := hcomplete
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp package.carrier_open
    center package.center_mem_carrier
  let r := min r₀ (ε / 2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrε : r < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcore' : closedBall center r ∩ openUpperHalfPlane ⊆ package.core := by
    intro x hx
    apply package.carrier_upper
    exact ⟨hball (mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt hrε)), hx.2⟩
  have hHL (i : Fin 2) : MemLp (H i) 2
      ((volume.restrict upperHalfPlane).restrict (closedBall center r)) :=
    (hH i).1.mono_measure
      (Measure.restrict_mono (closedBall_subset_closedBall hrr₀) le_rfl)
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) :=
    (hH i).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall hrr₀ hx.1, hx.2⟩)
  have hmixed' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall center r ∩ openUpperHalfPlane) :=
    hmixed.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall hrr₀ hx.1, hx.2⟩)
  have hhalf : closedBall center (r / 2) ∩ upperHalfPlane ⊆
      closedBall center (r₀ / 2) ∩ upperHalfPlane := by
    intro x hx
    exact ⟨closedBall_subset_closedBall (by gcongr) hx.1, hx.2⟩
  have hNL' : MemLp N 2 (volume.restrict
      (closedBall center (r / 2) ∩ upperHalfPlane)) :=
    hNL.mono_measure (Measure.restrict_mono hhalf le_rfl)
  have hnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) N (coordinateAxis 0)
      (ball center (r / 2) ∩ openUpperHalfPlane) :=
    hnormal.restrict (fun _ hx ↦
      ⟨ball_subset_ball (by gcongr) hx.1, hx.2⟩)
  have hquarter : closedBall center (r / 4) ∩ upperHalfPlane ⊆
      closedBall center (r₀ / 4) ∩ upperHalfPlane := by
    intro x hx
    exact ⟨closedBall_subset_closedBall (by gcongr) hx.1, hx.2⟩
  have hQL' : MemLp Q 2 (volume.restrict
      (closedBall center (r / 4) ∩ upperHalfPlane)) :=
    hQL.mono_measure (Measure.restrict_mono hquarter le_rfl)
  have hQnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 0 0) Q (coordinateAxis 0)
      (ball center (r / 4) ∩ openUpperHalfPlane) :=
    hQnormal.restrict (fun _ hx ↦
      ⟨ball_subset_ball (by gcongr) hx.1, hx.2⟩)
  exact ⟨r, hr, hcore', H, fun i ↦ ⟨hHL i, htan i⟩,
    hmixed', N, hNL', hnormal', Q, hQL', hQnormal'⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succTangentialUniformEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succTangentialUniformEnergy

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.tangentialLocalThirdDerivativesWithMixed_of_uniformEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.tangentialLocalThirdDerivativesWithMixed_of_uniformEnergy

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succTangentialLocalH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succTangentialLocalH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.tangential_localH3_of_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.tangential_localH3_of_complete

end AxiomCheck
