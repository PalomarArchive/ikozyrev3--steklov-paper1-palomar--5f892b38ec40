module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJet
public import SteklovLean.RiemannianBoundaryJetRetainedEquation
public import SteklovLean.BoundaryEnergyLocalization
public import SteklovLean.HalfSpaceWithinDirectionalSource
public import SteklovLean.HalfSpaceGreenCompactCutoff
public import SteklovLean.NestedInteriorCutoffs
public import SteklovLean.LinearWeakPoissonTransport
public import SteklovLean.HalfSpaceLocalFluxDivergence

@[expose] public section

/-!
# A geometric retained root for the boundary bootstrap

This file jointly chooses the physical coefficient plateau, the genuine
one-sided depth-three jet, and a seam-crossing reflection cutoff.  The result
is a single package whose reflected whole-plane state carries both the exact
Riemannian zero-source equation and its PDE-selected normal inversion.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter
open scoped ContDiff Manifold ENNReal

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceDirichletOddExtension
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceUpperGreenGlobalWeakState
open HalfSpacePairNormalGainTransport
open HalfSpaceUpperGreenRetainedEquation
open HalfSpaceLocalEquationNormalInversion
open HalfSpaceSymmetricWeakFiniteJet
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation
open RiemannianBoundaryJetRetainedEquation
open VariableEllipticSourceExpression WeakSmoothLinearExpression WeakDeriv

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 10000000

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "q" => Homeomorph.symm T

/-- All witnesses needed at the first boundary recursion cell.  In
particular, `normalInverted.retained` is the exact geometric root equation,
while `normalInverted.normal_weak` is the PDE-selected pure normal link. -/
structure RootData
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ} where
  radius : ℝ
  radius_pos : 0 < radius
  center_boundary : z ∈ frontier (range I)
  interiorApprox : InteriorApprox f g h
  valueTrace_zero : valueTrace interiorApprox =ᵐ[volume] (0 : ℝ → ℝ)
  thirdTangential : Fin 2 → CoordinatePlane → ℝ
  thirdMixed : CoordinatePlane → ℝ
  thirdNormal : CoordinatePlane → ℝ
  jetData : LocalUpperWeakFiniteJet 3
    (Metric.ball (T z) (radius / 4) ∩ openUpperHalfPlane)
    (boundaryJet f g h thirdTangential thirdMixed thirdNormal)
  symmetricJet : SymmetricUpperWeakFiniteJet 3
    (Metric.ball (T z) (radius / 4) ∩ openUpperHalfPlane)
  symmetric_slot : ∀ m, m ≤ 3 → ∀ k,
    symmetricJet.slot m k = symmetricH3Slot f g h
      thirdTangential thirdMixed thirdNormal m k
  coefficientCutoff : E → ℝ
  coefficientCutoff_smooth : ContDiff ℝ ∞ coefficientCutoff
  coefficientCutoff_compact : HasCompactSupport coefficientCutoff
  coefficientSupport_chart :
    tsupport coefficientCutoff ∩ range I ⊆ (extChartAt I c).target
  coefficientPlateau : Set CoordinatePlane
  coefficientPlateau_open : IsOpen coefficientPlateau
  coefficientPlateau_chart : ∀ y ∈ range I, T y ∈ coefficientPlateau →
    y ∈ (extChartAt I c).target
  coefficientPlateau_one : ∀ x ∈ coefficientPlateau,
    coefficientCutoff (q x) = 1
  reflectionCutoff : CoordinatePlane → ℝ
  reflectionCutoff_smooth : ContDiff ℝ ∞ reflectionCutoff
  reflectionCutoff_compact : HasCompactSupport reflectionCutoff
  core : Set CoordinatePlane
  core_open : IsOpen core
  core_upper : core ⊆ openUpperHalfPlane
  core_coefficientPlateau : core ⊆ coefficientPlateau
  coreCarrier : Set CoordinatePlane
  coreCarrier_open : IsOpen coreCarrier
  center_mem_coreCarrier : T z ∈ coreCarrier
  coreCarrier_coefficientPlateau : coreCarrier ⊆ coefficientPlateau
  coreCarrier_upper : coreCarrier ∩ openUpperHalfPlane ⊆ core
  reflectionSupport_jet : tsupport reflectionCutoff ∩ openUpperHalfPlane ⊆
    Metric.ball (T z) (radius / 4) ∩ openUpperHalfPlane
  reflectionCutoff_one : ∀ x ∈ core,
    reflectionCutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)
  state : GlobalWeakH2State volume (Basis.finTwoProd ℝ)
  state_value : ∀ x ∈ core,
    state.value (pairToArrow.symm x) = f x
  state_gradient : ∀ x ∈ core, ∀ j,
    state.gradient j (pairToArrow.symm x) = g j x
  state_hessian : ∀ x ∈ core, ∀ j i,
    state.hessian j i (pairToArrow.symm x) = h j i x
  normalInverted : NormalInvertedEquation (Basis.finTwoProd ℝ)
    (pairCoefficient
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z coefficientCutoff))
    state
    (pairToArrow.symm '' core)
  sourceDerivative_memLp : ∀ k,
    MemLp (normalInverted.retained.sourceDerivative k) 2 volume
  sourceDerivative_zero : ∀ k,
    normalInverted.retained.sourceDerivative k = 0

/-- Global pair-coordinate `L²` representative of the physical one-sided
source in the equation for the `k`-th reflected derivative child. -/
def RootData.reflectedChildSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) : PairPlane → ℝ :=
  HalfSpaceWithinDirectionalSource.globalSource
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff) g h k ∘ pairToArrow

theorem RootData.reflectedChildSource_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) : MemLp (RootData.reflectedChildSource e c z data k) 2 volume := by
  apply (HalfSpaceWithinDirectionalSource.globalSource_memLp
    data.interiorApprox
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
    (RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact)
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart) k).comp_measurePreserving
  exact measurePreserving_pairToArrow

theorem RootData.reflectedChildSource_eq_on_core
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) {x : PairPlane}
    (hx : x ∈ pairToArrow.symm '' data.core) :
    RootData.reflectedChildSource e c z data k x =
      HalfSpaceWithinDirectionalSource.source
        (RiemannianCenteredSmoothFluxCoefficients.coefficient
          e c z data.coefficientCutoff) g h k (pairToArrow x) := by
  rcases hx with ⟨y, hy, rfl⟩
  apply HalfSpaceWithinDirectionalSource.globalSource_eq
  apply HalfSpaceWithinApprox.open_upper_subset
  apply data.core_upper
  simpa using hy

/-- On the physical core, the global `L²` representative chosen for the
child source is exactly the differentiated source of the reflected parent
equation.  This closes the coordinate and one-sided-derivative seam without
extending the physical coefficients across the boundary. -/
theorem RootData.reflectedChildSource_eq_differentiatedSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) {x : PairPlane}
    (hx : x ∈ pairToArrow.symm '' data.core) :
    RootData.reflectedChildSource e c z data k x =
      differentiatedSource (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ k)
        (pairCoefficient
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff))
        data.state.gradient data.state.hessian
        (data.normalInverted.retained.sourceDerivative k) x := by
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  obtain ⟨y, hy, rfl⟩ := hx
  rw [RootData.reflectedChildSource_eq_on_core e c z data k
    (show pairToArrow.symm y ∈ pairToArrow.symm '' data.core from
      ⟨y, hy, rfl⟩)]
  rw [pairToArrow.apply_symm_apply]
  rw [HalfSpaceWithinDirectionalSource.eq_local_source a g h k
    (data.core_upper hy)]
  have ha : ∀ i j, ContDiffOn ℝ 2 (a i j) data.core := fun i j ↦
    ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by
          change ((2 : ℕ∞) : WithTop ℕ∞) ≤
            ((⊤ : ℕ∞) : WithTop ℕ∞)
          exact WithTop.coe_le_coe.mpr le_top)).mono
      (fun y hy ↦ HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper hy))
  have htransport := differentiatedSource_pairCoefficient_zero
    data.core_open a ha g h k (pairToArrow.symm y) (by simpa using hy)
  have htransport' :
      differentiatedSource (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ k)
        (pairCoefficient a) (fun j x ↦ g j (pairToArrow x))
        (fun j i x ↦ h j i (pairToArrow x)) 0 (pairToArrow.symm y) =
      LocalVariableEllipticDifferentiatedEquation.source k a g h y := by
    simpa using htransport
  rw [← htransport']
  rw [data.sourceDerivative_zero k]
  simp only [differentiatedSource, VariableEllipticWeakDivergence.source,
    Pi.zero_apply, zero_sub, neg_neg, pairToArrow.apply_symm_apply,
    data.state_gradient y hy, data.state_hessian y hy]
  rfl

/-- The normal representative selected by the retained physical equation is
the pure-normal order-two component of the simultaneously constructed
symmetric boundary jet.  This is the first semantic alignment needed by the
subsequent symmetric promotion, stated on the actual pair-coordinate core. -/
theorem RootData.normalFormula_ae_eq_symmetric_pureNormal
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' data.core →
      normalHessianFormula (Basis.finTwoProd ℝ)
          (pairCoefficient
            (RiemannianCenteredSmoothFluxCoefficients.coefficient
              e c z data.coefficientCutoff))
          data.state data.normalInverted.retained.source y =
        data.symmetricJet.slot 2 (Fin.last 2) (pairToArrow y) := by
  filter_upwards [data.normalInverted.normal_ae_eq] with y hy
  intro hycore
  obtain ⟨x, hx, rfl⟩ := hycore
  have hformula := hy ⟨x, hx, rfl⟩
  rw [hformula]
  rw [data.state_hessian x hx 0 0]
  rw [data.symmetric_slot 2 (by norm_num) (Fin.last 2)]
  rw [pairToArrow.apply_symm_apply]
  rfl

/-- Reflect the first derivative in direction `k` from the same localized
one-sided depth-three jet.  It has two derivative levels remaining, hence is
a genuine global weak `H²` state without an interior cutoff. -/
def RootData.reflectedChildState
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) (k : Fin 2) :
    GlobalWeakH2State volume (Basis.finTwoProd ℝ) :=
  pairState (ofLocalUpperWeakFiniteJet data.jetData data.reflectionCutoff
    data.reflectionCutoff_smooth data.reflectionCutoff_compact
    data.reflectionSupport_jet [k] (by norm_num))

/-- The reflected child is globally compactly supported in pair
coordinates.  This discharges the support premise of the canonical
whole-plane-to-half-plane approximation bridge. -/
theorem RootData.reflectedChildState_value_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) (k : Fin 2) :
    HasCompactSupport (RootData.reflectedChildState e c z data k).value := by
  have hcompact := ofLocalUpperWeakFiniteJet_value_hasCompactSupport
    data.jetData data.reflectionCutoff data.reflectionCutoff_smooth
      data.reflectionCutoff_compact data.reflectionSupport_jet [k]
        (by norm_num)
  exact hcompact.comp_homeomorph pairToArrow.toHomeomorph

theorem RootData.reflectedChildState_gradient_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k j : Fin 2) :
    HasCompactSupport
      ((RootData.reflectedChildState e c z data k).gradient j) := by
  have hcompact := ofLocalUpperWeakFiniteJet_gradient_hasCompactSupport
    data.jetData data.reflectionCutoff data.reflectionCutoff_smooth
      data.reflectionCutoff_compact data.reflectionSupport_jet [k]
        (by norm_num) j
  exact hcompact.comp_homeomorph pairToArrow.toHomeomorph

theorem RootData.reflectedChildState_hessian_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k j i : Fin 2) :
    HasCompactSupport
      ((RootData.reflectedChildState e c z data k).hessian j i) := by
  have hcompact := ofLocalUpperWeakFiniteJet_hessian_hasCompactSupport
    data.jetData data.reflectionCutoff data.reflectionCutoff_smooth
      data.reflectionCutoff_compact data.reflectionSupport_jet [k]
        (by norm_num) j i
  exact hcompact.comp_homeomorph pairToArrow.toHomeomorph

theorem RootData.reflectedChildArrow_gradient_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k j : Fin 2) :
    HasCompactSupport
      ((transportedState
        (RootData.reflectedChildState e c z data k)).gradient j) := by
  apply transportedState_gradient_hasCompactSupport
  exact RootData.reflectedChildState_gradient_hasCompactSupport e c z data k

theorem RootData.reflectedChildArrow_hessian_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k j i : Fin 2) :
    HasCompactSupport
      ((transportedState
        (RootData.reflectedChildState e c z data k)).hessian j i) := by
  apply transportedState_hessian_hasCompactSupport
  exact RootData.reflectedChildState_hessian_hasCompactSupport e c z data k

/-- One compact set contains the odd tangential first jet of every reflected
child.  This is the support datum required by the zero-trace boundary energy
approximation. -/
theorem RootData.exists_reflectedChildTangentialOddSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) :
    let child := transportedState (RootData.reflectedChildState e c z data k)
    ∃ K : Set CoordinatePlane, IsCompact K ∧
      ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
        HalfSpaceDirichletOddExtension.oddExtendValue
            (child.gradient 1) x = 0 ∧
          ∀ j, HalfSpaceDirichletOddExtension.oddExtendFirst
            (fun i ↦ child.hessian 1 i) j x = 0 := by
  dsimp only
  let child := transportedState (RootData.reflectedChildState e c z data k)
  let V := HalfSpaceDirichletOddExtension.oddExtendValue (child.gradient 1)
  let D := HalfSpaceDirichletOddExtension.oddExtendFirst
    (fun i ↦ child.hessian 1 i)
  have hV : HasCompactSupport V :=
    HalfSpaceDirichletOddExtension.oddExtendValue_hasCompactSupport
      (RootData.reflectedChildArrow_gradient_hasCompactSupport e c z data k 1)
  have hD (j : Fin 2) : HasCompactSupport (D j) :=
    HalfSpaceDirichletOddExtension.oddExtendFirst_hasCompactSupport
      (fun i ↦ RootData.reflectedChildArrow_hessian_hasCompactSupport
        e c z data k 1 i) j
  let K := tsupport V ∪ tsupport (D 0) ∪ tsupport (D 1)
  have hK : IsCompact K := (hV.union (hD 0)).union (hD 1)
  refine ⟨K, hK, .of_forall fun x hx ↦ ?_⟩
  have hxV : x ∉ tsupport V := fun h ↦ hx (Or.inl (Or.inl h))
  have hxD0 : x ∉ tsupport (D 0) := fun h ↦ hx (Or.inl (Or.inr h))
  have hxD1 : x ∉ tsupport (D 1) := fun h ↦ hx (Or.inr h)
  refine ⟨image_eq_zero_of_notMem_tsupport hxV, ?_⟩
  intro j
  fin_cases j
  · exact image_eq_zero_of_notMem_tsupport hxD0
  · exact image_eq_zero_of_notMem_tsupport hxD1

/-- Canonical one-sided `H²` approximation of a reflected child, in the
arrow coordinates used by the boundary energy theorem. -/
def RootData.reflectedChildInteriorApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) (k : Fin 2) :=
  HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
    (transportedState (RootData.reflectedChildState e c z data k))
    (transportedState_value_hasCompactSupport
      (RootData.reflectedChildState e c z data k)
      (RootData.reflectedChildState_value_hasCompactSupport e c z data k))

/-- The tangential reflected child retains homogeneous Dirichlet data.
The proof compares its normal Green identity with the tangential row of the
exact cutoff product; the latter trace is the product-rule combination of
the original zero value trace and its zero tangential derivative trace. -/
theorem RootData.reflectedTangentialChild_valueTrace_zero
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    valueTrace (RootData.reflectedChildInteriorApprox e c z data 1) =ᵐ[volume]
      (0 : ℝ → ℝ) := by
  let Q := toUpperGreenW22Data data.interiorApprox
  let Qchi := HalfSpaceGreenCompactCutoff.of_compact Q data.reflectionCutoff
    data.reflectionCutoff_smooth data.reflectionCutoff_compact
  have htrace :
      valueTrace (RootData.reflectedChildInteriorApprox e c z data 1) =ᵐ[volume]
        Qchi.firstTrace 1 := by
    have H := HalfSpaceTraceLocality.trace_ae_eq_on_of_green
      ((toUpperGreenW22Data
        (RootData.reflectedChildInteriorApprox e c z data 1)).valueTrace_memLp)
      (Qchi.firstTrace_memLp 1)
      (fun φ hφ hφc ↦ by
        have hgreen := (toUpperGreenW22Data
          (RootData.reflectedChildInteriorApprox e c z data 1)).firstGreen
            0 φ hφ hφc
        simpa only [ite_true] using hgreen)
      (fun φ hφ hφc ↦ by
        have hgreen := Qchi.secondGreen 1 0 φ hφ hφc
        simpa only [ite_true] using hgreen)
      isOpen_univ
      (by
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro _hxuniv
        have H := ofLocalUpperWeakFiniteJet_eq_on_upper data.jetData
          data.reflectionCutoff data.reflectionCutoff_smooth
          data.reflectionCutoff_compact data.reflectionSupport_jet [1]
            (by norm_num) hx
        change (ofLocalUpperWeakFiniteJet data.jetData data.reflectionCutoff
          data.reflectionCutoff_smooth data.reflectionCutoff_compact
          data.reflectionSupport_jet [1] (by norm_num)).value
            (pairToArrow (pairToArrow.symm x)) =
          HalfSpaceGreenMultiplier.mulFirst data.reflectionCutoff f g 1 x
        rw [pairToArrow.apply_symm_apply, H.1,
          localizedJet_boundaryJet_tangential])
      (by
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro _hxuniv
        have H := ofLocalUpperWeakFiniteJet_eq_on_upper data.jetData
          data.reflectionCutoff data.reflectionCutoff_smooth
          data.reflectionCutoff_compact data.reflectionSupport_jet [1]
            (by norm_num) hx
        change (ofLocalUpperWeakFiniteJet data.jetData data.reflectionCutoff
          data.reflectionCutoff_smooth data.reflectionCutoff_compact
          data.reflectionSupport_jet [1] (by norm_num)).gradient 0
            (pairToArrow (pairToArrow.symm x)) =
          HalfSpaceGreenMultiplier.mulSecond data.reflectionCutoff f g h 1 0 x
        rw [pairToArrow.apply_symm_apply, H.2.1 0,
          localizedJet_boundaryJet_normal_tangential])
    exact H.mono fun t ht ↦ ht (mem_univ _)
  have htangent : Q.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) :=
    HalfSpaceGreenTangentialTrace.firstTrace_one_eq_zero_of_valueTrace_eq_zero
      Q data.valueTrace_zero
  have hQchi : Qchi.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [data.valueTrace_zero, htangent] with t hv ht
    change data.reflectionCutoff (boundaryPoint t) * Q.firstTrace 1 t +
      fderiv ℝ data.reflectionCutoff (boundaryPoint t) (coordinateAxis 1) *
        valueTrace data.interiorApprox t = 0
    rw [ht, hv]
    simp
  exact htrace.trans hQchi

theorem RootData.reflectedChildState_value
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) {x : CoordinatePlane} (hx : x ∈ data.core) :
    (RootData.reflectedChildState e c z data k).value
      (pairToArrow.symm x) = g k x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau data.jetData
    data.reflectionCutoff data.reflectionCutoff_smooth
    data.reflectionCutoff_compact data.reflectionSupport_jet [k]
    (by norm_num) (HalfSpaceWithinApprox.open_upper_subset (data.core_upper hx))
      (data.reflectionCutoff_one x hx)
  simpa [RootData.reflectedChildState, pairState, boundaryJet] using H.1

theorem RootData.reflectedChildState_gradient
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k j : Fin 2) {x : CoordinatePlane} (hx : x ∈ data.core) :
    (RootData.reflectedChildState e c z data k).gradient j
      (pairToArrow.symm x) =
      h k j x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau data.jetData
    data.reflectionCutoff data.reflectionCutoff_smooth
    data.reflectionCutoff_compact data.reflectionSupport_jet [k]
    (by norm_num) (HalfSpaceWithinApprox.open_upper_subset (data.core_upper hx))
      (data.reflectionCutoff_one x hx)
  simpa [RootData.reflectedChildState, pairState, boundaryJet] using H.2.1 j

theorem RootData.reflectedChildState_hessian
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k j i : Fin 2) {x : CoordinatePlane} (hx : x ∈ data.core) :
    (RootData.reflectedChildState e c z data k).hessian j i
      (pairToArrow.symm x) =
      thirdComponent data.thirdTangential data.thirdMixed data.thirdNormal
        k j i x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau data.jetData
    data.reflectionCutoff data.reflectionCutoff_smooth
    data.reflectionCutoff_compact data.reflectionSupport_jet [k]
    (by norm_num) (HalfSpaceWithinApprox.open_upper_subset (data.core_upper hx))
      (data.reflectionCutoff_one x hx)
  simpa [RootData.reflectedChildState, pairState, boundaryJet] using H.2.2 j i

/-- The reflected child gradient agrees almost everywhere with the Hessian
column convention used by the absolute derivative tower.  The only change
of index order is justified by uniqueness of global weak mixed derivatives,
not by a pointwise symmetry assumption on Sobolev representatives. -/
theorem RootData.reflectedChildState_gradient_ae_eq_parent_hessian
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) (k j : Fin 2) :
    ∀ᵐ y ∂volume, y ∈ pairToArrow.symm '' data.core →
      (RootData.reflectedChildState e c z data k).gradient j y =
        data.state.hessian j k y := by
  have hmixed : data.state.hessian k j =ᵐ[volume] data.state.hessian j k :=
    (data.state.second k j).unique
      (VariableEllipticDifferentiatedWeakEquation.mixedDerivative
        (Basis.finTwoProd ℝ) data.state.gradient data.state.hessian
          data.state.first data.state.second k j)
      ((data.state.hessian_memLp k j).locallyIntegrable (by norm_num))
      ((data.state.hessian_memLp j k).locallyIntegrable (by norm_num))
  filter_upwards [hmixed] with y hy
  intro hycore
  obtain ⟨x, hx, rfl⟩ := hycore
  calc
    (RootData.reflectedChildState e c z data k).gradient j
        (pairToArrow.symm x) = h k j x :=
      RootData.reflectedChildState_gradient e c z data k j hx
    _ = data.state.hessian k j (pairToArrow.symm x) :=
      (data.state_hessian x hx k j).symm
    _ = data.state.hessian j k (pairToArrow.symm x) := hy

/-- Each seam-preserving reflected first derivative satisfies the genuinely
locally differentiated geometric equation on the whole physical core.  The
coefficient regularity used here is only its intrinsic `ContDiffOn` property
on the upper side; no arbitrary continuation across the seam is introduced. -/
theorem RootData.reflectedChildEquation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) (k : Fin 2) :
    ∀ φ : PairPlane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ pairToArrow.symm '' data.core →
      Integrable (fun x ↦ ∑ i,
        flux
          (pairCoefficient
            (RiemannianCenteredSmoothFluxCoefficients.coefficient
              e c z data.coefficientCutoff))
          (RootData.reflectedChildState e c z data k).gradient i x *
            fderiv ℝ φ x ((Basis.finTwoProd ℝ) i)) volume ∧
      Integrable (fun x ↦
        differentiatedSource (Basis.finTwoProd ℝ)
          ((Basis.finTwoProd ℝ) k)
          (pairCoefficient
            (RiemannianCenteredSmoothFluxCoefficients.coefficient
              e c z data.coefficientCutoff))
          data.state.gradient data.state.hessian
          (data.normalInverted.retained.sourceDerivative k) x * φ x) volume ∧
      (∫ x, ∑ i,
        flux
          (pairCoefficient
            (RiemannianCenteredSmoothFluxCoefficients.coefficient
              e c z data.coefficientCutoff))
          (RootData.reflectedChildState e c z data k).gradient i x *
            fderiv ℝ φ x ((Basis.finTwoProd ℝ) i)) =
        ∫ x, differentiatedSource (Basis.finTwoProd ℝ)
          ((Basis.finTwoProd ℝ) k)
          (pairCoefficient
            (RiemannianCenteredSmoothFluxCoefficients.coefficient
              e c z data.coefficientCutoff))
          data.state.gradient data.state.hessian
          (data.normalInverted.retained.sourceDerivative k) x * φ x := by
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  have hU : IsOpen (pairToArrow.symm '' data.core) :=
    pairToArrow.symm.isOpenMap data.core data.core_open
  have ha (i j : Fin 2) : ContDiffOn ℝ 2 (pairCoefficient a i j)
      (pairToArrow.symm '' data.core) := by
    change ContDiffOn ℝ 2 ((a i j) ∘ pairToArrow)
      (pairToArrow.symm '' data.core)
    apply ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).comp
          pairToArrow.contDiff.contDiffOn
    rintro x ⟨y, hy, rfl⟩
    simpa using HalfSpaceWithinApprox.open_upper_subset (data.core_upper hy)
  have hchild : ∀ᵐ x ∂volume,
      x ∈ pairToArrow.symm '' data.core → ∀ j,
        (RootData.reflectedChildState e c z data k).gradient j x =
          data.state.hessian j k x := by
    filter_upwards
      [RootData.reflectedChildState_gradient_ae_eq_parent_hessian
        e c z data k 0,
       RootData.reflectedChildState_gradient_ae_eq_parent_hessian
        e c z data k 1] with x h0 h1
    intro hx j
    fin_cases j
    · exact h0 hx
    · exact h1 hx
  exact data.normalInverted.retained.differentiatedEquationOnChildAELocal
    hU ha k hchild

/-- The root and its two seam-preserving reflected derivative children form
an actual absolute gradient level of depth one.  The constructor consumes
the almost-everywhere Hessian-column alignment proved above, so no arbitrary
pointwise replacement of mixed Sobolev representatives is made. -/
def RootData.initialGradientLevel
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    FiniteGradientLevelData 1 (Basis.finTwoProd ℝ) data.state
      (pairToArrow.symm '' data.core) :=
  FiniteGradientLevelData.firstOfChildrenAE data.state
    (fun k ↦ RootData.reflectedChildState e c z data k)
    (fun k j ↦
      RootData.reflectedChildState_gradient_ae_eq_parent_hessian
        e c z data k j)

@[simp] theorem RootData.initialGradientLevel_state_cons
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) (k : Fin 2) :
    (RootData.initialGradientLevel e c z data).level.state
        (DirectionWord.cons k ⟨[], by simp⟩) =
      RootData.reflectedChildState e c z data k := by
  rfl

/-- Ordered physical third tensor selected by the absolute first-gradient
level.  The order `[direction, i]` is the actual weak `direction`-derivative of the Hessian
slot `h j i`; keeping this representative avoids any pointwise replacement
of mixed Sobolev derivatives. -/
def RootData.reflectedChildThirdTensor
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (j i direction : Fin 2) : CoordinatePlane → ℝ :=
  (RootData.initialGradientLevel e c z data).jetData.jet j [direction, i] ∘
    pairToArrow.symm

/-- Boundary-valid first derivative of the physical source in the equation
for the `k`-th reflected derivative child. -/
def RootData.reflectedChildSourceDerivative
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k direction : Fin 2) : CoordinatePlane → ℝ :=
  HalfSpaceWithinDirectionalSource.sourceDerivative
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff) g h
    (RootData.reflectedChildThirdTensor e c z data) k direction

theorem RootData.reflectedChildThirdTensor_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (j i direction : Fin 2) : MemLp
      (RootData.reflectedChildThirdTensor e c z data j i direction) 2
      (volume.restrict upperHalfPlane) := by
  change MemLp
    ((RootData.initialGradientLevel e c z data).jetData.jet j [direction, i] ∘
      pairToArrow.symm) 2 (volume.restrict upperHalfPlane)
  rw [(RootData.initialGradientLevel e c z data).top_hessian_eq
    j direction [i] (by simp)]
  exact (((RootData.initialGradientLevel e c z data).level.state
    ⟨[i], by simp⟩).hessian_memLp j direction).comp_measurePreserving
      (volume_preserving_finTwoArrow ℝ) |>.restrict upperHalfPlane

theorem RootData.reflectedChildSourceDerivative_memLp
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k direction : Fin 2) : MemLp
      (RootData.reflectedChildSourceDerivative e c z data k direction) 2
      (volume.restrict upperHalfPlane) := by
  exact HalfSpaceWithinDirectionalSource.sourceDerivative_memLp
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff) g h
    (RootData.reflectedChildThirdTensor e c z data)
    (RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact)
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart)
    data.interiorApprox.first_memLp data.interiorApprox.second_memLp
    (RootData.reflectedChildThirdTensor_memLp e c z data) k direction

/-- Retain the equation of the `k`-th reflected derivative child together
with its first recursively generated source layer.  The source expression
uses the genuine zero load jet and the already constructed absolute
gradient jet, so its weak derivative is supplied by actual depth-one weak
graphs rather than by a formal smoothness assumption on the solution. -/
def RootData.reflectedChildLocalEquationFirstJet
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) :
    LocalEquationFirstJet (Basis.finTwoProd ℝ)
      (pairCoefficient
        (RiemannianCenteredSmoothFluxCoefficients.coefficient
          e c z data.coefficientCutoff))
      (RootData.reflectedChildState e c z data k)
      (pairToArrow.symm '' data.core) := by
  let w := Basis.finTwoProd ℝ
  let a := pairCoefficient
    (RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff)
  let U := pairToArrow.symm '' data.core
  let loadJet : List (Fin 2) → PairPlane → ℝ := fun _ _ ↦ 0
  let gradientJet := (RootData.initialGradientLevel e c z data).jetData.jet
  let sourceDerivative : Fin 2 → PairPlane → ℝ := fun direction ↦
    SmoothLinearExpr.eval
      (VariableEllipticSourceExpression.atomValue loadJet gradientJet)
      (SmoothLinearExpr.directionalDerivative
        (VariableEllipticSourceExpression.SourceAtom.next direction) (w direction)
        (VariableEllipticSourceExpression.equationSource w a [k]))
  have hU : IsOpen U := pairToArrow.symm.isOpenMap data.core data.core_open
  have ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U := by
    intro i j
    change ContDiffOn ℝ ∞
      ((RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff i j) ∘ pairToArrow) U
    apply (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).comp
          pairToArrow.contDiff.contDiffOn
    rintro x ⟨y, hy, rfl⟩
    simpa using HalfSpaceWithinApprox.open_upper_subset (data.core_upper hy)
  have hsource : Set.EqOn
      (SmoothLinearExpr.eval
        (VariableEllipticSourceExpression.atomValue loadJet gradientJet)
        (VariableEllipticSourceExpression.equationSource w a [k]))
      (RootData.reflectedChildSource e c z data k) U := by
    intro x hx
    rw [VariableEllipticSourceExpression.eval_equationSource_cons]
    simp only [loadJet,
      VariableEllipticSourceExpression.equationSource,
      SmoothLinearExpr.directionalDerivative,
      VariableEllipticSourceExpression.SourceAtom.next,
      VariableEllipticSourceExpression.atomValue,
      SmoothLinearExpr.eval]
    dsimp only [gradientJet, w, a]
    simp_rw [(RootData.initialGradientLevel e c z data).jetData.gradient_eq]
    simp_rw [(RootData.initialGradientLevel e c z data).jetData.hessian_eq]
    change differentiatedSource (Basis.finTwoProd ℝ)
      (Basis.finTwoProd ℝ k) _ data.state.gradient data.state.hessian
        (0 : PairPlane → ℝ) x = _
    rw [← data.sourceDerivative_zero k]
    exact (RootData.reflectedChildSource_eq_differentiatedSource
      e c z data k hx).symm
  refine
    { loadJet := loadJet
      gradientJet := gradientJet
      directions := [k]
      source := RootData.reflectedChildSource e c z data k
      sourceDerivative := sourceDerivative
      source_eqOn := hsource
      sourceDerivative_eq := fun _ ↦ rfl
      source_memLp := RootData.reflectedChildSource_memLp e c z data k
      source_weak := ?_
      equation := ?_ }
  · intro direction
    have hzero : ∀ atomDirections,
        atomDirections.length ≤ [k].length →
        HasWeakLineDerivAtOnLocallyL2 volume
          (loadJet atomDirections) (loadJet (direction :: atomDirections))
          (w direction) U := by
      intro atomDirections _
      exact ⟨(hasWeakLineDerivAt_const (μ := volume) 0 (w direction)).toOn,
        fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
    have hgradient : ∀ j atomDirections,
        atomDirections.length ≤ [k].length →
        HasWeakLineDerivAtOnLocallyL2 volume
          (gradientJet j atomDirections)
          (gradientJet j (direction :: atomDirections)) (w direction) U := by
      intro j atomDirections hlength
      exact (RootData.initialGradientLevel e c z data).jetData.weak
        direction j atomDirections (by simpa using hlength)
    have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
        (VariableEllipticSourceExpression.atomValue loadJet gradientJet)
        (VariableEllipticSourceExpression.SourceAtom.next direction) (w direction)
        (VariableEllipticSourceExpression.equationSource w a [k]) := by
      apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
      exact (VariableEllipticSourceExpression.atomsSatisfy_equationSource_order
        w a [k]).mono (by
          intro atom hatom
          cases atom with
          | load atomDirections => exact hzero atomDirections hatom
          | gradient j atomDirections => exact hgradient j atomDirections hatom)
    have H :=
      VariableEllipticSourceExpression.hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_on
        hU w a ha loadJet gradientJet [k] direction hatoms
    exact H.congr_on hsource (fun _ _ ↦ rfl)
  · intro φ hφ hφc hφU
    have H := RootData.reflectedChildEquation e c z data k φ hφ hφc hφU
    have heq : (fun x ↦ RootData.reflectedChildSource e c z data k x * φ x) =
        (fun x ↦ differentiatedSource (Basis.finTwoProd ℝ)
          (Basis.finTwoProd ℝ k) a data.state.gradient data.state.hessian
          (data.normalInverted.retained.sourceDerivative k) x * φ x) := by
      funext x
      by_cases hx : x ∈ U
      · rw [RootData.reflectedChildSource_eq_differentiatedSource
          e c z data k hx]
      · have hxt : x ∉ tsupport φ := fun hmem ↦ hx (hφU hmem)
        have hzero : φ x = 0 := by
          by_contra hne
          exact hxt (subset_tsupport _ (Function.mem_support.mpr hne))
        simp [hzero]
    refine ⟨H.1, ?_, ?_⟩
    · rw [heq]
      exact H.2.1
    · calc
        _ = ∫ x, differentiatedSource (Basis.finTwoProd ℝ)
            (Basis.finTwoProd ℝ k) a data.state.gradient data.state.hessian
            (data.normalInverted.retained.sourceDerivative k) x * φ x := by
              simpa [a, w] using H.2.2
        _ = _ := by rw [heq]

/-- On the physical core, the derivative stored by the recursively generated
pair-coordinate source is the one-sided physical representative above. -/
theorem RootData.reflectedChildSourceDerivative_eq_on_core
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k direction : Fin 2) {x : CoordinatePlane} (hx : x ∈ data.core) :
    (RootData.reflectedChildLocalEquationFirstJet e c z data k).sourceDerivative direction
        (pairToArrow.symm x) =
      RootData.reflectedChildSourceDerivative e c z data k direction x := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let gradientJet := (RootData.initialGradientLevel e c z data).jetData.jet
  have ha3 : ∀ i j, ContDiffOn ℝ 3 (A i j) data.core := fun i j ↦
    ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).mono
      (fun y hy ↦ HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper hy))
  rw [RootData.reflectedChildSourceDerivative]
  rw [HalfSpaceWithinDirectionalSource.sourceDerivative_eq_interior
    A g h (RootData.reflectedChildThirdTensor e c z data) k direction
      (data.core_upper hx)]
  rw [(RootData.reflectedChildLocalEquationFirstJet e c z data k).sourceDerivative_eq direction]
  change SmoothLinearExpr.eval
      (VariableEllipticSourceExpression.atomValue (fun _ _ ↦ 0) gradientJet)
      (SmoothLinearExpr.directionalDerivative
        (VariableEllipticSourceExpression.SourceAtom.next direction)
        (Basis.finTwoProd ℝ direction)
        (VariableEllipticSourceExpression.equationSource
          (Basis.finTwoProd ℝ) (pairCoefficient A) [k]))
        (pairToArrow.symm x) = _
  rw [congrFun
    (VariableEllipticSourceExpression.eval_directionalDerivative_equationSource_singleton
      (Basis.finTwoProd ℝ) (pairCoefficient A) gradientJet k direction)
    (pairToArrow.symm x)]
  unfold HalfSpaceWithinDirectionalSource.interiorSourceDerivative
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  have hA : DifferentiableAt ℝ (A i j) x :=
    ((ha3 i j).contDiffAt (data.core_open.mem_nhds hx)).differentiableAt
      (by norm_num)
  rw [HalfSpaceUpperGreenRetainedEquation.fderiv_coefficientDirectionalDerivative_pairCoefficient
    data.core_open A (fun i j ↦ (ha3 i j).of_le (by norm_num))
      i j k direction (pairToArrow.symm x) (by simp [hx])]
  rw [HalfSpaceUpperGreenRetainedEquation.fderiv_fderiv_coefficientDirectionalDerivative_pairCoefficient
    data.core_open A ha3 i j k i direction (pairToArrow.symm x) (by simp [hx])]
  rw [HalfSpaceUpperGreenRetainedEquation.fderiv_coefficientDirectionalDerivative_pairCoefficient
    data.core_open A (fun i j ↦ (ha3 i j).of_le (by norm_num))
      i j k i (pairToArrow.symm x) (by simp [hx])]
  have hcoefficient := HalfSpaceUpperGreenRetainedEquation.fderiv_pairCoefficient
    A i j k (pairToArrow.symm x) (by simpa using hA)
  simp only [pairToArrow.apply_symm_apply] at hcoefficient
  change coefficientDirectionalDerivative (Basis.finTwoProd ℝ k)
      (pairCoefficient A) i j (pairToArrow.symm x) =
    LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
      k A i j x at hcoefficient
  rw [hcoefficient]
  simp only [pairToArrow.apply_symm_apply]
  dsimp only [gradientJet]
  rw [(RootData.initialGradientLevel e c z data).jetData.gradient_eq j]
  rw [(RootData.initialGradientLevel e c z data).jetData.hessian_eq j i]
  rw [(RootData.initialGradientLevel e c z data).jetData.hessian_eq j direction]
  rw [data.state_gradient x hx j, data.state_hessian x hx j i,
    data.state_hessian x hx j direction]
  simp only [RootData.reflectedChildThirdTensor, Function.comp_apply, A]

/-- The global physical source representative and its boundary-valid first
derivative form the transported local weak graph on the physical core. -/
theorem RootData.reflectedChildSource_weak_physical
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k direction : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (RootData.reflectedChildSource e c z data k ∘ pairToArrow.symm)
      (RootData.reflectedChildSourceDerivative e c z data k direction)
      (coordinateAxis direction) data.core := by
  let seed := RootData.reflectedChildLocalEquationFirstJet e c z data k
  have H := LinearWeakHarmonicTransport.weak_graph volume volume pairToArrow
    (seed.source_weak direction)
  have Hcore : HasWeakLineDerivAtOnLocallyL2 volume
      (seed.source ∘ pairToArrow.symm)
      (seed.sourceDerivative direction ∘ pairToArrow.symm)
      (coordinateAxis direction) data.core := by
    simpa only [seed, pairToArrow_finTwoProd,
      ContinuousLinearEquiv.image_symm_image] using H
  exact Hcore.congr_on (fun _ _ ↦ rfl) (fun x hx ↦
    RootData.reflectedChildSourceDerivative_eq_on_core e c z data k direction hx)

/-- The reflected-child equation in the canonical arrow coordinates.  Both
integrability statements and the literal physical differentiated source are
transported; the measure factor cancels from the two sides. -/
theorem RootData.reflectedChildEquation_arrow
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) (k : Fin 2) :
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ data.core →
      Integrable (fun x ↦ ∑ i,
        flux
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff)
          (transportedState (RootData.reflectedChildState e c z data k)).gradient
          i x * fderiv ℝ φ x (coordinateAxis i)) volume ∧
      Integrable (fun x ↦ RootData.reflectedChildSource e c z data k
        (pairToArrow.symm x) * φ x) volume ∧
      (∫ x, ∑ i,
        flux
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff)
          (transportedState (RootData.reflectedChildState e c z data k)).gradient
          i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, RootData.reflectedChildSource e c z data k
          (pairToArrow.symm x) * φ x := by
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  have H := LinearWeakPoissonTransport.equation volume volume pairToArrow
    (RootData.reflectedChildEquation e c z data k)
  intro φ hφ hφc hφU
  have himage : pairToArrow '' (pairToArrow.symm '' data.core) = data.core := by
    ext x
    constructor
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      simpa using hw
    · intro hx
      exact ⟨pairToArrow.symm x, ⟨x, hx, rfl⟩,
        pairToArrow.apply_symm_apply x⟩
  have hφU' : tsupport φ ⊆ pairToArrow ''
      (pairToArrow.symm '' data.core) := by
    rwa [himage]
  have HT := H φ hφ hφc hφU'
  have hflux (x : CoordinatePlane) (i : Fin 2) :
      flux (pairCoefficient a)
          (RootData.reflectedChildState e c z data k).gradient i
          (pairToArrow.symm x) =
        flux a
          (transportedState
            (RootData.reflectedChildState e c z data k)).gradient i x := by
    simp only [flux, pairCoefficient, transportedState,
      Function.comp_apply, pairToArrow.apply_symm_apply]
  have hsource :
      (fun x ↦ differentiatedSource (Basis.finTwoProd ℝ)
          ((Basis.finTwoProd ℝ) k) (pairCoefficient a)
          data.state.gradient data.state.hessian
          (data.normalInverted.retained.sourceDerivative k)
          (pairToArrow.symm x) * φ x) =
        (fun x ↦ RootData.reflectedChildSource e c z data k
          (pairToArrow.symm x) * φ x) := by
    funext x
    by_cases hx : x ∈ data.core
    · rw [RootData.reflectedChildSource_eq_differentiatedSource
          e c z data k (show pairToArrow.symm x ∈
            pairToArrow.symm '' data.core from ⟨x, hx, rfl⟩)]
    · have hxt : x ∉ tsupport φ := fun hmem ↦ hx (hφU hmem)
      have hzero : φ x = 0 := by
        by_contra hne
        exact hxt (subset_tsupport φ (Function.mem_support.mpr hne))
      simp [hzero]
  dsimp only [a] at hflux
  simp_rw [hflux] at HT
  rw [hsource] at HT
  simpa only [a, pairToArrow_finTwoProd] using HT

/-- On a compact region where an arrow-coordinate source cutoff is one, the
child equation has the localized source as its literal right-hand side. -/
theorem RootData.reflectedChildEquation_arrow_localizedSource
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) (k : Fin 2)
    (η : CoordinatePlane → ℝ) {K : Set CoordinatePlane}
    (hKcore : K ⊆ data.core)
    (hηone : ∀ x ∈ K, η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ K →
      Integrable (fun x ↦ ∑ i,
        flux
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff)
          (transportedState (RootData.reflectedChildState e c z data k)).gradient
          i x * fderiv ℝ φ x (coordinateAxis i)) volume ∧
      Integrable (fun x ↦ η x *
        RootData.reflectedChildSource e c z data k (pairToArrow.symm x) *
          φ x) volume ∧
      (∫ x, ∑ i,
        flux
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff)
          (transportedState (RootData.reflectedChildState e c z data k)).gradient
          i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, η x *
          RootData.reflectedChildSource e c z data k (pairToArrow.symm x) *
            φ x := by
  intro φ hφ hφc hφK
  have H := RootData.reflectedChildEquation_arrow e c z data k
    φ hφ hφc (hφK.trans hKcore)
  have hsource :
      (fun x ↦ RootData.reflectedChildSource e c z data k
          (pairToArrow.symm x) * φ x) =
        (fun x ↦ η x *
          RootData.reflectedChildSource e c z data k (pairToArrow.symm x) *
            φ x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · have hxK := hφK hx
      have hone := (hηone x hxK).self_of_nhds
      rw [hone]
      ring
    · have hzero : φ x = 0 := by
        by_contra hne
        exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
      simp [hzero]
  rw [hsource] at H
  exact H

/-- Localize the genuine differentiated source of a reflected child inside
the physical pair-coordinate core, retain both Leibniz terms of its first
weak derivatives, and transport the result to the arrow coordinates used by
the boundary energy API. -/
def RootData.reflectedChildLocalizedSourceApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) (ψ : PairPlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ pairToArrow.symm '' data.core) :
    let seed := RootData.reflectedChildLocalEquationFirstJet e c z data k
    HalfSpaceWeakFirstApprox.Approx
      ((fun x ↦ ψ x * seed.source x) ∘ pairToArrow.symm)
      (fun i ↦ (fun x ↦ ψ x * seed.sourceDerivative i x +
        seed.source x * fderiv ℝ ψ x (Basis.finTwoProd ℝ i)) ∘
          pairToArrow.symm) := by
  dsimp only
  exact transportedLocalFirstApprox
    (RootData.reflectedChildLocalEquationFirstJet e c z data k).source_weak
      ψ hψ hψc hψU

/-- The transported differentiated child equation supplies the exact
zero-Dirichlet half-plane weak equation required by the boundary energy
bootstrap.  Tests may meet the boundary; only their upper support must stay
inside the physical core. -/
theorem RootData.reflectedChildZeroBoundaryEquation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (hUcore : U ∩ openUpperHalfPlane ⊆ data.core)
    (hηone : ∀ x ∈ U ∩ openUpperHalfPlane,
      η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x, ∑ i, ∑ j,
        RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff i j x *
          (transportedState
            (RootData.reflectedChildState e c z data k)).gradient j x *
          fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane)) =
        ∫ x, η x *
          RootData.reflectedChildSource e c z data k (pairToArrow.symm x) *
            φ x ∂(volume.restrict upperHalfPlane) := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let child := transportedState (RootData.reflectedChildState e c z data k)
  let R : CoordinatePlane → ℝ := fun x ↦ η x *
    RootData.reflectedChildSource e c z data k (pairToArrow.symm x)
  have hR : MemLp R 2 (volume.restrict upperHalfPlane) := by
    have hsource : MemLp
        (RootData.reflectedChildSource e c z data k ∘ pairToArrow.symm)
        2 volume :=
      (RootData.reflectedChildSource_memLp e c z data k).comp_measurePreserving
        (volume_preserving_finTwoArrow ℝ)
    have hηtop : MemLp η (⊤ : ℝ≥0∞) volume :=
      hη.continuous.memLp_top_of_hasCompactSupport hηc volume
    have hproduct : MemLp
        (η * (RootData.reflectedChildSource e c z data k ∘ pairToArrow.symm))
        2 volume := hηtop.mul hsource
    have hproductR : MemLp R 2 volume := by
      change MemLp
        (η * (RootData.reflectedChildSource e c z data k ∘ pairToArrow.symm))
        2 volume
      exact hproduct
    exact hproductR.restrict upperHalfPlane
  apply HalfSpaceLocalFluxDivergence.zeroBoundary_of_fullPlane_interior_poisson_equation
    (toUpperGreenW22Data (RootData.reflectedChildInteriorApprox e c z data k))
    A
    (fun i j ↦ (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num))
    (RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact)
    R hR hU
  intro φ hφ hφc hφsupport
  have H := RootData.reflectedChildEquation_arrow_localizedSource
    e c z data k η hUcore hηone φ (hφ.of_le (by norm_num)) hφc
      hφsupport
  simpa only [A, child, R, flux, Finset.sum_mul] using H.2.2

/-- The stored seam-crossing carrier produces an actual boundary energy
cutoff.  Its full support stays in the physical coefficient plateau, its
strict-upper support stays in the retained equation core, and its plateau is
an open neighborhood of the boundary center. -/
theorem RootData.exists_boundaryEnergyCutoff
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    ∃ (η : CoordinatePlane → ℝ) (U : Set CoordinatePlane) (D : ℝ),
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ data.coreCarrier ∧
      tsupport η ∩ openUpperHalfPlane ⊆ data.core ∧
      IsOpen U ∧ T z ∈ U ∧ U ⊆ data.coreCarrier ∧
      U ∩ openUpperHalfPlane ⊆ data.core ∧
      (∀ x ∈ U, η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ η x ^ 2 ≤ 1) ∧
      0 < D ∧ ∀ x,
        (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp data.coreCarrier_open
    (T z) data.center_mem_coreCarrier
  let K := Metric.closedBall (T z) (ε / 4)
  let V := Metric.ball (T z) (ε / 2)
  have hK : IsCompact K := isCompact_closedBall (x := T z) (r := ε / 4)
  have hV : IsOpen V := Metric.isOpen_ball
  have hKV : K ⊆ V := by
    exact Metric.closedBall_subset_ball (by linarith : ε / 4 < ε / 2)
  obtain ⟨η, D, hη, hηc, hηV, hηone, hηrange, hD, hηderiv⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK hV hKV
  let U := Metric.ball (T z) (ε / 4)
  have hVcarrier : V ⊆ data.coreCarrier := by
    intro x hx
    apply hball
    exact Metric.ball_subset_ball (by linarith : ε / 2 ≤ ε) hx
  have hUcarrier : U ⊆ data.coreCarrier := by
    intro x hx
    exact hVcarrier (Metric.ball_subset_ball (by linarith : ε / 4 ≤ ε / 2) hx)
  refine ⟨η, U, D, hη, hηc, hηV.trans hVcarrier, ?_,
    Metric.isOpen_ball, ?_, hUcarrier, ?_, ?_, hηrange, hD, hηderiv⟩
  · exact fun x hx ↦ data.coreCarrier_upper
      ⟨hVcarrier (hηV hx.1), hx.2⟩
  · rw [Metric.mem_ball]
    simpa only [dist_self] using (show 0 < ε / 4 by positivity)
  · exact fun x hx ↦ data.coreCarrier_upper ⟨hUcarrier hx.1, hx.2⟩
  · intro x hx
    exact hηone x (Metric.ball_subset_closedBall hx)

/-- Every compact region inside the physical core admits a source cutoff
which is identically one near that region and whose transported localized
source has a genuine first-order smooth approximation. -/
theorem RootData.exists_reflectedChildLocalizedSourceApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) {K : Set PairPlane} (hK : IsCompact K)
    (hKU : K ⊆ pairToArrow.symm '' data.core) :
    let seed := RootData.reflectedChildLocalEquationFirstJet e c z data k
    ∃ ψ : PairPlane → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ pairToArrow.symm '' data.core ∧
      (∀ x ∈ K, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) ∧
      Nonempty (HalfSpaceWeakFirstApprox.Approx
        ((fun x ↦ ψ x * seed.source x) ∘ pairToArrow.symm)
        (fun i ↦ (fun x ↦ ψ x * seed.sourceDerivative i x +
          seed.source x * fderiv ℝ ψ x (Basis.finTwoProd ℝ i)) ∘
            pairToArrow.symm)) := by
  dsimp only
  have hU : IsOpen (pairToArrow.symm '' data.core) :=
    pairToArrow.symm.isOpenMap data.core data.core_open
  obtain ⟨ψ, hψ, hψc, hψU, hψone, _hψrange⟩ :=
    NestedInteriorCutoffs.bounded hK hU hKU
  exact ⟨ψ, hψ, hψc, hψU, hψone,
    ⟨RootData.reflectedChildLocalizedSourceApprox
      e c z data k ψ hψ hψc hψU⟩⟩

/-- Attach the literal zero finite load package required by the successor
API to a retained reflected child.  Its depth is computed from the child's
actual direction word, so no unused all-orders load hypothesis is added. -/
def RootData.reflectedChildWithLoadData
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) :
    LocalEquationFirstJet.WithLoadData (Basis.finTwoProd ℝ)
      (pairCoefficient
        (RiemannianCenteredSmoothFluxCoefficients.coefficient
          e c z data.coefficientCutoff))
      (RootData.reflectedChildState e c z data k)
      (pairToArrow.symm '' data.core) := by
  let seed := RootData.reflectedChildLocalEquationFirstJet e c z data k
  let zeroLocal (direction : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (0 : PairPlane → ℝ) (0 : PairPlane → ℝ)
      (Basis.finTwoProd ℝ direction) (pairToArrow.symm '' data.core) :=
    ⟨(hasWeakLineDerivAt_const (μ := volume) 0
        (Basis.finTwoProd ℝ direction)).toOn,
      fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
  refine
    { seed := seed
      loadData :=
        { jet := fun _ _ ↦ 0
          weak := fun direction _ _ ↦ zeroLocal direction }
      load_eq := ?_ }
  intro atomDirections _ x _
  rfl

/-- Invert the normal coefficient in each retained reflected-child equation.
Nonvanishing is discharged from positivity of the intrinsic Riemannian flux
coefficient on the stored physical coefficient plateau. -/
def RootData.reflectedChildNormalInverted
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) :
    NormalInvertedEquation (Basis.finTwoProd ℝ)
      (pairCoefficient
        (RiemannianCenteredSmoothFluxCoefficients.coefficient
          e c z data.coefficientCutoff))
      (RootData.reflectedChildState e c z data k)
      (pairToArrow.symm '' data.core) := by
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let U := pairToArrow.symm '' data.core
  have hU : IsOpen U := pairToArrow.symm.isOpenMap data.core data.core_open
  have ha : ∀ i j, ContDiffOn ℝ 1 (pairCoefficient a i j) U := by
    intro i j
    change ContDiffOn ℝ 1 ((a i j) ∘ pairToArrow) U
    apply ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).comp
          pairToArrow.contDiff.contDiffOn
    rintro x ⟨y, hy, rfl⟩
    simpa using HalfSpaceWithinApprox.open_upper_subset (data.core_upper hy)
  have hn : ∀ x ∈ U, pairCoefficient a 0 0 x ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [pairCoefficient, pairToArrow.apply_symm_apply]
    dsimp only [a]
    rw [RiemannianCenteredSmoothFluxCoefficients.coefficient_eq_physical
      e c z (data.coefficientPlateau_one y
        (data.core_coefficientPlateau hy)) 0 0]
    have hyrange := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z data.center_boundary
        (HalfSpaceWithinApprox.open_upper_subset (data.core_upper hy))
    have htarget := data.coefficientPlateau_chart (q y) hyrange
      (by simpa using data.core_coefficientPlateau hy)
    exact (RiemannianCenteredFluxRegularity.diagonal_pos
      e c z 0 htarget).ne'
  exact NormalInvertedEquation.ofRetained
    (RootData.reflectedChildLocalEquationFirstJet e c z data k) hU ha hn

/-- The normal representative selected from a reflected child equation is
exactly the physical pure-normal third derivative already present in the
one-sided depth-three jet. -/
theorem RootData.reflectedChildNormalFormula_ae_eq_physical
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ pairToArrow.symm '' data.core →
      normalHessianFormula (Basis.finTwoProd ℝ)
        (pairCoefficient
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff))
        (RootData.reflectedChildState e c z data k)
        (RootData.reflectedChildSource e c z data k) x =
      thirdComponent data.thirdTangential data.thirdMixed data.thirdNormal
        k 0 0 (pairToArrow x) := by
  filter_upwards
    [(RootData.reflectedChildNormalInverted e c z data k).normal_ae_eq]
      with x hx
  intro hxcore
  have hsource :
      (RootData.reflectedChildNormalInverted e c z data k).retained.source =
        RootData.reflectedChildSource e c z data k := rfl
  rw [← hsource]
  rw [hx hxcore]
  rcases hxcore with ⟨y, hy, rfl⟩
  simpa using RootData.reflectedChildState_hessian e c z data k 0 0 hy

/-- Every order-three absolute slot of the initialized level is the physical
third component carried by the same one-sided jet. -/
theorem RootData.initialGradientLevel_jet_two
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k j i : Fin 2) {x : CoordinatePlane} (hx : x ∈ data.core) :
    (RootData.initialGradientLevel e c z data).jetData.jet j [i, k]
        (pairToArrow.symm x) =
      thirdComponent data.thirdTangential data.thirdMixed data.thirdNormal
        k j i x := by
  rw [(RootData.initialGradientLevel e c z data).top_hessian_eq
    j i [k] (by simp)]
  change (RootData.reflectedChildState e c z data k).hessian j i
      (pairToArrow.symm x) = _
  exact RootData.reflectedChildState_hessian e c z data k j i hx

/-- Exact normal-tail alignment between the initialized absolute level and
the physical symmetric depth-three jet. -/
theorem RootData.initialGradientLevel_normalAlign
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 3) {x : CoordinatePlane} (hx : x ∈ data.core) :
    (RootData.initialGradientLevel e c z data).jetData.jet 0
        (symmetricTailWord 1 k).1 (pairToArrow.symm x) =
      data.symmetricJet.slot 3 k.succ x := by
  fin_cases k
  · change (RootData.initialGradientLevel e c z data).jetData.jet 0
      [1, 1] (pairToArrow.symm x) = data.symmetricJet.slot 3 1 x
    rw [RootData.initialGradientLevel_jet_two e c z data 1 0 1 hx]
    rw [data.symmetric_slot 3 (by norm_num) 1]
    rfl
  · change (RootData.initialGradientLevel e c z data).jetData.jet 0
      [0, 1] (pairToArrow.symm x) = data.symmetricJet.slot 3 2 x
    rw [RootData.initialGradientLevel_jet_two e c z data 1 0 0 hx]
    rw [data.symmetric_slot 3 (by norm_num) 2]
    rfl
  · change (RootData.initialGradientLevel e c z data).jetData.jet 0
      [0, 0] (pairToArrow.symm x) = data.symmetricJet.slot 3 3 x
    rw [RootData.initialGradientLevel_jet_two e c z data 0 0 0 hx]
    rw [data.symmetric_slot 3 (by norm_num) 3]
    rfl

/-- Exact all-tangential alignment at the same initial level. -/
theorem RootData.initialGradientLevel_pureAlign
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    {x : CoordinatePlane} (hx : x ∈ data.core) :
    (RootData.initialGradientLevel e c z data).jetData.jet 1
        (symmetricTailWord 1 0).1 (pairToArrow.symm x) =
      data.symmetricJet.slot 3 0 x := by
  change (RootData.initialGradientLevel e c z data).jetData.jet 1
    [1, 1] (pairToArrow.symm x) = data.symmetricJet.slot 3 0 x
  rw [RootData.initialGradientLevel_jet_two e c z data 1 1 1 hx]
  rw [data.symmetric_slot 3 (by norm_num) 0]
  rfl

/-- The order-zero symmetric representative and the transported reflected
root agree on the physical core.  The equality is deliberately local: the
unlocalized physical scalar need not equal its compact reflected
representative away from the cutoff plateau. -/
theorem RootData.initialRoot_eqOn
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    Set.EqOn (data.symmetricJet.slot 0 0)
      (transportedState data.state).value data.core := by
  intro x hx
  rw [data.symmetric_slot 0 (by norm_num) 0]
  change f x = data.state.value (pairToArrow.symm x)
  exact (data.state_value x hx).symm

/-- The physical depth-three seed is an actual coupled recursive cell of
absolute depth one.  Its working pair domain is exactly the inverse image
of the physical coordinate core; all four coupling invariants are inherited
from the simultaneously constructed one-sided jet and reflected states. -/
def RootData.initialCoupled
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    CoupledSymmetricTailData 1
      (pairToArrow.symm '' data.core) (pairToArrow.symm '' data.core)
      data.state := by
  have himage : pairToArrow '' (pairToArrow.symm '' data.core) ⊆ data.core := by
    intro x hx
    rcases hx with ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hx
  have hcoreJet : data.core ⊆
      Metric.ball (T z) (data.radius / 4) ∩ openUpperHalfPlane := by
    intro x hx
    apply data.reflectionSupport_jet
    have hnonzero : data.reflectionCutoff x ≠ 0 := by
      rw [(data.reflectionCutoff_one x hx).self_of_nhds]
      norm_num
    exact ⟨subset_tsupport data.reflectionCutoff hnonzero, data.core_upper hx⟩
  have hjet := himage.trans hcoreJet
  refine
    { tower := RootData.initialGradientLevel e c z data
      symmetric := data.symmetricJet.restrict hjet
      normalAlign := ?_
      pureAlign := ?_
      root_eq := ?_ }
  · intro k
    filter_upwards [] with y
    intro hy
    rcases hy with ⟨x, hx, rfl⟩
    simpa only [SymmetricUpperWeakFiniteJet.restrict,
      pairToArrow.apply_symm_apply] using
        RootData.initialGradientLevel_normalAlign e c z data k hx
  · filter_upwards [] with y
    intro hy
    rcases hy with ⟨x, hx, rfl⟩
    simpa only [SymmetricUpperWeakFiniteJet.restrict,
      pairToArrow.apply_symm_apply] using
        RootData.initialGradientLevel_pureAlign e c z data hx
  · intro x hx
    change data.symmetricJet.slot 0 0 x =
      (transportedState data.state).value x
    apply RootData.initialRoot_eqOn e c z data
    exact himage hx

/-- A compactly sourced physical weak field produces the complete retained
root package when its source vanishes on an open boundary-coordinate germ. -/
theorem exists_root_of_local_source_zero
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    (Ksource : Set M) (hKsource : IsCompact Ksource) (rho : M → ℝ)
    (O : Set CoordinatePlane) (hO : IsOpen O) (hzO : T z ∈ O)
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
    MemLp rho 2
      ((Pointwise.riemannianMeasure I (b).addHaar b).restrict Ksource) →
    (∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I (b).addHaar b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p))
        (Pointwise.riemannianMeasure I (b).addHaar b) ∧
      (∫ p, G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I (b).addHaar b) v) p)
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) =
        ∫ p in Ksource, rho p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v p
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) →
    (∀ x ∈ O ∩ upperHalfPlane,
      (Ksource.indicator rho) ((extChartAt I c).symm (q x)) = 0) →
    (∀ x ∈ O ∩ upperHalfPlane,
      q x ∈ (extChartAt I c).target → ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x)) →
    Nonempty (RootData e c z (f := f) (g := g) (h := h)) := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro G hrho Hweak hsourcezero hgeq
  obtain ⟨delta, D, K, B, W₀, eta, psi, hdelta, hD, hK, hconv,
      hKT, hW₀, heta, hetac, hetaW₀, hetaone, hetabounds, hetaderiv,
      hchart₀, hB, hBT, hpsi, hpsic, hpsisB, hlocal, hunit,
      hplateauShift, hread⟩ :=
    BoundaryEnergyLocalization.exists_localization e c z hz hzb
  let Wbase := BoundaryEnergyLocalization.plateauOpen e z W₀ psi
  let W := Wbase ∩ O
  have hW : IsOpen W :=
    (BoundaryEnergyLocalization.isOpen_plateauOpen e z hW₀).inter hO
  have hWchart : ∀ y ∈ range I, T y ∈ W →
      y ∈ (extChartAt I c).target := by
    intro y hy hyW
    exact BoundaryEnergyLocalization.plateauOpen_chart e c z hchart₀ y hy hyW.1
  have hWone : ∀ x ∈ W, psi (q x) = 1 := by
    intro x hx
    exact BoundaryEnergyLocalization.plateauOpen_one e z hx.1
  have hpsis : tsupport psi ∩ range I ⊆ (extChartAt I c).target :=
    fun _ hx ↦ hBT (hpsisB hx)
  have hpeta : T z ∈ tsupport eta := by
    apply subset_tsupport
    change eta (T z) ≠ 0
    rw [hetaone.self_of_nhds]
    norm_num
  have hpupper : T z ∈ upperHalfPlane :=
    HalfSpaceEnergyLift.center_mem_upper e z hzb
      (extChartAt_target_subset_range c hz)
  have hpWbase : T z ∈ Wbase :=
    BoundaryEnergyLocalization.support_subset_plateauOpen
      e z hetaW₀ hlocal ⟨hpeta, hpupper⟩
  have hpW : T z ∈ W := ⟨hpWbase, hzO⟩
  obtain ⟨r, hr, H, N, P, symmetric, hsymm, data⟩ :=
    RiemannianPhysicalHarmonicBoundaryFiniteJet.exists_local_boundaryJets_of_local_source_zero
        e c z metric hz hzb Ksource hKsource rho O hO hzO base hvalue
          hK₀ hz₀ G hrho Hweak hsourcezero hgeq
  let Kjet := Metric.closedBall (T z) (r / 4) ∩ upperHalfPlane
  let Hjet : Fin 2 → CoordinatePlane → ℝ :=
    fun i ↦ Kjet.indicator (H i)
  let Njet : CoordinatePlane → ℝ := Kjet.indicator N
  let Pjet : CoordinatePlane → ℝ := Kjet.indicator P
  have jetData : LocalUpperWeakFiniteJet 3
      (Metric.ball (T z) (r / 4) ∩ openUpperHalfPlane)
      (boundaryJet f g h Hjet Njet Pjet) := by
    simpa only [Kjet, Hjet, Njet, Pjet] using data
  obtain ⟨chi, U, V, hchi, hchic, hchiV, hU, hUupper, hUW,
      hV, hpV, hVW, hVupper, hchione⟩ :=
    exists_boundaryReflectionCutoffIn (T z) hr hW hpW
  have hsourcezeroW : ∀ x ∈ W ∩ upperHalfPlane,
      (Ksource.indicator rho) ((extChartAt I c).symm (q x)) = 0 := by
    intro x hx
    exact hsourcezero x ⟨hx.1.2, hx.2⟩
  have hgeqW : ∀ x ∈ W ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x) := by
    intro x hx j
    apply hgeq x ⟨hx.1.2, hx.2⟩
    have hrange := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z hzb hx.2
    apply hWchart (q x) hrange
    simpa using hx.1
  let normal := ofLocalSourceZeroBoundaryJet e c z metric hzb
    Ksource hKsource rho base psi hpsi hpsic hpsis W hWchart hWone
      hU hUupper hUW Hjet Njet Pjet jetData chi hchi hchic hchiV
        hchione G hrho Hweak hsourcezeroW hgeqW
  let state := pairState (ofLocalUpperWeakFiniteJet jetData chi hchi hchic
    hchiV [] (by norm_num))
  have hstate (x : CoordinatePlane) (hx : x ∈ U) :=
    ofLocalUpperWeakFiniteJet_eq_on_plateau jetData chi hchi hchic hchiV
      [] (by norm_num) (HalfSpaceWithinApprox.open_upper_subset (hUupper hx))
        (hchione x hx)
  have hstateValue : ∀ x ∈ U, state.value (pairToArrow.symm x) = f x := by
    intro x hx
    simpa [state, pairState, boundaryJet] using (hstate x hx).1
  have hstateGradient : ∀ x ∈ U, ∀ j,
      state.gradient j (pairToArrow.symm x) = g j x := by
    intro x hx j
    simpa [state, pairState, boundaryJet] using (hstate x hx).2.1 j
  have hstateHessian : ∀ x ∈ U, ∀ j i,
      state.hessian j i (pairToArrow.symm x) = h j i x := by
    intro x hx j i
    simpa [state, pairState, boundaryJet] using (hstate x hx).2.2 j i
  have hsourceDerivativeZero : ∀ k,
      normal.retained.sourceDerivative k = 0 := by
    intro k
    simp [normal, ofLocalSourceZeroBoundaryJet,
      ofLocalHomogeneousBoundaryJet,
      NormalInvertedEquation.ofRetained,
      localEquationFirstJetZeroOfUpperIdentity,
      localEquationFirstJetZeroOfCoordinateIdentity,
      SmoothDirectionalLoadJet.localEquationFirstJet,
      SmoothDirectionalLoadJet.jet]
    funext x
    rfl
  have hsourceDerivative : ∀ k,
      MemLp (normal.retained.sourceDerivative k) 2 volume := by
    intro k
    rw [hsourceDerivativeZero k]
    exact MemLp.zero
  exact ⟨⟨r, hr, hzb, base, hvalue, Hjet, Njet, Pjet, jetData, symmetric, hsymm,
    psi, hpsi, hpsic, hpsis, W, hW,
    hWchart, hWone, chi, hchi, hchic, U, hU, hUupper, hUW,
    V, hV, hpV, hVW, hVupper, hchiV,
    hchione, state, hstateValue, hstateGradient, hstateHessian, normal,
    hsourceDerivative, hsourceDerivativeZero⟩⟩

/-- Physical weak harmonicity produces the complete retained root package
without an abstract PDE assumption or a lower-half-plane metric extension. -/
theorem exists_root
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
    (∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I (b).addHaar b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p))
        (Pointwise.riemannianMeasure I (b).addHaar b) ∧
      (∫ p, G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p)
        ∂(Pointwise.riemannianMeasure I (b).addHaar b)) = 0) →
    (∀ x ∈ upperHalfPlane,
      q x ∈ (extChartAt I c).target → ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x)) →
    Nonempty (RootData e c z (f := f) (g := g) (h := h)) := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro G Hweak hgeq
  obtain ⟨delta, D, K, B, W₀, eta, psi, hdelta, hD, hK, hconv,
      hKT, hW₀, heta, hetac, hetaW₀, hetaone, hetabounds, hetaderiv,
      hchart₀, hB, hBT, hpsi, hpsic, hpsisB, hlocal, hunit,
      hplateauShift, hread⟩ :=
    BoundaryEnergyLocalization.exists_localization e c z hz hzb
  let W := BoundaryEnergyLocalization.plateauOpen e z W₀ psi
  have hW : IsOpen W :=
    BoundaryEnergyLocalization.isOpen_plateauOpen e z hW₀
  have hWchart : ∀ y ∈ range I, T y ∈ W →
      y ∈ (extChartAt I c).target :=
    BoundaryEnergyLocalization.plateauOpen_chart e c z hchart₀
  have hWone : ∀ x ∈ W, psi (q x) = 1 := by
    intro x hx
    exact BoundaryEnergyLocalization.plateauOpen_one e z hx
  have hpsis : tsupport psi ∩ range I ⊆ (extChartAt I c).target :=
    fun _ hx ↦ hBT (hpsisB hx)
  have hpeta : T z ∈ tsupport eta := by
    apply subset_tsupport
    change eta (T z) ≠ 0
    rw [hetaone.self_of_nhds]
    norm_num
  have hpupper : T z ∈ upperHalfPlane :=
    HalfSpaceEnergyLift.center_mem_upper e z hzb
      (extChartAt_target_subset_range c hz)
  have hpW : T z ∈ W :=
    BoundaryEnergyLocalization.support_subset_plateauOpen
      e z hetaW₀ hlocal ⟨hpeta, hpupper⟩
  obtain ⟨r, hr, H, N, P, symmetric, hsymm, data⟩ :=
    RiemannianPhysicalHarmonicBoundaryFiniteJet.exists_local_boundaryJets
      e c z metric hz hzb base hvalue hK₀ hz₀ G Hweak hgeq
  let Kjet := Metric.closedBall (T z) (r / 4) ∩ upperHalfPlane
  let Hjet : Fin 2 → CoordinatePlane → ℝ :=
    fun i ↦ Kjet.indicator (H i)
  let Njet : CoordinatePlane → ℝ := Kjet.indicator N
  let Pjet : CoordinatePlane → ℝ := Kjet.indicator P
  have jetData : LocalUpperWeakFiniteJet 3
      (Metric.ball (T z) (r / 4) ∩ openUpperHalfPlane)
      (boundaryJet f g h Hjet Njet Pjet) := by
    simpa only [Kjet, Hjet, Njet, Pjet] using data
  obtain ⟨chi, U, V, hchi, hchic, hchiV, hU, hUupper, hUW,
      hV, hpV, hVW, hVupper, hchione⟩ :=
    exists_boundaryReflectionCutoffIn (T z) hr hW hpW
  have hgeqW : ∀ x ∈ W ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x) := by
    intro x hx j
    apply hgeq x hx.2
    have hrange := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z hzb hx.2
    apply hWchart (q x) hrange
    simpa using hx.1
  let normal := ofPhysicalHarmonicBoundaryJet e c z metric hzb base
    psi hpsi hpsic hpsis W hWchart hWone hU hUupper hUW
      Hjet Njet Pjet jetData
      chi hchi hchic hchiV hchione G Hweak hgeqW
  let state := pairState (ofLocalUpperWeakFiniteJet jetData chi hchi hchic
    hchiV [] (by norm_num))
  have hstate (x : CoordinatePlane) (hx : x ∈ U) :=
    ofLocalUpperWeakFiniteJet_eq_on_plateau jetData chi hchi hchic hchiV
      [] (by norm_num) (HalfSpaceWithinApprox.open_upper_subset (hUupper hx))
        (hchione x hx)
  have hstateValue : ∀ x ∈ U, state.value (pairToArrow.symm x) = f x := by
    intro x hx
    simpa [state, pairState, boundaryJet] using (hstate x hx).1
  have hstateGradient : ∀ x ∈ U, ∀ j,
      state.gradient j (pairToArrow.symm x) = g j x := by
    intro x hx j
    simpa [state, pairState, boundaryJet] using (hstate x hx).2.1 j
  have hstateHessian : ∀ x ∈ U, ∀ j i,
      state.hessian j i (pairToArrow.symm x) = h j i x := by
    intro x hx j i
    simpa [state, pairState, boundaryJet] using (hstate x hx).2.2 j i
  have hsourceDerivativeZero : ∀ k,
      normal.retained.sourceDerivative k = 0 := by
    intro k
    simp [normal, ofPhysicalHarmonicBoundaryJet,
      ofLocalHomogeneousBoundaryJet,
      NormalInvertedEquation.ofRetained,
      localEquationFirstJetZeroOfUpperIdentity,
      localEquationFirstJetZeroOfCoordinateIdentity,
      SmoothDirectionalLoadJet.localEquationFirstJet,
      SmoothDirectionalLoadJet.jet]
    funext x
    rfl
  have hsourceDerivative : ∀ k,
      MemLp (normal.retained.sourceDerivative k) 2 volume := by
    intro k
    rw [hsourceDerivativeZero k]
    exact MemLp.zero
  exact ⟨⟨r, hr, hzb, base, hvalue, Hjet, Njet, Pjet, jetData, symmetric, hsymm,
    psi, hpsi, hpsic, hpsis, W, hW,
    hWchart, hWone, chi, hchi, hchic, U, hU, hUupper, hUW,
    V, hV, hpV, hVW, hVupper, hchiV,
    hchione, state, hstateValue, hstateGradient, hstateHessian, normal,
    hsourceDerivative, hsourceDerivativeZero⟩⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedChildTangentialOddSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedChildTangentialOddSupport

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedTangentialChild_valueTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedTangentialChild_valueTrace_zero

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildInteriorApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildInteriorApprox

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildNormalFormula_ae_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildNormalFormula_ae_eq_physical

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildNormalInverted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildNormalInverted

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildWithLoadData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildWithLoadData

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildLocalEquationFirstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildLocalEquationFirstJet

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildLocalizedSourceApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildLocalizedSourceApprox

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildZeroBoundaryEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildZeroBoundaryEquation

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_boundaryEnergyCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_boundaryEnergyCutoff

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildEquation_arrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildEquation_arrow

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildEquation_arrow_localizedSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildEquation_arrow_localizedSource

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedChildLocalizedSourceApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_reflectedChildLocalizedSourceApprox

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildSource_eq_differentiatedSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildSource_eq_differentiatedSource

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildSource_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildSource_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildThirdTensor_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildThirdTensor_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildSourceDerivative_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildSourceDerivative_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildSourceDerivative_eq_on_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildSourceDerivative_eq_on_core

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildSource_weak_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildSource_weak_physical

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.normalFormula_ae_eq_symmetric_pureNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.normalFormula_ae_eq_symmetric_pureNormal

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildState_gradient_ae_eq_parent_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildState_gradient_ae_eq_parent_hessian

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildEquation

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.initialGradientLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.initialGradientLevel

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.initialGradientLevel_normalAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.initialGradientLevel_normalAlign

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.initialRoot_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.initialRoot_eqOn

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.initialCoupled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.initialCoupled

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.exists_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.exists_root

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.exists_root_of_local_source_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.exists_root_of_local_source_zero

end AxiomCheck
