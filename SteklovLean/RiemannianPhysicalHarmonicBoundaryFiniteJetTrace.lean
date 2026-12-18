module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetSourcePackage

@[expose] public section

/-!
# Trace input for the arbitrary reflection successor

Compact support and the pure tangential zero trace are independent of the
word length.  This module states them directly for an arbitrary
`BoundaryReflectionPackage`, providing the trace half of the next boundary
energy cycle.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceUpperGreenGlobalWeakState
open HalfSpacePairNormalGainTransport
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Canonical one-sided approximation of an arbitrary reflected child. -/
def BoundaryReflectionPackage.interiorApprox
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k : Fin 2) :=
  HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
    (package.state word k)
    (package.state_value_hasCompactSupport word k)

/-- One compact set contains the odd tangential first jet of any reflected
child, uniformly without reference to the derivative depth. -/
theorem BoundaryReflectionPackage.exists_tangentialOddSupport
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n) (k : Fin 2) :
    let child := package.state word k
    ∃ K : Set CoordinatePlane, IsCompact K ∧
      ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
        HalfSpaceDirichletOddExtension.oddExtendValue
            (child.gradient 1) x = 0 ∧
          ∀ j, HalfSpaceDirichletOddExtension.oddExtendFirst
            (fun i ↦ child.hessian 1 i) j x = 0 := by
  dsimp only
  let child := package.state word k
  let V := HalfSpaceDirichletOddExtension.oddExtendValue (child.gradient 1)
  let G := HalfSpaceDirichletOddExtension.oddExtendFirst
    (fun i ↦ child.hessian 1 i)
  have hV : HasCompactSupport V :=
    HalfSpaceDirichletOddExtension.oddExtendValue_hasCompactSupport
      (package.state_gradient_hasCompactSupport word k 1)
  have hG (j : Fin 2) : HasCompactSupport (G j) :=
    HalfSpaceDirichletOddExtension.oddExtendFirst_hasCompactSupport
      (fun i ↦ package.state_hessian_hasCompactSupport word k 1 i) j
  let K := tsupport V ∪ tsupport (G 0) ∪ tsupport (G 1)
  have hK : IsCompact K := (hV.union (hG 0)).union (hG 1)
  refine ⟨K, hK, .of_forall fun x hx ↦ ?_⟩
  have hxV : x ∉ tsupport V := fun hmem ↦ hx (Or.inl (Or.inl hmem))
  have hxG0 : x ∉ tsupport (G 0) := fun hmem ↦ hx (Or.inl (Or.inr hmem))
  have hxG1 : x ∉ tsupport (G 1) := fun hmem ↦ hx (Or.inr hmem)
  refine ⟨image_eq_zero_of_notMem_tsupport hxV, ?_⟩
  intro j
  fin_cases j
  · exact image_eq_zero_of_notMem_tsupport hxG0
  · exact image_eq_zero_of_notMem_tsupport hxG1

/-- Tangential reflection preserves homogeneous Dirichlet data.  This is
the induction step for the all-tangential word at every depth. -/
theorem BoundaryReflectionPackage.tangential_valueTrace_zero
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (word : DirectionWord n)
    (hparentCompact : HasCompactSupport (level.state word).value)
    (hparentTrace : valueTrace
      (HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
        (level.state word) hparentCompact) =ᵐ[volume]
      (0 : ℝ → ℝ)) :
    valueTrace (package.interiorApprox word 1) =ᵐ[volume]
      (0 : ℝ → ℝ) := by
  let base := HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
    (level.state word) hparentCompact
  let Q := toUpperGreenW22Data base
  let Qchi := HalfSpaceGreenCompactCutoff.of_compact Q package.cutoff
    package.cutoff_smooth package.cutoff_compact
  have htrace : valueTrace (package.interiorApprox word 1) =ᵐ[volume]
      Qchi.firstTrace 1 := by
    have H := HalfSpaceTraceLocality.trace_ae_eq_on_of_green
      ((toUpperGreenW22Data
        (package.interiorApprox word 1)).valueTrace_memLp)
      (Qchi.firstTrace_memLp 1)
      (fun φ hφ hφc ↦ by
        have hgreen := (toUpperGreenW22Data
          (package.interiorApprox word 1)).firstGreen 0 φ hφ hφc
        simpa only [ite_true] using hgreen)
      (fun φ hφ hφc ↦ by
        have hgreen := Qchi.secondGreen 1 0 φ hφ hφc
        simpa only [ite_true] using hgreen)
      isOpen_univ
      (by
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro _hxuniv
        have H := ofLocalUpperWeakFiniteJet_eq_on_upper
          (package.family.commonLocalJet word)
          package.cutoff package.cutoff_smooth package.cutoff_compact
            package.cutoff_support [1] (by norm_num) hx
        change (package.state word 1).value x =
          HalfSpaceGreenMultiplier.mulFirst package.cutoff
            (level.state word).value (level.state word).gradient 1 x
        unfold BoundaryReflectionPackage.state
        rw [H.1, localizedJet_boundaryJet_tangential])
      (by
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro _hxuniv
        have H := ofLocalUpperWeakFiniteJet_eq_on_upper
          (package.family.commonLocalJet word)
          package.cutoff package.cutoff_smooth package.cutoff_compact
            package.cutoff_support [1] (by norm_num) hx
        change (package.state word 1).gradient 0 x =
          HalfSpaceGreenMultiplier.mulSecond package.cutoff
            (level.state word).value (level.state word).gradient
              (level.state word).hessian 1 0 x
        unfold BoundaryReflectionPackage.state
        rw [H.2.1 0, localizedJet_boundaryJet_normal_tangential])
    exact H.mono fun t ht ↦ ht (mem_univ _)
  have htangent : Q.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) :=
    HalfSpaceGreenTangentialTrace.firstTrace_one_eq_zero_of_valueTrace_eq_zero
      Q hparentTrace
  have hQchi : Qchi.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [hparentTrace, htangent] with t hv ht
    change package.cutoff (boundaryPoint t) * Q.firstTrace 1 t +
      fderiv ℝ package.cutoff (boundaryPoint t) (coordinateAxis 1) *
        valueTrace base t = 0
    rw [ht, hv]
    simp
  exact htrace.trans hQchi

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

/-- The pure tangential depth-five child inherits the zero trace of the
pure tangential depth-four parent. -/
theorem RootData.DepthFourPackage.depthFiveTangential_valueTrace_zero
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z)) :
    valueTrace (package.interiorApprox
      (BoundaryFiniteJetFamily.tangentialWord 4) 1) =ᵐ[volume]
        (0 : ℝ → ℝ) := by
  let word := BoundaryFiniteJetFamily.tangentialWord 4
  have hcompact : HasCompactSupport
      ((transportedLevel (F.level e c z)).state word).value := by
    change HasCompactSupport
      (transportedState (F.state e c z 1 1 1 1)).value
    exact transportedState_value_hasCompactSupport
      (F.state e c z 1 1 1 1)
      (F.state_value_hasCompactSupport e c z 1 1 1 1)
  apply package.tangential_valueTrace_zero word hcompact
  have H := F.tangential_valueTrace_zero e c z
  unfold RootData.DepthFourPackage.interiorApprox at H
  change valueTrace
    (HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
      (transportedState (F.state e c z 1 1 1 1)) hcompact) =ᵐ[volume]
        (0 : ℝ → ℝ)
  convert H using 1

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.tangential_valueTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.tangential_valueTrace_zero

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveTangential_valueTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveTangential_valueTrace_zero

end AxiomCheck
