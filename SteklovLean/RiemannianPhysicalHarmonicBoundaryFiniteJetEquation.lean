module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetFamily
public import SteklovLean.VariableEllipticPlateauEquation

@[expose] public section

/-!
# Retained equations for the arbitrary boundary reflection successor

This is the equation half of the arbitrary `n → n+1` physical boundary
step. A parent level carrying exact local equations and first source
derivatives is reflected by `BoundaryReflectionPackage`; every child then
satisfies the complete differentiated equation on the common core. Weak
mixed-derivative uniqueness aligns the reflected Hessian row with the PDE
Hessian column, so no pointwise symmetry of representatives is assumed.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open WeakDeriv WeakLocalMultiplier WeakC1Tests
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation

set_option autoImplicit false

/-- Physical local equation together with the first weak source layer needed
to differentiate it once. This coordinate-plane interface deliberately does
not require a smooth extension of the coefficient through the seam. -/
structure BoundaryLocalEquationFirstJet
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (state : GlobalWeakH2State volume coordinateAxis)
    (U : Set CoordinatePlane) where
  source : CoordinatePlane → ℝ
  sourceDerivative : Fin 2 → CoordinatePlane → ℝ
  source_weak : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
    source (sourceDerivative q) (coordinateAxis q) U
  equation : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
    HasCompactSupport phi → tsupport phi ⊆ U →
    Integrable (fun x ↦ ∑ i,
      flux a state.gradient i x * fderiv ℝ phi x (coordinateAxis i)) volume ∧
    Integrable (fun x ↦ source x * phi x) volume ∧
    (∫ x, ∑ i, flux a state.gradient i x *
      fderiv ℝ phi x (coordinateAxis i)) =
      ∫ x, source x * phi x

/-- Exact local equation expected of a reflected successor of one parent.
The right-hand side is the full differentiated divergence source, including
all coefficient derivative terms. -/
def BoundarySuccessorEquation
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (parent child : GlobalWeakH2State volume coordinateAxis)
    {U : Set CoordinatePlane}
    (data : BoundaryLocalEquationFirstJet a parent U)
    (k : Fin 2) (core : Set CoordinatePlane) : Prop :=
  let source := differentiatedSource coordinateAxis (coordinateAxis k) a
    parent.gradient parent.hessian (data.sourceDerivative k)
  ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi → HasCompactSupport phi →
    tsupport phi ⊆ core →
    Integrable (fun x ↦ ∑ i,
      flux a child.gradient i x * fderiv ℝ phi x (coordinateAxis i)) volume ∧
    Integrable (fun x ↦ source x * phi x) volume ∧
    (∫ x, ∑ i, flux a child.gradient i x *
      fderiv ℝ phi x (coordinateAxis i)) =
      ∫ x, source x * phi x

/-- A simultaneous physical reflection preserves the exact differentiated
equation for every parent word and both new directions. -/
theorem BoundaryReflectionPackage.successorEquation
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {U : Set CoordinatePlane}
    (parents : ∀ word : DirectionWord n,
      BoundaryLocalEquationFirstJet a (level.state word) U)
    (hcoreU : package.core ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) package.core)
    (word : DirectionWord n) (k : Fin 2) :
    BoundarySuccessorEquation a (level.state word) (package.state word k)
      (parents word) k package.core := by
  let parent := level.state word
  let child := package.state word k
  let pdata := parents word
  let rho := pdata.source
  let R := pdata.sourceDerivative k
  let source := differentiatedSource coordinateAxis (coordinateAxis k) a
    parent.gradient parent.hessian R
  have hparent (j i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (parent.gradient j) (parent.hessian j i) (coordinateAxis i)
      package.core :=
    (parent.second j i).toOnLocallyL2
      (parent.gradient_memLp j) (parent.hessian_memLp j i)
  have hrho : HasWeakLineDerivAtOnLocallyL2 volume rho R
      (coordinateAxis k) package.core :=
    (pdata.source_weak k).restrict hcoreU
  have horig : ∀ psi : CoordinatePlane → ℝ, ContDiff ℝ ∞ psi →
      HasCompactSupport psi → tsupport psi ⊆ package.core →
      (∑ i : Fin 2, ∫ x, fderiv ℝ psi x (coordinateAxis i) *
        flux a parent.gradient i x) = ∫ x, psi x * rho x := by
    intro psi hpsi hpsic hpsiCore
    have he := pdata.equation psi (hpsi.of_le (by norm_num)) hpsic
      (hpsiCore.trans hcoreU)
    have hflux (i : Fin 2) : MemLp (flux a parent.gradient i) 2
        (volume.restrict (tsupport psi)) := by
      have hmul (j : Fin 2) :=
        memLp_mul_continuousOn_restrict_compact
          ((parent.gradient_memLp j).restrict (tsupport psi)) hpsic
            (((ha i j).continuousOn).mono hpsiCore)
      have hs := (hmul 0).add (hmul 1)
      convert hs using 1
      ext x
      simp only [flux, Fin.sum_univ_two, Pi.add_apply]
    have hterm (i : Fin 2) : Integrable
        (fun x ↦ flux a parent.gradient i x *
          fderiv ℝ psi x (coordinateAxis i)) volume :=
      integrable_mul_fderiv_test (coordinateAxis i) (hflux i)
        (hpsi.of_le (by norm_num)) hpsic Subset.rfl
    calc
      _ = ∑ i : Fin 2, ∫ x, flux a parent.gradient i x *
          fderiv ℝ psi x (coordinateAxis i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ mul_comm _ _
      _ = ∫ x, ∑ i : Fin 2, flux a parent.gradient i x *
          fderiv ℝ psi x (coordinateAxis i) := by
        rw [integral_finsetSum Finset.univ (fun i _ ↦ hterm i)]
      _ = ∫ x, rho x * psi x := he.2.2
      _ = ∫ x, psi x * rho x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ mul_comm _ _
  have hlocal := equationOnLocallyL2_smooth package.core_open
    coordinateAxis k a parent.gradient parent.hessian rho R
      ha hparent hrho horig
  have hmixed (j : Fin 2) : parent.hessian k j =ᵐ[volume]
      parent.hessian j k :=
    (parent.second k j).unique
      (mixedDerivative coordinateAxis parent.gradient parent.hessian
        parent.first parent.second k j)
      ((parent.hessian_memLp k j).locallyIntegrable (by norm_num))
      ((parent.hessian_memLp j k).locallyIntegrable (by norm_num))
  have hchild : ∀ᵐ x ∂volume, x ∈ package.core → ∀ j,
      child.gradient j x = parent.hessian j k x := by
    filter_upwards [hmixed 0, hmixed 1] with x hx0 hx1
    intro hx j
    change (package.state word k).gradient j x =
      (level.state word).hessian j k x
    rw [package.state_gradient word k j hx]
    fin_cases j
    · exact hx0
    · exact hx1
  have htransfer :=
    VariableEllipticPlateauEquation.equation_on_of_aeEqOn_locallyL2_contDiff_one
      package.core_open coordinateAxis a
      (fun j ↦ parent.hessian j k) child.gradient source
      (fun i j ↦ (ha i j).continuousOn)
      child.gradient_memLp hlocal.1 hchild hlocal.2
  intro phi hphi hphic hphiCore
  exact htransfer phi (hphi.of_le (by norm_num)) hphic hphiCore

/-- Word-indexed form covering the complete successor level at once. -/
theorem BoundaryReflectionPackage.successorEquationFamily
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {U : Set CoordinatePlane}
    (parents : ∀ word : DirectionWord n,
      BoundaryLocalEquationFirstJet a (level.state word) U)
    (hcoreU : package.core ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) package.core) :
    ∀ child : DirectionWord (n + 1),
      BoundarySuccessorEquation a
        (level.state (DirectionWord.tail child))
        (package.level.state child)
        (parents (DirectionWord.tail child))
        (DirectionWord.head child) package.core := by
  intro child
  simpa [BoundaryReflectionPackage.level] using
    package.successorEquation a parents hcoreU ha
      (DirectionWord.tail child) (DirectionWord.head child)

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

/-- Read the already proved depth-four equation and first source derivative
as the generic coordinate-plane input of the arbitrary successor theorem. -/
def RootData.DepthFourPackage.localEquationFirstJet
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (word : DirectionWord 4) :
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    BoundaryLocalEquationFirstJet A
      ((transportedLevel (F.level e c z)).state word) F.core := by
  let parent : Fin 2 := DirectionWord.head (DirectionWord.tail
    (DirectionWord.tail (DirectionWord.tail word)))
  let k : Fin 2 := DirectionWord.head
    (DirectionWord.tail (DirectionWord.tail word))
  let next : Fin 2 := DirectionWord.head (DirectionWord.tail word)
  let last : Fin 2 := DirectionWord.head word
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  exact
    { source := D.depthFourSource e c z parent k next last
      sourceDerivative :=
        F.physicalSourceExpressionDerivative e c z parent k next last
      source_weak := fun q ↦
        F.depthFourSource_weak_physicalExpression
          e c z parent k next last q
      equation := by
        intro phi hphi hphic hphiCore
        simpa [A, transportedLevel, RootData.DepthFourPackage.level,
          parent, k, next, last] using
          F.equation e c z parent k next last phi hphi hphic hphiCore }

/-- The arbitrary successor theorem applied to the completed depth-four
physical level: one package contains all thirty-two depth-five states and
their exact once-more differentiated equations. -/
theorem RootData.DepthFourPackage.exists_depthFiveReflectionPackageAndEquations
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    Nonempty { package : { package : BoundaryReflectionPackage 4
        (transportedLevel (F.level e c z)) (T z) //
        package.core ⊆ F.core } //
      ∀ word : DirectionWord 4, ∀ k : Fin 2,
        BoundarySuccessorEquation A
          ((transportedLevel (F.level e c z)).state word)
          (package.1.state word k)
          (F.localEquationFirstJet e c z word) k package.1.core } := by
  dsimp only
  obtain ⟨package, hcore⟩ :=
    F.exists_depthFiveReflectionPackageWithCore e c z
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  have hA (i j : Fin 2) : ContDiffOn ℝ 2 (A i j) package.core := by
    exact ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).mono
      (fun x hx ↦ HalfSpaceWithinApprox.open_upper_subset
        (data.core_upper (P.commonCore_parent e c z
          (D.core_parent (F.core_parent (hcore hx))))))
  refine ⟨⟨⟨package, hcore⟩, ?_⟩⟩
  intro word k
  exact package.successorEquation A
    (fun parentWord ↦ F.localEquationFirstJet e c z parentWord)
      hcore hA word k

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.successorEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.successorEquation

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.successorEquationFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.successorEquationFamily

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthFiveReflectionPackageAndEquations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthFiveReflectionPackageAndEquations

end AxiomCheck
