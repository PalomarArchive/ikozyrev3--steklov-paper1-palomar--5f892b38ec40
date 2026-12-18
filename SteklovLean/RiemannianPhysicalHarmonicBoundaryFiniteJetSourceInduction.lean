module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetH3
public import SteklovLean.VariableEllipticWeakJetLevelAssembly

@[expose] public section

/-!
# Arbitrary finite source jets for the physical boundary recursion

The depth-five retained equation is re-expressed in the general
`LocalEquationFirstJet` interface.  This records its source provenance in the
absolute root jet and makes the arbitrary-depth finite-source-jet theorem
available without extending the physical metric coefficient across the seam.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpacePairNormalGainTransport HalfSpaceUpperGreenRetainedEquation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinApprox
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticSourceExpression WeakSmoothLinearExpression

set_option autoImplicit false
set_option linter.unusedSectionVars false

private theorem globalWeakH2State_ext
    {state₁ state₂ : GlobalWeakH2State volume coordinateAxis}
    (hvalue : state₁.value = state₂.value)
    (hgradient : state₁.gradient = state₂.gradient)
    (hhessian : state₁.hessian = state₂.hessian) : state₁ = state₂ := by
  cases state₁
  cases state₂
  simp_all

/-- Pulling an arrow-coordinate weak state to pair coordinates and then
transporting it back changes no representative. -/
@[simp] theorem transportedState_pairState
    (state : GlobalWeakH2State volume coordinateAxis) :
    transportedState (pairState state) = state := by
  apply globalWeakH2State_ext
  · funext x
    simp [transportedState, pairState, Function.comp_apply]
  · funext i x
    simp [transportedState, pairState, Function.comp_apply]
  · funext i j x
    simp [transportedState, pairState, Function.comp_apply]

/-- The pair-coordinate successor underlying a physical reflection transports
back to the physical successor level itself. -/
theorem BoundaryReflectionPackage.transported_pairSuccessorLevel_eq_level
    {n : ℕ} {pairLevel : Level volume (Basis.finTwoProd ℝ) n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n
      (transportedLevel pairLevel) center) :
    transportedLevel package.pairSuccessorLevel = package.level := by
  apply Level.ext
  funext child
  simp [transportedLevel, BoundaryReflectionPackage.pairSuccessorLevel,
    BoundaryReflectionPackage.level]

/-- Transport a reflection package across an equality of its parent level. -/
def BoundaryReflectionPackage.relevel
    {n : ℕ} {level₁ level₂ : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level₁ center)
    (hlevel : level₁ = level₂) :
    BoundaryReflectionPackage n level₂ center := by
  subst level₂
  exact package

@[simp] theorem BoundaryReflectionPackage.relevel_core
    {n : ℕ} {level₁ level₂ : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level₁ center)
    (hlevel : level₁ = level₂) :
    (package.relevel hlevel).core = package.core := by
  subst level₂
  rfl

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

/-- A physical boundary equation together with the absolute finite jets that
represent its recursive source and its retained first derivative. -/
structure BoundaryExpressionLocalEquationFirstJet
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (state : GlobalWeakH2State volume coordinateAxis)
    (U : Set CoordinatePlane)
    extends BoundaryLocalEquationFirstJet a state U where
  loadJet : List (Fin 2) → CoordinatePlane → ℝ
  gradientJet : Fin 2 → List (Fin 2) → CoordinatePlane → ℝ
  directions : List (Fin 2)
  source_eqOn : Set.EqOn
    (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
      (equationSource coordinateAxis a directions)) source U
  sourceDerivative_eq : ∀ q, sourceDerivative q =
    SmoothLinearExpr.eval (atomValue loadJet gradientJet)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next q) (coordinateAxis q)
        (equationSource coordinateAxis a directions))

namespace BoundaryExpressionLocalEquationFirstJet

/-- Restrict a retained physical equation and all of its absolute source
provenance to a smaller open core. -/
def restrict
    {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {state : GlobalWeakH2State volume coordinateAxis}
    {U V : Set CoordinatePlane}
    (data : BoundaryExpressionLocalEquationFirstJet a state U)
    (hVU : V ⊆ U) : BoundaryExpressionLocalEquationFirstJet a state V where
  source := data.source
  sourceDerivative := data.sourceDerivative
  source_weak := fun q ↦ (data.source_weak q).restrict hVU
  equation := by
    intro phi hphi hphic hphiV
    exact data.equation phi hphi hphic (hphiV.trans hVU)
  loadJet := data.loadJet
  gradientJet := data.gradientJet
  directions := data.directions
  source_eqOn := data.source_eqOn.mono hVU
  sourceDerivative_eq := data.sourceDerivative_eq

/-- Finite newest-first source jet evaluated in a candidate absolute atom
jet; its zero slot is the source from the retained physical equation. -/
def finiteSourceJetUsing
    {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {state : GlobalWeakH2State volume coordinateAxis}
    {U : Set CoordinatePlane}
    (data : BoundaryExpressionLocalEquationFirstJet a state U)
    (loadJet : List (Fin 2) → CoordinatePlane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → CoordinatePlane → ℝ) :
    List (Fin 2) → CoordinatePlane → ℝ
  | [] => data.source
  | directions@(_ :: _) =>
      SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.iteratedDirectionalDerivative SourceAtom.next
          coordinateAxis directions.reverse
          (equationSource coordinateAxis a data.directions))

/-- Arbitrary finite weak graph of the physical source jet under coefficient
smoothness only on the genuine open boundary core. -/
theorem finiteSourceJetUsing_weak
    {m : ℕ} {U : Set CoordinatePlane}
    {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {state : GlobalWeakH2State volume coordinateAxis}
    (data : BoundaryExpressionLocalEquationFirstJet a state U)
    (hU : IsOpen U) (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (loadJet : List (Fin 2) → CoordinatePlane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → CoordinatePlane → ℝ)
    (hload : ∀ q atomDirections,
      atomDirections.length ≤ data.directions.length + m →
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (loadJet atomDirections) (loadJet (q :: atomDirections))
        (coordinateAxis q) U)
    (hgradient : ∀ q j atomDirections,
      atomDirections.length ≤ data.directions.length + m →
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (gradientJet j atomDirections)
        (gradientJet j (q :: atomDirections)) (coordinateAxis q) U)
    (hload_eq : ∀ atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (loadJet atomDirections) (data.loadJet atomDirections) U)
    (hgradient_eq : ∀ j atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (gradientJet j atomDirections)
        (data.gradientJet j atomDirections) U) :
    ∀ q atomDirections, atomDirections.length ≤ m →
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (data.finiteSourceJetUsing loadJet gradientJet atomDirections)
        (data.finiteSourceJetUsing loadJet gradientJet
          (q :: atomDirections)) (coordinateAxis q) U := by
  intro q atomDirections hlength
  cases atomDirections with
  | nil =>
      have horder := atomsSatisfy_iterated_equationSource_order
        coordinateAxis a data.directions [q]
      have heval : Set.EqOn
          (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
            (SmoothLinearExpr.directionalDerivative
              (SourceAtom.next q) (coordinateAxis q)
              (equationSource coordinateAxis a data.directions)))
          (SmoothLinearExpr.eval
            (atomValue data.loadJet data.gradientJet)
            (SmoothLinearExpr.directionalDerivative
              (SourceAtom.next q) (coordinateAxis q)
              (equationSource coordinateAxis a data.directions))) U := by
        apply SmoothLinearExpr.eval_eqOn_of_atomsSatisfy
        simpa [SmoothLinearExpr.iteratedDirectionalDerivative] using
          horder.mono (by
            intro atom hatom
            cases atom with
            | load directions =>
                exact hload_eq directions (by
                  simpa [SourceAtom.order] using hatom)
            | gradient j directions =>
                exact hgradient_eq j directions (by
                  simpa [SourceAtom.order] using hatom))
      refine (data.source_weak q).congr_on (fun _ _ ↦ rfl) ?_
      intro x hx
      change data.sourceDerivative q x =
        SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (SmoothLinearExpr.directionalDerivative
            (SourceAtom.next q) (coordinateAxis q)
            (equationSource coordinateAxis a data.directions)) x
      rw [heval hx]
      exact congrFun (data.sourceDerivative_eq q) x
  | cons k tail =>
      let currentDirections := k :: tail
      let expression := SmoothLinearExpr.iteratedDirectionalDerivative
        SourceAtom.next coordinateAxis currentDirections.reverse
          (equationSource coordinateAxis a data.directions)
      have horder : SmoothLinearExpr.AtomsSatisfy
          (fun atom ↦ atom.order ≤
            data.directions.length + currentDirections.length) expression := by
        simpa [expression, currentDirections] using
          (atomsSatisfy_iterated_equationSource_order coordinateAxis a
            data.directions currentDirections.reverse)
      have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
          (atomValue loadJet gradientJet) (SourceAtom.next q)
          (coordinateAxis q) expression := by
        apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
        exact horder.mono (by
          intro atom hatom
          have hbound : atom.order ≤ data.directions.length + m :=
            hatom.trans (Nat.add_le_add_left hlength _)
          cases atom with
          | load directions => exact hload q directions hbound
          | gradient j directions => exact hgradient q j directions hbound)
      have hstep :=
        SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms_on
          hU (atomValue loadJet gradientJet) (SourceAtom.next q)
          (coordinateAxis q) expression hatoms
          (SmoothLinearExpr.coefficientsContDiffOn_iteratedDirectionalDerivative
            hU (coefficientsContDiffOn_equationSource hU coordinateAxis a
              has data.directions)
            SourceAtom.next coordinateAxis currentDirections.reverse)
      simpa only [finiteSourceJetUsing, currentDirections, expression,
        List.reverse_cons,
        SmoothLinearExpr.iteratedDirectionalDerivative_append,
        SmoothLinearExpr.iteratedDirectionalDerivative] using hstep

/-- The singleton slot of a candidate finite source jet agrees on the core
with the retained first source derivative whenever the source-relevant
absolute atom slots agree through one further order. -/
theorem finiteSourceJetUsing_singleton_eqOn_sourceDerivative
    {U : Set CoordinatePlane}
    {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {state : GlobalWeakH2State volume coordinateAxis}
    (data : BoundaryExpressionLocalEquationFirstJet a state U)
    (loadJet : List (Fin 2) → CoordinatePlane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → CoordinatePlane → ℝ)
    (hload_eq : ∀ atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (loadJet atomDirections) (data.loadJet atomDirections) U)
    (hgradient_eq : ∀ j atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (gradientJet j atomDirections)
        (data.gradientJet j atomDirections) U)
    (q : Fin 2) : Set.EqOn
      (data.finiteSourceJetUsing loadJet gradientJet [q])
      (data.sourceDerivative q) U := by
  have horder := atomsSatisfy_iterated_equationSource_order
    coordinateAxis a data.directions [q]
  have heval : Set.EqOn
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next q) (coordinateAxis q)
          (equationSource coordinateAxis a data.directions)))
      (SmoothLinearExpr.eval (atomValue data.loadJet data.gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next q) (coordinateAxis q)
          (equationSource coordinateAxis a data.directions))) U := by
    apply SmoothLinearExpr.eval_eqOn_of_atomsSatisfy
    simpa [SmoothLinearExpr.iteratedDirectionalDerivative] using
      horder.mono (by
        intro atom hatom
        cases atom with
        | load directions =>
            exact hload_eq directions (by
              simpa [SourceAtom.order] using hatom)
        | gradient j directions =>
            exact hgradient_eq j directions (by
              simpa [SourceAtom.order] using hatom))
  intro x hx
  calc
    data.finiteSourceJetUsing loadJet gradientJet [q] x =
        SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (SmoothLinearExpr.directionalDerivative
            (SourceAtom.next q) (coordinateAxis q)
            (equationSource coordinateAxis a data.directions)) x := by
      simp [finiteSourceJetUsing,
        SmoothLinearExpr.iteratedDirectionalDerivative]
    _ = SmoothLinearExpr.eval (atomValue data.loadJet data.gradientJet)
          (SmoothLinearExpr.directionalDerivative
            (SourceAtom.next q) (coordinateAxis q)
            (equationSource coordinateAxis a data.directions)) x := heval hx
    _ = data.sourceDerivative q x :=
      congrFun (data.sourceDerivative_eq q).symm x

end BoundaryExpressionLocalEquationFirstJet

-- Use the byte-identical word5 now exposed by FiniteJetH3.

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
  exact ⟨a, b, c, d, k, by apply Subtype.ext; rfl⟩

/-- Word-indexed evaluation of the physical recursive source. -/
def RootData.DepthFourPackage.depthFiveWordSourceExpression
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
    (hcore : package.core ⊆ F.core) (word : DirectionWord 5) :
    CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
      j directions ∘ pairToArrow.symm
  SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
    (equationSource coordinateAxis A word.1)

/-- First formal derivative of the word-indexed recursive source. -/
def RootData.DepthFourPackage.depthFiveWordSourceDerivative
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
    (q : Fin 2) : CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
      j directions ∘ pairToArrow.symm
  SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
    (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
      (coordinateAxis q) (equationSource coordinateAxis A word.1))

theorem RootData.DepthFourPackage.depthFiveWordSourceExpression_memLp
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
    (hcore : package.core ⊆ F.core) (word : DirectionWord 5) :
    MemLp (F.depthFiveWordSourceExpression e c z package hcore word) 2
      (volume.restrict upperHalfPlane) := by
  obtain ⟨a, b, c₁, d, k, rfl⟩ := DirectionWord.exists_eq_word5 word
  simpa [RootData.DepthFourPackage.depthFiveWordSourceExpression,
    RootData.DepthFourPackage.depthFivePhysicalSourceExpression, word5] using
    F.depthFivePhysicalSourceExpression_memLp e c z package hcore k d c₁ b a

theorem RootData.DepthFourPackage.depthFiveWordSourceDerivative_memLp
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
    (hcore : package.core ⊆ F.core) (word : DirectionWord 5) (q : Fin 2) :
    MemLp (F.depthFiveWordSourceDerivative e c z package hcore word q) 2
      (volume.restrict upperHalfPlane) := by
  obtain ⟨a, b, c₁, d, k, rfl⟩ := DirectionWord.exists_eq_word5 word
  simpa [RootData.DepthFourPackage.depthFiveWordSourceDerivative,
    RootData.DepthFourPackage.depthFivePhysicalSourceExpressionDerivative,
    word5] using
    F.depthFivePhysicalSourceExpressionDerivative_memLp
      e c z package hcore k d c₁ b a q

theorem RootData.DepthFourPackage.depthFiveWordSource_weak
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
    (hcore : package.core ⊆ F.core) (word : DirectionWord 5) (q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F.depthFiveWordSourceExpression e c z package hcore word)
      (F.depthFiveWordSourceDerivative e c z package hcore word q)
      (coordinateAxis q) package.core := by
  obtain ⟨a, b, c₁, d, k, rfl⟩ := DirectionWord.exists_eq_word5 word
  simpa [RootData.DepthFourPackage.depthFiveWordSourceExpression,
    RootData.DepthFourPackage.depthFiveWordSourceDerivative,
    RootData.DepthFourPackage.depthFivePhysicalSourceExpression,
    RootData.DepthFourPackage.depthFivePhysicalSourceExpressionDerivative,
    word5] using
      F.depthFivePhysicalSourceExpression_weak
        e c z package hcore k d c₁ b a q

theorem RootData.DepthFourPackage.depthFiveWordSource_ae_eq_literal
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
    (hcore : package.core ⊆ F.core) (word : DirectionWord 5) :
    ∀ᵐ x ∂volume, x ∈ package.core →
      F.depthFiveWordSourceExpression e c z package hcore word x =
        F.depthFiveSourceFamily e c z (DepthFiveDirections.ofWord word) x := by
  obtain ⟨a, b, c₁, d, k, rfl⟩ := DirectionWord.exists_eq_word5 word
  simpa [RootData.DepthFourPackage.depthFiveWordSourceExpression,
    RootData.DepthFourPackage.depthFivePhysicalSourceExpression,
    RootData.DepthFourPackage.depthFiveSourceFamily,
    RootData.DepthFourPackage.depthFiveSource,
    DepthFiveDirections.ofWord, DirectionWord.head, DirectionWord.tail,
    word5] using
      F.depthFivePhysicalSourceExpression_ae_eq_source
        e c z package hcore k d c₁ b a

/-- The retained depth-five equation with its source represented by the
absolute root jet. -/
theorem RootData.DepthFourPackage.depthFiveWordSourceEquation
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
    (hcore : package.core ⊆ F.core) (word : DirectionWord 5) :
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ package.core →
      Integrable (fun x ↦ ∑ i,
        VariableEllipticWeakDivergence.flux A
          (package.level.state word).gradient i x *
            fderiv ℝ φ x (coordinateAxis i)) volume ∧
      Integrable (fun x ↦
        F.depthFiveWordSourceExpression e c z package hcore word x * φ x)
        volume ∧
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux A
          (package.level.state word).gradient i x *
            fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, F.depthFiveWordSourceExpression e c z package hcore word x * φ x := by
  dsimp only
  intro φ hφ hφc hφcore
  let pdata := F.depthFiveLocalEquationFirstJet e c z package hcore word
  have H := pdata.equation φ hφ hφc hφcore
  have hae := F.depthFiveWordSource_ae_eq_literal e c z package hcore word
  have hprod : (fun x ↦ pdata.source x * φ x) =ᵐ[volume]
      (fun x ↦ F.depthFiveWordSourceExpression e c z package hcore word x * φ x) := by
    filter_upwards [hae] with x hx
    by_cases hxc : x ∈ package.core
    · rw [hx hxc]
      rfl
    · have hxt : x ∉ tsupport φ := fun h ↦ hxc (hφcore h)
      have hz : φ x = 0 := by
        by_contra hn
        exact hxt ((subset_tsupport φ) hn)
      simp [hz]
  refine ⟨H.1, H.2.1.congr hprod, ?_⟩
  exact H.2.2.trans (integral_congr_ae hprod)

/-- Any chosen depth-six physical successor extends the genuine absolute
root-gradient tower through order six. -/
def RootData.DepthFourPackage.depthSixRootGradientLevelData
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) :
    FiniteGradientLevelData 6 (Basis.finTwoProd ℝ) data.state
      (pairToArrow.symm '' next.core) := by
  have hparent : transportedLevel package.pairSuccessorLevel =
      package.level := package.transported_pairSuccessorLevel_eq_level
  let next' := next.relevel hparent.symm
  have hnextCore' : next'.core ⊆ package.core := by
    simpa [next'] using hnextCore
  have H := next'.succRootGradientLevelData
    (F.depthFiveRootGradientLevelData e c z package hcore) rfl hnextCore'
  have hdomain : pairToArrow.symm '' next'.core =
      pairToArrow.symm '' next.core := by
    rw [BoundaryReflectionPackage.relevel_core]
  exact H.redomain hdomain

/-- The depth-six extension preserves all absolute gradient slots used by a
single derivative of a depth-five source expression. -/
theorem RootData.DepthFourPackage.depthSixRootGradientJet_eq_depthFive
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 6) :
    (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
        j directions =
      (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
        j directions := by
  simp only [RootData.DepthFourPackage.depthSixRootGradientLevelData,
    FiniteGradientLevelData.redomain_jet]
  apply BoundaryReflectionPackage.succRootGradientLevelData_jet_eq
  exact hlength

/-- The length-six absolute slot of the depth-five root tower reads the
physical Hessian of its depth-five state. -/
theorem RootData.DepthFourPackage.depthFivePhysicalRootGradientJet_hessian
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
    (j i : Fin 2) (x : CoordinatePlane) :
    (package.level.state word).hessian j i x =
      (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
        j (i :: word.1) (pairToArrow.symm x) := by
  have H :=
    (F.depthFiveRootGradientLevelData e c z package hcore).top_hessian_eq
      j i word.1 word.2
  have hword : (⟨word.1, word.2⟩ : DirectionWord 5) = word := by
    apply Subtype.ext
    rfl
  symm
  calc
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
          j (i :: word.1) (pairToArrow.symm x) =
        ((F.depthFiveRootGradientLevelData e c z package hcore).level.state
          ⟨word.1, word.2⟩).hessian j i (pairToArrow.symm x) :=
      congrFun H (pairToArrow.symm x)
    _ = (package.level.state word).hessian j i x := by
      unfold RootData.DepthFourPackage.depthFiveRootGradientLevelData
      unfold BoundaryReflectionPackage.succRootGradientLevelData
      simp [BoundaryReflectionPackage.pairSuccessorLevel,
        BoundaryReflectionPackage.level, pairState, Function.comp_apply,
        hword]
      rfl

/-- The chosen depth-six root tower preserves the physical Hessian reading
of every depth-five parent. -/
theorem RootData.DepthFourPackage.depthSixPhysicalRootGradientJet_parent_hessian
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (word : DirectionWord 5)
    (j i : Fin 2) (x : CoordinatePlane) :
    (package.level.state word).hessian j i x =
      (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
        j (i :: word.1) (pairToArrow.symm x) := by
  rw [F.depthFivePhysicalRootGradientJet_hessian e c z package hcore
    word j i x]
  exact congrFun
    (F.depthSixRootGradientJet_eq_depthFive e c z package hcore
      next hnextCore j (i :: word.1) (by simp [word.2])).symm
    (pairToArrow.symm x)

/-- On the nested depth-six core, the preserved length-five slot still reads
the physical gradient of its depth-five parent. -/
theorem RootData.DepthFourPackage.depthSixPhysicalRootGradientJet_parent_ae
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (word : DirectionWord 5)
    (j : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ next.core →
      (package.level.state word).gradient j x =
        (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
          j word.1 (pairToArrow.symm x) := by
  have H := F.depthFivePhysicalRootGradientJet_top_ae
    e c z package hcore word j
  filter_upwards [H] with x hx
  intro hxnext
  calc
    (package.level.state word).gradient j x =
        (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
          j word.1 (pairToArrow.symm x) := hx (hnextCore hxnext)
    _ = (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
          j word.1 (pairToArrow.symm x) := congrFun
      (F.depthSixRootGradientJet_eq_depthFive e c z package hcore
        next hnextCore j word.1 (by simp [word.2])).symm
      (pairToArrow.symm x)

/-- Every edge of the depth-six absolute root jet transports back to the
physical depth-six core. -/
theorem RootData.DepthFourPackage.depthSixPhysicalRootGradientJet_weak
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (j q : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ 6) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
        j directions ∘ pairToArrow.symm)
      ((F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
        j (q :: directions) ∘ pairToArrow.symm)
      (coordinateAxis q) next.core := by
  have Hpair :=
    (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.weak
      q j directions hlength
  have Harrow := LinearWeakHarmonicTransport.weak_graph volume volume
    pairToArrow Hpair
  simpa only [pairToArrow_finTwoProd,
    ContinuousLinearEquiv.image_symm_image] using Harrow

/-- Recursive source of a depth-six physical state, evaluated in the genuine
depth-six absolute root-gradient jet. -/
def RootData.DepthFourPackage.depthSixWordSourceExpression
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (word : DirectionWord 6) :
    CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
      j directions ∘ pairToArrow.symm
  SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
    (equationSource coordinateAxis A word.1)

/-- First formal derivative of the depth-six recursive source. -/
def RootData.DepthFourPackage.depthSixWordSourceDerivative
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (word : DirectionWord 6)
    (q : Fin 2) : CoordinatePlane → ℝ :=
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
      j directions ∘ pairToArrow.symm
  SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
    (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
      (coordinateAxis q) (equationSource coordinateAxis A word.1))

/-- The depth-six recursive source has its genuine first weak derivative on
the nested depth-six core. -/
theorem RootData.DepthFourPackage.depthSixWordSource_weak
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (word : DirectionWord 6)
    (q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (F.depthSixWordSourceExpression e c z package hcore next hnextCore word)
      (F.depthSixWordSourceDerivative e c z package hcore next hnextCore word q)
      (coordinateAxis q) next.core := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let rootJet := fun j directions ↦
    (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
      j directions ∘ pairToArrow.symm
  have hA (i j : Fin 2) : ContDiffOn ℝ ∞ (A i j) next.core :=
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).mono (fun x hx ↦
      HalfSpaceWithinApprox.open_upper_subset (next.core_upper hx))
  have horder := atomsSatisfy_equationSource_order coordinateAxis A word.1
  have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume next.core
      (atomValue (fun _ _ ↦ 0) rootJet) (SourceAtom.next q)
      (coordinateAxis q) (equationSource coordinateAxis A word.1) := by
    apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
    exact horder.mono (by
      intro atom hatom
      cases atom with
      | load directions =>
          exact ⟨(WeakDeriv.hasWeakLineDerivAt_const (μ := volume) 0
              (coordinateAxis q)).toOn,
            fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
      | gradient j directions =>
          exact F.depthSixPhysicalRootGradientJet_weak e c z package hcore
            next hnextCore j q directions (by
              simpa [SourceAtom.order, word.2] using hatom))
  have H :=
    SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms_on
      next.core_open (atomValue (fun _ _ ↦ 0) rootJet)
      (SourceAtom.next q) (coordinateAxis q)
      (equationSource coordinateAxis A word.1) hatoms
      (coefficientsContDiffOn_equationSource next.core_open coordinateAxis A
        hA word.1)
  simpa [RootData.DepthFourPackage.depthSixWordSourceExpression,
    RootData.DepthFourPackage.depthSixWordSourceDerivative, A, rootJet] using H

/-- Depth-five physical data in the arbitrary finite-source-jet interface. -/
def RootData.DepthFourPackage.depthFiveExpressionLocalEquationFirstJet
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
    (hcore : package.core ⊆ F.core) (word : DirectionWord 5) :
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    BoundaryExpressionLocalEquationFirstJet A
      (package.level.state word) package.core := by
  dsimp only
  let rootJet := fun j directions ↦
    (F.depthFiveRootGradientLevelData e c z package hcore).jetData.jet
      j directions ∘ pairToArrow.symm
  exact
    { source := F.depthFiveWordSourceExpression e c z package hcore word
      sourceDerivative :=
        F.depthFiveWordSourceDerivative e c z package hcore word
      source_weak := F.depthFiveWordSource_weak e c z package hcore word
      equation := F.depthFiveWordSourceEquation e c z package hcore word
      loadJet := fun _ _ ↦ 0
      gradientJet := rootJet
      directions := word.1
      source_eqOn := fun _ _ ↦ rfl
      sourceDerivative_eq := fun _ ↦ rfl }

/-- The source jet obtained by differentiating a retained depth-five
equation inside a chosen depth-six absolute root-gradient tower. -/
def RootData.DepthFourPackage.depthFiveOneStepSourceJet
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (word : DirectionWord 5) :
    List (Fin 2) → CoordinatePlane → ℝ :=
  let equationData :=
    (F.depthFiveExpressionLocalEquationFirstJet e c z package hcore word).restrict
      hnextCore
  let rootJet := fun j directions ↦
    (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
      j directions ∘ pairToArrow.symm
  equationData.finiteSourceJetUsing (fun _ _ ↦ 0) rootJet

/-- The chosen depth-six successor supplies the complete weak graph of the
first new source layer for every depth-five word. -/
theorem RootData.DepthFourPackage.depthFiveOneStepSourceJet_weak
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (word : DirectionWord 5) :
    ∀ q directions, directions.length ≤ 1 →
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (F.depthFiveOneStepSourceJet e c z package hcore next hnextCore
          word directions)
        (F.depthFiveOneStepSourceJet e c z package hcore next hnextCore
          word (q :: directions))
        (coordinateAxis q) next.core := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let equationData :=
    (F.depthFiveExpressionLocalEquationFirstJet e c z package hcore word).restrict
      hnextCore
  let rootJet := fun j directions ↦
    (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
      j directions ∘ pairToArrow.symm
  have hA (i j : Fin 2) : ContDiffOn ℝ ∞ (A i j) next.core :=
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).mono (fun x hx ↦
      HalfSpaceWithinApprox.open_upper_subset (next.core_upper hx))
  let zeroLocal (q : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (0 : CoordinatePlane → ℝ) (0 : CoordinatePlane → ℝ)
        (coordinateAxis q) next.core :=
    ⟨(WeakDeriv.hasWeakLineDerivAt_const (μ := volume) 0
        (coordinateAxis q)).toOn,
      fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
  have H := equationData.finiteSourceJetUsing_weak (m := 1)
    next.core_open hA (fun _ _ ↦ 0) rootJet
    (fun q _ _ ↦ zeroLocal q)
    (fun q j atomDirections hlength ↦
      F.depthSixPhysicalRootGradientJet_weak e c z package hcore
        next hnextCore j q atomDirections (by
          change atomDirections.length ≤ word.1.length + 1 at hlength
          simpa [word.2] using hlength))
    (fun _ _ _ _ ↦ rfl)
    (fun j atomDirections hlength x _hx ↦ by
      change atomDirections.length ≤ word.1.length + 1 at hlength
      exact congrFun
        (F.depthSixRootGradientJet_eq_depthFive e c z package hcore
          next hnextCore j atomDirections (by simpa [word.2] using hlength))
        (pairToArrow.symm x))
  simpa [RootData.DepthFourPackage.depthFiveOneStepSourceJet,
    equationData, rootJet] using H

/-- The singleton source-jet slot is the retained first derivative of the
depth-five source on the nested depth-six core. -/
theorem RootData.DepthFourPackage.depthFiveOneStepSourceJet_singleton_eqOn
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (word : DirectionWord 5)
    (q : Fin 2) : Set.EqOn
      (F.depthFiveOneStepSourceJet e c z package hcore next hnextCore
        word [q])
      (F.depthFiveWordSourceDerivative e c z package hcore word q)
      next.core := by
  let equationData :=
    (F.depthFiveExpressionLocalEquationFirstJet e c z package hcore word).restrict
      hnextCore
  let rootJet := fun j directions ↦
    (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
      j directions ∘ pairToArrow.symm
  have H := equationData.finiteSourceJetUsing_singleton_eqOn_sourceDerivative
    (fun _ _ ↦ 0) rootJet
    (fun _ _ _ _ ↦ rfl)
    (fun j atomDirections hlength x _hx ↦ by
      change atomDirections.length ≤ word.1.length + 1 at hlength
      exact congrFun
        (F.depthSixRootGradientJet_eq_depthFive e c z package hcore
          next hnextCore j atomDirections (by simpa [word.2] using hlength))
        (pairToArrow.symm x)) q
  simpa [RootData.DepthFourPackage.depthFiveOneStepSourceJet,
    equationData, rootJet,
    RootData.DepthFourPackage.depthFiveExpressionLocalEquationFirstJet,
    BoundaryExpressionLocalEquationFirstJet.restrict] using H

/-- The recursive depth-six expression is almost everywhere the full
differentiated source of its physical depth-five parent. -/
theorem RootData.DepthFourPackage.depthSixWordSource_ae_eq_differentiated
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (child : DirectionWord 6) :
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    let parent := DirectionWord.tail child
    let k := DirectionWord.head child
    ∀ᵐ x ∂volume, x ∈ next.core →
      F.depthSixWordSourceExpression e c z package hcore next hnextCore child x =
        VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          coordinateAxis (coordinateAxis k) A
          (package.level.state parent).gradient
          (package.level.state parent).hessian
          (F.depthFiveWordSourceDerivative e c z package hcore parent k) x := by
  dsimp only
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let parent := DirectionWord.tail child
  let k := DirectionWord.head child
  let rootJet := fun j directions ↦
    (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
      j directions ∘ pairToArrow.symm
  have hG₀ := F.depthSixPhysicalRootGradientJet_parent_ae
    e c z package hcore next hnextCore parent (0 : Fin 2)
  have hG₁ := F.depthSixPhysicalRootGradientJet_parent_ae
    e c z package hcore next hnextCore parent (1 : Fin 2)
  have hR := F.depthFiveOneStepSourceJet_singleton_eqOn
    e c z package hcore next hnextCore parent k
  have hdirections : child.1 = k :: parent.1 := by
    have H := congrArg Subtype.val (DirectionWord.cons_head_tail child)
    exact H.symm
  filter_upwards [hG₀, hG₁] with x hx₀ hx₁
  intro hxcore
  have hG (j : Fin 2) : rootJet j parent.1 x =
      (package.level.state parent).gradient j x := by
    fin_cases j
    · exact (hx₀ hxcore).symm
    · exact (hx₁ hxcore).symm
  have hH (j i : Fin 2) : rootJet j (i :: parent.1) x =
      (package.level.state parent).hessian j i x := by
    exact (F.depthSixPhysicalRootGradientJet_parent_hessian
      e c z package hcore next hnextCore parent j i x).symm
  have hR' :
      SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next k) (coordinateAxis k)
          (equationSource coordinateAxis A parent.1)) x =
        F.depthFiveWordSourceDerivative e c z package hcore parent k x := by
    simpa [RootData.DepthFourPackage.depthFiveOneStepSourceJet,
      RootData.DepthFourPackage.depthFiveExpressionLocalEquationFirstJet,
      BoundaryExpressionLocalEquationFirstJet.restrict,
      BoundaryExpressionLocalEquationFirstJet.finiteSourceJetUsing,
      SmoothLinearExpr.iteratedDirectionalDerivative, A, rootJet] using hR hxcore
  change SmoothLinearExpr.eval (atomValue (fun _ _ ↦ 0) rootJet)
      (equationSource coordinateAxis A child.1) x = _
  rw [hdirections]
  rw [congrFun (eval_equationSource_cons coordinateAxis A
    (fun _ _ ↦ 0) rootJet parent.1 k) x]
  simp only [VariableEllipticDifferentiatedWeakEquation.differentiatedSource,
    VariableEllipticWeakDivergence.source, Fin.sum_univ_two]
  rw [hG 0, hG 1, hH 0 0, hH 0 1, hH 1 0, hH 1 1, hR']

/-- Every depth-six physical state satisfies its retained equation with the
source represented by the genuine depth-six absolute root jet. -/
theorem RootData.DepthFourPackage.depthSixWordSourceEquation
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (child : DirectionWord 6) :
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ next.core →
      Integrable (fun x ↦ ∑ i,
        VariableEllipticWeakDivergence.flux A
          (next.level.state child).gradient i x *
            fderiv ℝ phi x (coordinateAxis i)) volume ∧
      Integrable (fun x ↦
        F.depthSixWordSourceExpression e c z package hcore next hnextCore child x *
          phi x) volume ∧
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux A
          (next.level.state child).gradient i x *
            fderiv ℝ phi x (coordinateAxis i)) =
        ∫ x, F.depthSixWordSourceExpression e c z package hcore
          next hnextCore child x * phi x := by
  dsimp only
  intro phi hphi hphic hphicore
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let parent := DirectionWord.tail child
  let k := DirectionWord.head child
  let parents := fun word ↦
    F.depthFiveExpressionLocalEquationFirstJet e c z package hcore word
  have hA (i j : Fin 2) : ContDiffOn ℝ 2 (A i j) next.core :=
    ((RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).of_le (by norm_num)).mono
      (fun x hx ↦ HalfSpaceWithinApprox.open_upper_subset
        (next.core_upper hx))
  have H := next.successorEquation A
    (fun word ↦ (parents word).toBoundaryLocalEquationFirstJet)
    hnextCore hA parent k
    phi hphi hphic hphicore
  have hae := F.depthSixWordSource_ae_eq_differentiated
    e c z package hcore next hnextCore child
  have hprod :
      (fun x ↦ VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          coordinateAxis (coordinateAxis k) A
          (package.level.state parent).gradient
          (package.level.state parent).hessian
          (F.depthFiveWordSourceDerivative e c z package hcore parent k) x *
            phi x) =ᵐ[volume]
      (fun x ↦ F.depthSixWordSourceExpression e c z package hcore
          next hnextCore child x * phi x) := by
    filter_upwards [hae] with x hx
    by_cases hxc : x ∈ next.core
    · rw [hx hxc]
    · have hxt : x ∉ tsupport phi := fun h ↦ hxc (hphicore h)
      have hz : phi x = 0 := by
        by_contra hn
        exact hxt ((subset_tsupport phi) hn)
      simp [hz]
  have H' :
      Integrable (fun x ↦ ∑ i,
        VariableEllipticWeakDivergence.flux A
          (next.level.state child).gradient i x *
            fderiv ℝ phi x (coordinateAxis i)) volume ∧
      Integrable (fun x ↦
        VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          coordinateAxis (coordinateAxis k) A
          (package.level.state parent).gradient
          (package.level.state parent).hessian
          (F.depthFiveWordSourceDerivative e c z package hcore parent k) x *
            phi x) volume ∧
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux A
          (next.level.state child).gradient i x *
            fderiv ℝ phi x (coordinateAxis i)) =
        ∫ x, VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          coordinateAxis (coordinateAxis k) A
          (package.level.state parent).gradient
          (package.level.state parent).hessian
          (F.depthFiveWordSourceDerivative e c z package hcore parent k) x *
            phi x := by
    simpa [BoundarySuccessorEquation, parents, parent, k,
      RootData.DepthFourPackage.depthFiveExpressionLocalEquationFirstJet,
      BoundaryReflectionPackage.level] using H
  refine ⟨H'.1, H'.2.1.congr hprod, ?_⟩
  exact H'.2.2.trans (integral_congr_ae hprod)

/-- Complete expression-provenance equation data for every depth-six state.
This is the same invariant that was previously available only at depth five. -/
def RootData.DepthFourPackage.depthSixExpressionLocalEquationFirstJet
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
    (next : BoundaryReflectionPackage 5 package.level (T z))
    (hnextCore : next.core ⊆ package.core) (word : DirectionWord 6) :
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    BoundaryExpressionLocalEquationFirstJet A
      (next.level.state word) next.core := by
  dsimp only
  let rootJet := fun j directions ↦
    (F.depthSixRootGradientLevelData e c z package hcore next hnextCore).jetData.jet
      j directions ∘ pairToArrow.symm
  exact
    { source := F.depthSixWordSourceExpression e c z package hcore
        next hnextCore word
      sourceDerivative := F.depthSixWordSourceDerivative e c z package hcore
        next hnextCore word
      source_weak := F.depthSixWordSource_weak e c z package hcore
        next hnextCore word
      equation := F.depthSixWordSourceEquation e c z package hcore
        next hnextCore word
      loadJet := fun _ _ ↦ 0
      gradientJet := rootJet
      directions := word.1
      source_eqOn := fun _ _ ↦ rfl
      sourceDerivative_eq := fun _ ↦ rfl }

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveExpressionLocalEquationFirstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveExpressionLocalEquationFirstJet

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixRootGradientLevelData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixRootGradientLevelData

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixRootGradientJet_eq_depthFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixRootGradientJet_eq_depthFive

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixPhysicalRootGradientJet_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixPhysicalRootGradientJet_weak

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveOneStepSourceJet_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveOneStepSourceJet_weak

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixWordSource_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixWordSource_weak

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixWordSource_ae_eq_differentiated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixWordSource_ae_eq_differentiated

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixWordSourceEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixWordSourceEquation

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixExpressionLocalEquationFirstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixExpressionLocalEquationFirstJet

end AxiomCheck
