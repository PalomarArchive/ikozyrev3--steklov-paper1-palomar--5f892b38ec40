module

public import SteklovLean.HalfSpaceWithinLoadJet
public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetSourceInduction

@[expose] public section

/-!
# Level-polymorphic physical source successor

This module isolates the invariant reproduced concretely between depths five
and six.  It couples one pair-coordinate absolute root jet to its physical
level, the retained expression-provenance equation at every direction word,
and the almost-everywhere reading of the top physical gradients.  The first
definitions below construct the genuine next absolute root jet for an
arbitrary reflection package; subsequent theorems build its recursive source
and first weak derivative without fixed depth indices.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpacePairNormalGainTransport HalfSpaceUpperGreenRetainedEquation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinApprox
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticSourceExpression WeakSmoothLinearExpression
open HalfSpaceWithinSourceExpressionLp

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The repeatable equation/source invariant at one arbitrary physical word
level.  The coefficient and the original absolute root state are fixed, while
the physical level may be propositionally equal to the transport of the pair
level carried by `root`. -/
structure BoundaryExpressionLevelInvariant
    (n : ℕ) (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (U : Set CoordinatePlane)
    (root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U))
    (level : Level volume coordinateAxis n) where
  loadData : HalfSpaceWithinLoadJet.Data U
  level_eq : transportedLevel root.level = level
  equationData : ∀ word : DirectionWord n,
    BoundaryExpressionLocalEquationFirstJet a (level.state word) U
  directions_eq : ∀ word, (equationData word).directions = word.1
  loadJet_eq : ∀ word directions,
    (equationData word).loadJet directions = loadData.jet directions
  gradientJet_eq_root : ∀ word j directions,
    (equationData word).gradientJet j directions =
      root.jetData.jet j directions ∘ pairToArrow.symm
  source_eq_expression : ∀ word,
    (equationData word).source =
      SmoothLinearExpr.eval
        (atomValue loadData.jet
          (fun j directions ↦
            root.jetData.jet j directions ∘ pairToArrow.symm))
        (equationSource coordinateAxis a word.1)
  root_memLp : ∀ j directions, directions.length ≤ n + 1 →
    MemLp (root.jetData.jet j directions) 2 volume
  top_gradient_ae : ∀ word j,
    ∀ᵐ x ∂volume, x ∈ U →
      (level.state word).gradient j x =
        root.jetData.jet j word.1 (pairToArrow.symm x)

namespace BoundaryExpressionLevelInvariant

@[simp] theorem BoundaryReflectionPackage.relevel_level
    {n : ℕ} {level₁ level₂ : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level₁ center)
    (hlevel : level₁ = level₂) :
    (package.relevel hlevel).level = package.level := by
  subst level₂
  rfl

@[simp] theorem BoundaryReflectionPackage.relevel_state
    {n : ℕ} {level₁ level₂ : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level₁ center)
    (hlevel : level₁ = level₂) (word : DirectionWord n) (k : Fin 2) :
    (package.relevel hlevel).state word k = package.state word k := by
  subst level₂
  rfl

/-- The physical reading of an arbitrary pair-coordinate absolute root jet. -/
def physicalRootJet
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (_invariant : BoundaryExpressionLevelInvariant n a baseState U root level) :
    Fin 2 → List (Fin 2) → CoordinatePlane → ℝ :=
  fun j directions ↦ root.jetData.jet j directions ∘ pairToArrow.symm

/-- One arbitrary physical reflection extends the absolute root jet stored in
the level invariant.  Domain transports preserve every representative. -/
def succRoot
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) :
    FiniteGradientLevelData (n + 1) (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' package.core) := by
  let pairPackage := package.relevel invariant.level_eq.symm
  have hcore' : pairPackage.core ⊆ U := by
    simpa [pairPackage] using hcore
  have H := pairPackage.succRootGradientLevelData root rfl hcore'
  have hdomain : pairToArrow.symm '' pairPackage.core =
      pairToArrow.symm '' package.core := by
    rw [BoundaryReflectionPackage.relevel_core]
  exact H.redomain hdomain

/-- The arbitrary successor preserves every old source-relevant absolute
gradient representative through length `n+1`. -/
theorem succRoot_jet_eq
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ n + 1) :
    (invariant.succRoot package hcore).jetData.jet j directions =
      root.jetData.jet j directions := by
  simp only [succRoot, FiniteGradientLevelData.redomain_jet]
  apply BoundaryReflectionPackage.succRootGradientLevelData_jet_eq
  exact hlength

/-- The pair level carried by the successor root transports exactly to the
physical successor level of the same reflection package. -/
theorem succRoot_level_eq
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) :
    transportedLevel (invariant.succRoot package hcore).level =
      package.level := by
  let pairPackage := package.relevel invariant.level_eq.symm
  calc
    transportedLevel (invariant.succRoot package hcore).level =
        transportedLevel pairPackage.pairSuccessorLevel := by
      simp [succRoot, pairPackage]
      unfold BoundaryReflectionPackage.succRootGradientLevelData
      rfl
    _ = pairPackage.level :=
      pairPackage.transported_pairSuccessorLevel_eq_level
    _ = package.level := by simp [pairPackage]

/-- Every weak edge of the arbitrary successor root jet transports to the
new physical core. -/
theorem succRoot_weak
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) (j q : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ n + 1) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((invariant.succRoot package hcore).jetData.jet j directions ∘
        pairToArrow.symm)
      ((invariant.succRoot package hcore).jetData.jet j (q :: directions) ∘
        pairToArrow.symm)
      (coordinateAxis q) package.core := by
  have Hpair := (invariant.succRoot package hcore).jetData.weak
    q j directions hlength
  have Harrow := LinearWeakHarmonicTransport.weak_graph volume volume
    pairToArrow Hpair
  simpa only [pairToArrow_finTwoProd,
    ContinuousLinearEquiv.image_symm_image] using Harrow

/-- Every successor absolute slot needed by its recursive source and first
source derivative is globally `L²` in pair coordinates. -/
theorem succRoot_memLp
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length ≤ n + 2) :
    MemLp ((invariant.succRoot package hcore).jetData.jet j directions)
      2 volume := by
  by_cases hold : directions.length ≤ n + 1
  · rw [invariant.succRoot_jet_eq package hcore j directions hold]
    exact invariant.root_memLp j directions hold
  · have htop : directions.length = n + 2 := by omega
    rcases directions with _ | ⟨q, tail⟩
    · simp at htop
    · have htail : tail.length = n + 1 := by
        simp only [List.length_cons] at htop
        omega
      rw [(invariant.succRoot package hcore).top_hessian_eq
        j q tail htail]
      exact ((invariant.succRoot package hcore).level.state
        ⟨tail, htail⟩).hessian_memLp j q

/-- Every weak edge of the absolute root already stored by an arbitrary
level invariant reads as a physical weak derivative on that level's core. -/
theorem root_weak
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (_invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (j q : Fin 2) (directions : List (Fin 2))
    (hlength : directions.length ≤ n) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (root.jetData.jet j directions ∘ pairToArrow.symm)
      (root.jetData.jet j (q :: directions) ∘ pairToArrow.symm)
      (coordinateAxis q) U := by
  have Hpair := root.jetData.weak q j directions hlength
  have Harrow := LinearWeakHarmonicTransport.weak_graph volume volume
    pairToArrow Hpair
  simpa only [pairToArrow_finTwoProd,
    ContinuousLinearEquiv.image_symm_image] using Harrow

/-- Pair-coordinate global `L²` control transports to the physical closed
upper half-plane. -/
theorem physicalRoot_memLp
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (j : Fin 2) (directions : List (Fin 2))
    (hlength : directions.length ≤ n + 1) :
    MemLp (root.jetData.jet j directions ∘ pairToArrow.symm) 2
      (volume.restrict upperHalfPlane) :=
  ((invariant.root_memLp j directions hlength).comp_measurePreserving
    (volume_preserving_finTwoArrow ℝ)).restrict upperHalfPlane

/-- Every source atom through the first derivative order has a closed
upper-half-plane `L²` representative. -/
theorem rootAtom_memLp
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (atom : SourceAtom) (horder : atom.order ≤ n + 1) :
    MemLp
      (atomValue invariant.loadData.jet
        (fun j directions ↦
          root.jetData.jet j directions ∘ pairToArrow.symm) atom)
      2 (volume.restrict upperHalfPlane) := by
  cases atom with
  | load directions => exact invariant.loadData.memLp directions
  | gradient j directions =>
      exact invariant.physicalRoot_memLp j directions horder

/-- Every retained recursive source in the invariant is `L²` up to the
physical boundary. -/
theorem source_memLp
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (word : DirectionWord n) :
    MemLp (invariant.equationData word).source 2
      (volume.restrict upperHalfPlane) := by
  rw [invariant.source_eq_expression word]
  have hword : word.1.length = n := word.2
  apply SmoothLinearExpr.eval_memLp_of_atoms_of_coefficients
  · exact (atomsSatisfy_equationSource_order coordinateAxis a word.1).mono (by
      intro atom horder
      apply invariant.rootAtom_memLp atom
      cases atom with
      | load directions =>
          change directions.length ≤ n + 1
          change directions.length ≤ word.1.length at horder
          omega
      | gradient j directions =>
          change directions.length ≤ n + 1
          change directions.length ≤ word.1.length at horder
          omega)
  · exact coefficientsMemLpTop_equationSource a hac has word.1

/-- Both retained first source derivatives are `L²` on the closed upper
half-plane. -/
theorem sourceDerivative_memLp
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (word : DirectionWord n) (q : Fin 2) :
    MemLp ((invariant.equationData word).sourceDerivative q) 2
      (volume.restrict upperHalfPlane) := by
  rw [(invariant.equationData word).sourceDerivative_eq q]
  rw [invariant.directions_eq word]
  have hword : word.1.length = n := word.2
  apply SmoothLinearExpr.eval_memLp_of_atoms_of_coefficients
  · have horder := atomsSatisfy_equationSource_order coordinateAxis a word.1
    have hderivative : SmoothLinearExpr.AtomsSatisfy
        (fun atom ↦ atom.order ≤ n + 1)
        (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
          (coordinateAxis q) (equationSource coordinateAxis a word.1)) :=
      horder.directionalDerivative (SourceAtom.next q) (coordinateAxis q)
        (by
          intro atom h
          cases atom with
          | load directions =>
              change directions.length ≤ word.1.length at h
              change directions.length ≤ n + 1
              omega
          | gradient j directions =>
              change directions.length ≤ word.1.length at h
              change directions.length ≤ n + 1
              omega)
        (by
          intro atom h
          cases atom with
          | load directions =>
              change directions.length ≤ word.1.length at h
              change (q :: directions).length ≤ n + 1
              simp only [List.length_cons]
              omega
          | gradient j directions =>
              change directions.length ≤ word.1.length at h
              change (q :: directions).length ≤ n + 1
              simp only [List.length_cons]
              omega)
    exact hderivative.mono (by
      intro atom h
      cases atom with
      | load directions =>
          change MemLp ((invariant.equationData word).loadJet directions) 2
            (volume.restrict upperHalfPlane)
          rw [invariant.loadJet_eq word directions]
          exact invariant.loadData.memLp directions
      | gradient j directions =>
          change MemLp
            ((invariant.equationData word).gradientJet j directions) 2
            (volume.restrict upperHalfPlane)
          rw [invariant.gradientJet_eq_root word j directions]
          exact invariant.physicalRoot_memLp j directions h)
  · exact coefficientsMemLpTop_directionalDerivative_equationSource
      a hac has word.1 q

/-- The old absolute top-Hessian slot reads the physical Hessian of every
parent in an arbitrary level invariant. -/
theorem parent_hessian_eq_root
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (word : DirectionWord n) (j i : Fin 2) (x : CoordinatePlane) :
    (level.state word).hessian j i x =
      root.jetData.jet j (i :: word.1) (pairToArrow.symm x) := by
  have hlevel := congrArg
    (fun physicalLevel ↦ (physicalLevel.state word).hessian j i x)
    invariant.level_eq
  have hword : (⟨word.1, word.2⟩ : DirectionWord n) = word := by
    apply Subtype.ext
    rfl
  calc
    (level.state word).hessian j i x =
        ((transportedLevel root.level).state word).hessian j i x := hlevel.symm
    _ = (root.level.state word).hessian j i (pairToArrow.symm x) := rfl
    _ = root.jetData.jet j (i :: word.1) (pairToArrow.symm x) := by
      rw [← hword]
      exact congrFun (root.top_hessian_eq j i word.1 word.2).symm
        (pairToArrow.symm x)

/-- On the new core, the successor root preserves the top physical gradient
reading of every parent. -/
theorem parent_gradient_eq_succRoot_ae
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) (word : DirectionWord n) (j : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ package.core →
      (level.state word).gradient j x =
        (invariant.succRoot package hcore).jetData.jet
          j word.1 (pairToArrow.symm x) := by
  have H := invariant.top_gradient_ae word j
  filter_upwards [H] with x hx
  intro hxcore
  calc
    (level.state word).gradient j x =
        root.jetData.jet j word.1 (pairToArrow.symm x) := hx (hcore hxcore)
    _ = (invariant.succRoot package hcore).jetData.jet
          j word.1 (pairToArrow.symm x) := congrFun
      (invariant.succRoot_jet_eq package hcore j word.1
        (by simp [word.2])).symm (pairToArrow.symm x)

/-- In the successor root, the formal first derivative of a parent source
agrees on the new core with the derivative retained by the parent equation. -/
theorem parentSourceDerivative_eqOn
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) (word : DirectionWord n) (q : Fin 2) :
    let nextJet := fun j directions ↦
      (invariant.succRoot package hcore).jetData.jet j directions ∘
        pairToArrow.symm
    Set.EqOn
      (SmoothLinearExpr.eval (atomValue invariant.loadData.jet nextJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next q) (coordinateAxis q)
          (equationSource coordinateAxis a word.1)))
      ((invariant.equationData word).sourceDerivative q) package.core := by
  dsimp only
  let parentData := (invariant.equationData word).restrict hcore
  let nextJet := fun j directions ↦
    (invariant.succRoot package hcore).jetData.jet j directions ∘
      pairToArrow.symm
  have H := parentData.finiteSourceJetUsing_singleton_eqOn_sourceDerivative
    invariant.loadData.jet nextJet
    (fun directions hlength x _hx ↦ by
      change invariant.loadData.jet directions x =
        (invariant.equationData word).loadJet directions x
      rw [invariant.loadJet_eq word directions])
    (fun j directions hlength x _hx ↦ by
      have hbound : directions.length ≤ n + 1 := by
        change directions.length ≤
          (invariant.equationData word).directions.length + 1 at hlength
        rw [invariant.directions_eq word] at hlength
        simpa [word.2] using hlength
      change nextJet j directions x =
        (invariant.equationData word).gradientJet j directions x
      rw [invariant.gradientJet_eq_root word j directions]
      exact congrFun
        (invariant.succRoot_jet_eq package hcore j directions hbound)
        (pairToArrow.symm x)) q
  simpa [parentData,
    BoundaryExpressionLocalEquationFirstJet.restrict,
    invariant.directions_eq word,
    BoundaryExpressionLocalEquationFirstJet.finiteSourceJetUsing,
    SmoothLinearExpr.iteratedDirectionalDerivative, nextJet] using H

/-- Recursive source of an arbitrary successor word, evaluated in the
genuine successor absolute root jet. -/
def succSource
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) (word : DirectionWord (n + 1)) :
    CoordinatePlane → ℝ :=
  SmoothLinearExpr.eval
    (atomValue invariant.loadData.jet
      (fun j directions ↦
        (invariant.succRoot package hcore).jetData.jet j directions ∘
          pairToArrow.symm))
    (equationSource coordinateAxis a word.1)

/-- First formal derivative of an arbitrary successor source. -/
def succSourceDerivative
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) (word : DirectionWord (n + 1))
    (q : Fin 2) : CoordinatePlane → ℝ :=
  SmoothLinearExpr.eval
    (atomValue invariant.loadData.jet
      (fun j directions ↦
        (invariant.succRoot package hcore).jetData.jet j directions ∘
          pairToArrow.symm))
    (SmoothLinearExpr.directionalDerivative (SourceAtom.next q)
      (coordinateAxis q) (equationSource coordinateAxis a word.1))

/-- The recursive source at every arbitrary successor word has both genuine
first weak derivatives on the new physical core. -/
theorem succSource_weak
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core)
    (word : DirectionWord (n + 1)) (q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (invariant.succSource package hcore word)
      (invariant.succSourceDerivative package hcore word q)
      (coordinateAxis q) package.core := by
  let nextJet := fun j directions ↦
    (invariant.succRoot package hcore).jetData.jet j directions ∘
      pairToArrow.symm
  have horder := atomsSatisfy_equationSource_order coordinateAxis a word.1
  have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume package.core
      (atomValue invariant.loadData.jet nextJet) (SourceAtom.next q)
      (coordinateAxis q) (equationSource coordinateAxis a word.1) := by
    apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
    exact horder.mono (by
      intro atom hatom
      cases atom with
      | load directions =>
          exact (invariant.loadData.weak q directions).restrict hcore
      | gradient j directions =>
          exact invariant.succRoot_weak package hcore j q directions (by
            simpa [SourceAtom.order, word.2] using hatom))
  have H :=
    SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms_on
      package.core_open (atomValue invariant.loadData.jet nextJet)
      (SourceAtom.next q) (coordinateAxis q)
      (equationSource coordinateAxis a word.1) hatoms
      (coefficientsContDiffOn_equationSource package.core_open coordinateAxis
        a has word.1)
  simpa [succSource, succSourceDerivative, nextJet] using H

/-- The arbitrary recursive successor expression is almost everywhere the
complete differentiated source of its physical parent equation. -/
theorem succSource_ae_eq_differentiated
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) (child : DirectionWord (n + 1)) :
    let parent := DirectionWord.tail child
    let k := DirectionWord.head child
    ∀ᵐ x ∂volume, x ∈ package.core →
      invariant.succSource package hcore child x =
        VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          coordinateAxis (coordinateAxis k) a
          (level.state parent).gradient (level.state parent).hessian
          ((invariant.equationData parent).sourceDerivative k) x := by
  dsimp only
  let parent := DirectionWord.tail child
  let k := DirectionWord.head child
  let nextJet := fun j directions ↦
    (invariant.succRoot package hcore).jetData.jet j directions ∘
      pairToArrow.symm
  have hG₀ := invariant.parent_gradient_eq_succRoot_ae
    package hcore parent (0 : Fin 2)
  have hG₁ := invariant.parent_gradient_eq_succRoot_ae
    package hcore parent (1 : Fin 2)
  have hR := invariant.parentSourceDerivative_eqOn package hcore parent k
  have hdirections : child.1 = k :: parent.1 := by
    have H := congrArg Subtype.val (DirectionWord.cons_head_tail child)
    exact H.symm
  filter_upwards [hG₀, hG₁] with x hx₀ hx₁
  intro hxcore
  have hG (j : Fin 2) : nextJet j parent.1 x =
      (level.state parent).gradient j x := by
    fin_cases j
    · exact (hx₀ hxcore).symm
    · exact (hx₁ hxcore).symm
  have hH (j i : Fin 2) : nextJet j (i :: parent.1) x =
      (level.state parent).hessian j i x := by
    change (invariant.succRoot package hcore).jetData.jet
        j (i :: parent.1) (pairToArrow.symm x) = _
    rw [invariant.succRoot_jet_eq package hcore j (i :: parent.1)
      (by simp [parent.2])]
    exact (invariant.parent_hessian_eq_root parent j i x).symm
  have hR' :
      SmoothLinearExpr.eval (atomValue invariant.loadData.jet nextJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next k) (coordinateAxis k)
          (equationSource coordinateAxis a parent.1)) x =
        (invariant.equationData parent).sourceDerivative k x := hR hxcore
  change SmoothLinearExpr.eval (atomValue invariant.loadData.jet nextJet)
      (equationSource coordinateAxis a child.1) x = _
  rw [hdirections]
  rw [congrFun (eval_equationSource_cons coordinateAxis a
    invariant.loadData.jet nextJet parent.1 k) x]
  simp only [VariableEllipticDifferentiatedWeakEquation.differentiatedSource,
    VariableEllipticWeakDivergence.source, Fin.sum_univ_two]
  rw [hG 0, hG 1, hH 0 0, hH 0 1, hH 1 0, hH 1 1, hR']

/-- The arbitrary reflected child satisfies its exact equation with the
recursive successor source represented in the new absolute root jet. -/
theorem succSourceEquation
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) package.core)
    (child : DirectionWord (n + 1)) :
    ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ package.core →
      Integrable (fun x ↦ ∑ i,
        VariableEllipticWeakDivergence.flux a
          (package.level.state child).gradient i x *
            fderiv ℝ phi x (coordinateAxis i)) volume ∧
      Integrable (fun x ↦ invariant.succSource package hcore child x *
        phi x) volume ∧
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux a
          (package.level.state child).gradient i x *
            fderiv ℝ phi x (coordinateAxis i)) =
        ∫ x, invariant.succSource package hcore child x * phi x := by
  intro phi hphi hphic hphicore
  let parent := DirectionWord.tail child
  let k := DirectionWord.head child
  have H := package.successorEquation a
    (fun word ↦ (invariant.equationData word).toBoundaryLocalEquationFirstJet)
    hcore ha parent k phi hphi hphic hphicore
  have hae := invariant.succSource_ae_eq_differentiated
    package hcore child
  have hprod :
      (fun x ↦ VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          coordinateAxis (coordinateAxis k) a
          (level.state parent).gradient (level.state parent).hessian
          ((invariant.equationData parent).sourceDerivative k) x * phi x) =ᵐ[volume]
      (fun x ↦ invariant.succSource package hcore child x * phi x) := by
    filter_upwards [hae] with x hx
    by_cases hxc : x ∈ package.core
    · rw [hx hxc]
    · have hxt : x ∉ tsupport phi := fun h ↦ hxc (hphicore h)
      have hz : phi x = 0 := by
        by_contra hn
        exact hxt ((subset_tsupport phi) hn)
      simp [hz]
  have H' :
      Integrable (fun x ↦ ∑ i,
        VariableEllipticWeakDivergence.flux a
          (package.level.state child).gradient i x *
            fderiv ℝ phi x (coordinateAxis i)) volume ∧
      Integrable (fun x ↦
        VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          coordinateAxis (coordinateAxis k) a
          (level.state parent).gradient (level.state parent).hessian
          ((invariant.equationData parent).sourceDerivative k) x * phi x) volume ∧
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux a
          (package.level.state child).gradient i x *
            fderiv ℝ phi x (coordinateAxis i)) =
        ∫ x, VariableEllipticDifferentiatedWeakEquation.differentiatedSource
          coordinateAxis (coordinateAxis k) a
          (level.state parent).gradient (level.state parent).hessian
          ((invariant.equationData parent).sourceDerivative k) x * phi x := by
    simpa [BoundarySuccessorEquation, parent, k,
      BoundaryReflectionPackage.level] using H
  refine ⟨H'.1, H'.2.1.congr hprod, ?_⟩
  exact H'.2.2.trans (integral_congr_ae hprod)

/-- On the arbitrary successor level, every child gradient is represented by
the corresponding top slot of the successor absolute root jet. -/
theorem succ_top_gradient_ae
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U) (word : DirectionWord (n + 1))
    (j : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ package.core →
      (package.level.state word).gradient j x =
        (invariant.succRoot package hcore).jetData.jet
          j word.1 (pairToArrow.symm x) := by
  let pairPackage := package.relevel invariant.level_eq.symm
  have hcore' : pairPackage.core ⊆ U := by
    simpa [pairPackage] using hcore
  have Hpair := pairPackage.succRootGradientLevelData_top_gradient_ae
    root rfl hcore' word j
  have hp : MeasurePreserving
      (pairToArrow.symm : CoordinatePlane → PairPlane) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have hpull := hp.quasiMeasurePreserving.ae Hpair
  filter_upwards [hpull] with x hx
  intro hxCore
  have hxImage : pairToArrow.symm x ∈
      pairToArrow.symm '' pairPackage.core := by
    refine ⟨x, ?_, rfl⟩
    simpa [pairPackage] using hxCore
  have h := hx hxImage
  change (package.state word.tail word.head).gradient j x = _
  simp only [BoundaryReflectionPackage.pairSuccessorLevel, pairState,
    Function.comp_apply, pairToArrow.apply_symm_apply] at h
  simpa [pairPackage, succRoot,
    FiniteGradientLevelData.redomain_jet] using h

/-- Complete expression-provenance equation data for one word of an
arbitrary successor level. -/
def succEquationData
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core)
    (word : DirectionWord (n + 1)) :
    BoundaryExpressionLocalEquationFirstJet a
      (package.level.state word) package.core :=
  { source := invariant.succSource package hcore word
    sourceDerivative := invariant.succSourceDerivative package hcore word
    source_weak := invariant.succSource_weak package hcore has word
    equation := invariant.succSourceEquation package hcore
      (fun i j ↦ (has i j).of_le (by norm_num)) word
    loadJet := invariant.loadData.jet
    gradientJet := fun j directions ↦
      (invariant.succRoot package hcore).jetData.jet j directions ∘
        pairToArrow.symm
    directions := word.1
    source_eqOn := fun _ _ ↦ rfl
    sourceDerivative_eq := fun _ ↦ rfl }

/-- The source/equation/root invariant is stable under one arbitrary physical
reflection.  This is the level-polymorphic induction step replacing all fixed
depth repetitions of the construction. -/
def succ
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core) :
    BoundaryExpressionLevelInvariant (n + 1) a baseState package.core
      (invariant.succRoot package hcore) package.level where
  loadData := invariant.loadData.restrict hcore
  level_eq := invariant.succRoot_level_eq package hcore
  equationData := invariant.succEquationData package hcore has
  directions_eq := fun _ ↦ rfl
  loadJet_eq := fun _ _ ↦ rfl
  gradientJet_eq_root := fun _ _ _ ↦ rfl
  source_eq_expression := fun _ ↦ rfl
  root_memLp := invariant.succRoot_memLp package hcore
  top_gradient_ae := invariant.succ_top_gradient_ae package hcore

end BoundaryExpressionLevelInvariant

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

/-- The concrete depth-five geometric construction supplies the base case
for the level-polymorphic source/equation induction. -/
def RootData.DepthFourPackage.depthFiveExpressionLevelInvariant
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
    (hcore : package.core ⊆ F.core) :
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    BoundaryExpressionLevelInvariant 5 A data.state package.core
      (F.depthFiveRootGradientLevelData e c z package hcore) package.level := by
  dsimp only
  refine
    { loadData := HalfSpaceWithinLoadJet.Data.zero _
      level_eq := ?_
      equationData := F.depthFiveExpressionLocalEquationFirstJet
        e c z package hcore
      directions_eq := ?_
      loadJet_eq := ?_
      gradientJet_eq_root := ?_
      source_eq_expression := ?_
      root_memLp := F.depthFivePairRootGradientJet_memLp
        e c z package hcore
      top_gradient_ae := F.depthFivePhysicalRootGradientJet_top_ae
        e c z package hcore }
  · change transportedLevel package.pairSuccessorLevel = package.level
    exact package.transported_pairSuccessorLevel_eq_level
  · intro word
    rfl
  · intro word directions
    rfl
  · intro word j directions
    rfl
  · intro word
    rfl

/-- The generic successor root specializes to the previously constructed
depth-six root, so the polymorphic induction is definitionally anchored in
the concrete development. -/
theorem RootData.DepthFourPackage.depthFiveInvariant_succRoot_eq_depthSix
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
    let base := F.depthFiveExpressionLevelInvariant e c z package hcore
    base.succRoot next hnextCore =
      F.depthSixRootGradientLevelData e c z package hcore next hnextCore := by
  dsimp only
  rfl

/-- The first use of the polymorphic induction reproduces the full concrete
depth-six source/equation invariant. -/
def RootData.DepthFourPackage.depthSixExpressionLevelInvariant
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
    let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
      e c z data.coefficientCutoff
    BoundaryExpressionLevelInvariant 6 A data.state next.core
      (F.depthSixRootGradientLevelData e c z package hcore next hnextCore)
      next.level := by
  dsimp only
  let base := F.depthFiveExpressionLevelInvariant e c z package hcore
  have hA (i j : Fin 2) : ContDiffOn ℝ ∞
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff i j) next.core :=
    (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j).mono (fun x hx ↦
      HalfSpaceWithinApprox.open_upper_subset (next.core_upper hx))
  have H := base.succ next hnextCore hA
  rw [F.depthFiveInvariant_succRoot_eq_depthSix
    e c z package hcore next hnextCore] at H
  exact H

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succRoot

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succSource_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succSource_weak

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succSource_ae_eq_differentiated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succSource_ae_eq_differentiated

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succSourceEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succSourceEquation

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.sourceDerivative_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.sourceDerivative_memLp

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succ

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveExpressionLevelInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveExpressionLevelInvariant

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixExpressionLevelInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthSixExpressionLevelInvariant

end AxiomCheck
