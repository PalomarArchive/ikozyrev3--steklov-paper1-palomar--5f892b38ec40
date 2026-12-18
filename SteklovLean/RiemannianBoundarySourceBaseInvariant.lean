module

public import SteklovLean.HalfSpaceSourcedRetainedEquation
public import SteklovLean.LinearWeakPoissonTransport
public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetSourceSuccessor

@[expose] public section

/-!
# The sourced boundary recursion starts at order zero

The load jet comes from a smooth physical load and the order-zero equation
is the actual weak Poisson equation. All gradient atoms at this level are
provided by the global H² state itself. No fixed-depth differentiated
harmonic construction is needed to initialize the generic source invariant.
-/

noncomputable section
open MeasureTheory Set Module Filter
open scoped ContDiff Topology

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open HalfSpaceLocalWeakFiniteJet HalfSpaceUpperGreenGlobalWeakState
open HalfSpaceUpperGreenRetainedEquation VariableEllipticWeakDivergence
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticSourceExpression WeakSmoothLinearExpression

set_option autoImplicit false

namespace BoundaryExpressionLevelInvariant

/-- Construct the order-zero invariant from a genuine weak equation with
its original load. Higher load derivatives are data of that smooth load;
no derivatives of the solution beyond H² are inputs. -/
def ofSourceEquation
    {U : Set CoordinatePlane}
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (load : HalfSpaceWithinLoadJet.Data U)
    (hequation : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x ↦ ∑ i, VariableEllipticWeakDivergence.flux a
        (transportedState state).gradient i x *
          fderiv ℝ phi x (coordinateAxis i)) volume ∧
      Integrable (fun x ↦ load.jet [] x * phi x) volume ∧
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux a
        (transportedState state).gradient i x *
          fderiv ℝ phi x (coordinateAxis i)) = ∫ x, load.jet [] x * phi x) :
    BoundaryExpressionLevelInvariant 0 a state U
      (FiniteGradientLevelData.base (U := pairToArrow.symm '' U) state)
      (transportedLevel (FiniteGradientLevelData.base (U := pairToArrow.symm '' U) state).level) where
  loadData := load
  level_eq := rfl
  equationData := fun _ ↦
    { source := load.jet []
      sourceDerivative := fun q ↦ load.jet [q]
      source_weak := fun q ↦ load.weak q []
      equation := hequation
      loadJet := load.jet
      gradientJet := fun j directions ↦
        (FiniteGradientLevelData.base (U := pairToArrow.symm '' U) state).jetData.jet j directions ∘ pairToArrow.symm
      directions := []
      source_eqOn := by
        intro x _
        simp [equationSource, SmoothLinearExpr.eval, atomValue]
      sourceDerivative_eq := by
        intro q
        simp [equationSource, SmoothLinearExpr.eval, atomValue,
          SmoothLinearExpr.directionalDerivative, SourceAtom.next] }
  directions_eq := fun word ↦ (List.eq_nil_of_length_eq_zero word.2).symm
  loadJet_eq := fun _ _ ↦ rfl
  gradientJet_eq_root := fun _ _ _ ↦ rfl
  source_eq_expression := by
    intro word
    rw [List.eq_nil_of_length_eq_zero word.2]
    simp [equationSource, SmoothLinearExpr.eval, atomValue]
  root_memLp := by
    intro j directions hlength
    cases directions with
    | nil => exact state.gradient_memLp j
    | cons q rest =>
      have hrest : rest = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_cons] at hlength
        omega
      subst rest
      exact state.hessian_memLp j q
  top_gradient_ae := by
    intro word j
    exact Filter.Eventually.of_forall fun x _ ↦ by
      rw [List.eq_nil_of_length_eq_zero word.2]
      rfl

/-- Transport a retained pair-coordinate equation back to the physical
coordinates and initialize the absolute source invariant. The source identity
is literal and is discharged by the sourced reflection constructors. -/
def ofPairSourceEquation
    {U : Set CoordinatePlane}
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (load : HalfSpaceWithinLoadJet.Data U)
    (equation : LocalEquationFirstJet (Basis.finTwoProd ℝ)
      (HalfSpaceUpperGreenRetainedEquation.pairCoefficient a) state
      (pairToArrow.symm '' U))
    (hsource : equation.source = load.jet [] ∘ pairToArrow) :
    BoundaryExpressionLevelInvariant 0 a state U
      (FiniteGradientLevelData.base (U := pairToArrow.symm '' U) state)
      (transportedLevel
        (FiniteGradientLevelData.base (U := pairToArrow.symm '' U) state).level) := by
  apply ofSourceEquation a state load
  have H := LinearWeakPoissonTransport.equation volume volume pairToArrow equation.equation
  intro phi hphi hphic hphiU
  have hU : pairToArrow '' (pairToArrow.symm '' U) = U :=
    ContinuousLinearEquiv.image_symm_image _ _
  rw [hU] at H
  have h := H phi hphi hphic hphiU
  simpa only [hsource, Function.comp_apply, pairToArrow.apply_symm_apply,
    pairToArrow_finTwoProd, HalfSpaceUpperGreenRetainedEquation.pairCoefficient,
    transportedState, VariableEllipticWeakDivergence.flux] using h

/-- The sourced one-sided physical identity initializes the generic boundary
recursion with its finite-reflected state and constructed smooth load jet. -/
def ofSourcedUpperIdentity
    {depth : ℕ} {V U : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hUupper : U ⊆ openUpperHalfPlane)
    (hplateau : ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ha : ∀ i j, ContinuousOn (a i j) U)
    (s : CoordinatePlane → ℝ)
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    (hequation : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      (∫ x in upperHalfPlane,
        ∑ i, flux a (fun j x ↦ jet (j :: directions) x) i x *
          fderiv ℝ phi x (coordinateAxis i)) =
          ∫ x in upperHalfPlane, s x * phi x) :
    BoundaryExpressionLevelInvariant 0 a
      (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen)) U
      (FiniteGradientLevelData.base (U := pairToArrow.symm '' U)
        (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
          directions hlen)))
      (transportedLevel (FiniteGradientLevelData.base (U := pairToArrow.symm '' U)
        (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
          directions hlen))).level) := by
  exact ofPairSourceEquation a _ (HalfSpaceWithinLoadJet.Data.ofSmooth hUupper hs hsc)
    (HalfSpaceSourcedRetainedEquation.ofUpperIdentity data chi hchi hchic hchiV
      directions hlen a hUupper hplateau ha s hs hsc hequation) rfl

/-- A successor keeps every original load representative literally unchanged. -/
theorem succ_loadJet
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
    (directions : List (Fin 2)) :
    (invariant.succ package hcore has).loadData.jet directions =
      invariant.loadData.jet directions := rfl

end BoundaryExpressionLevelInvariant
end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.ofSourceEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.ofSourceEquation

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succ_loadJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succ_loadJet

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.ofPairSourceEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.ofPairSourceEquation

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.ofSourcedUpperIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.ofSourcedUpperIdentity
