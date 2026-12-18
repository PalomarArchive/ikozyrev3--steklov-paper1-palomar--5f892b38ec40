module

public import SteklovLean.VariableEllipticWeakJetLevelAssembly
public import SteklovLean.WeakC1NormalInversion

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace SteklovLean.HalfSpaceLocalEquationNormalInversion

open WeakDeriv
open VariableEllipticWeakDivergence VariableEllipticWeakJetState
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticSourceExpression WeakSmoothLinearExpression
open VariableEllipticWeakJetLevel

/-- The part of the differentiated divergence equation which remains after
the normal flux derivative is isolated. -/
def normalFluxDerivative
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (source : Plane → ℝ) : Plane → ℝ :=
  fun x ↦ -source x - ∑ j : Fin 2,
    (a 1 j x * state.hessian j 1 x +
      state.gradient j x * fderiv ℝ (a 1 j) x (w 1))

/-- The coefficient-inverted candidate for the pure normal Hessian entry of
a retained local equation.  This is the exact formula produced by the weak
divergence equation; no boundary trace is assumed for the normal component. -/
def normalHessianFormula
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (source : Plane → ℝ) : Plane → ℝ :=
  fun x ↦
    (a 0 0 x)⁻¹ *
        (normalFluxDerivative w a state source x -
          (a 0 1 x * state.hessian 1 0 x +
            state.gradient 1 x * fderiv ℝ (a 0 1) x (w 0))) +
      (a 0 0 x * state.gradient 0 x) *
        fderiv ℝ (fun y ↦ (a 0 0 y)⁻¹) x (w 0)

/-- Every global weak H² state supplies its second derivatives as
compact-locally L² weak derivatives on an arbitrary test domain. -/
theorem stateSecond_on
    (w : Fin 2 → Plane) (state : GlobalWeakH2State volume w)
    (U : Set Plane) (j i : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (state.gradient j) (state.hessian j i) (w i) U := by
  refine ⟨(state.second j i).toOn, ?_⟩
  intro K _hK _hKU
  exact ⟨(state.gradient_memLp j).restrict K,
    (state.hessian_memLp j i).restrict K⟩

/-- A retained local equation determines the pure normal derivative by C¹
flux inversion.  Tangential and mixed inputs are read from the actual global
H² state, while the source integrability and equation come from
`LocalEquationFirstJet`. -/
theorem normalHessianFormula_weak
    {U : Set Plane}
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (hU : IsOpen U)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (hn : ∀ x ∈ U, a 0 0 x ≠ 0) :
    HasWeakLineDerivAtOnLocallyL2 volume (state.gradient 0)
      (normalHessianFormula w a state data.source) (w 0) U := by
  have hJ : ∀ j, HasWeakLineDerivAtOnLocallyL2 volume
      (state.gradient j) (state.hessian j 1) (w 1) U :=
    fun j ↦ stateSecond_on w state U j 1
  have hmixed : HasWeakLineDerivAtOnLocallyL2 volume
      (state.gradient 1) (state.hessian 1 0) (w 0) U :=
    stateSecond_on w state U 1 0
  have hR : ∀ K : Set Plane, IsCompact K → K ⊆ U →
      MemLp data.source 2 (volume.restrict K) := by
    intro K _hK _hKU
    exact data.source_memLp.restrict K
  have he : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2,
          (∑ j : Fin 2, a i j x * state.gradient j x) *
            fderiv ℝ φ x (w i)) =
        ∫ x, data.source x * φ x := by
    intro φ hφ hφc hφU
    have h := data.equation φ (hφ.of_le (by simp)) hφc hφU
    simpa only [flux] using h.2.2
  have hborel : @BorelSpace Plane _ Measure.prod.measureSpace.toMeasurableSpace := by
    infer_instance
  have h := @WeakC1NormalInversion.fromDivergenceWithDirections Plane _ _ _
    Measure.prod.measureSpace.toMeasurableSpace hborel volume (by infer_instance) U
    hU w a state.gradient (fun j ↦ state.hessian j 1) data.source
    (state.hessian 1 0) ha hn hJ hmixed hR he
  refine h.congr_on (fun _ _ ↦ rfl) ?_
  intro x _hx
  rfl

/-- The recovered PDE formula is the actual pure normal Hessian entry almost
everywhere on the open equation domain.  This is the identification needed
when a retained equation is propagated to the next normal layer. -/
theorem normalHessianFormula_ae_eq
    {U : Set Plane}
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (hU : IsOpen U)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (hn : ∀ x ∈ U, a 0 0 x ≠ 0) :
    ∀ᵐ x ∂volume, x ∈ U →
      normalHessianFormula w a state data.source x = state.hessian 0 0 x := by
  exact (normalHessianFormula_weak data hU ha hn).unique_on hU
    (stateSecond_on w state U 0 0)

/-- A retained local equation together with the normal representative forced
by that same equation.  Keeping the equation in the package is essential for
iteration: the explicit normal formula can be used as a representative,
while `retained` still carries the differentiated source and divergence
identity needed at the following level. -/
structure NormalInvertedEquation
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w) (U : Set Plane) where
  retained : LocalEquationFirstJet w a state U
  normal_weak : HasWeakLineDerivAtOnLocallyL2 volume (state.gradient 0)
    (normalHessianFormula w a state retained.source) (w 0) U
  normal_ae_eq : ∀ᵐ x ∂volume, x ∈ U →
    normalHessianFormula w a state retained.source x = state.hessian 0 0 x

namespace NormalInvertedEquation

/-- Zero-extend the PDE-selected normal representative from a compact
localization set.  This is the representative shape consumed by the
boundary finite-jet API. -/
def compactNormal
    {U : Set Plane}
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : NormalInvertedEquation w a state U)
    (K : Set Plane) : Plane → ℝ :=
  K.indicator (normalHessianFormula w a state data.retained.source)

/-- Compact localization turns the locally L² normal PDE formula into a
global L² representative. -/
theorem compactNormal_memLp
    {U K : Set Plane}
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : NormalInvertedEquation w a state U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    MemLp (data.compactNormal K) 2 volume := by
  apply (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
  exact (data.normal_weak.2 K hK hKU).2

/-- On any smaller domain contained in the compact localization set, zero
extension preserves the weak normal link. -/
theorem compactNormal_weak
    {U K V : Set Plane}
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : NormalInvertedEquation w a state U)
    (hVU : V ⊆ U) (hVK : V ⊆ K) :
    HasWeakLineDerivAtOnLocallyL2 volume (state.gradient 0)
      (data.compactNormal K) (w 0) V := by
  refine (data.normal_weak.restrict hVU).congr_on (fun _ _ ↦ rfl) ?_
  intro x hx
  exact (indicator_of_mem (hVK hx)
    (normalHessianFormula w a state data.retained.source)).symm

/-- Simultaneously choose the compactly supported normal representatives of
an arbitrary finite family of retained equations. -/
def compactNormalFamily
    {ι : Type*} {U : Set Plane}
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (state : ι → GlobalWeakH2State volume w)
    (data : ∀ i, NormalInvertedEquation w a (state i) U)
    (K : Set Plane) : ι → Plane → ℝ :=
  fun i ↦ (data i).compactNormal K

theorem compactNormalFamily_memLp
    {ι : Type*} {U K : Set Plane}
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (state : ι → GlobalWeakH2State volume w)
    (data : ∀ i, NormalInvertedEquation w a (state i) U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ i, MemLp (compactNormalFamily state data K i) 2 volume :=
  fun i ↦ (data i).compactNormal_memLp hK hKU

theorem compactNormalFamily_weak
    {ι : Type*} {U K V : Set Plane}
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (state : ι → GlobalWeakH2State volume w)
    (data : ∀ i, NormalInvertedEquation w a (state i) U)
    (hVU : V ⊆ U) (hVK : V ⊆ K) :
    ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      ((state i).gradient 0) (compactNormalFamily state data K i) (w 0) V :=
  fun i ↦ (data i).compactNormal_weak hVU hVK

/-- The coefficient-independent output of a finite normal PDE chain: one
globally L² representative and one local weak normal link for every parent
state.  Downstream symmetric-jet code only needs this view. -/
structure CompactNormalGain
    (ι : Type*) (w : Fin 2 → Plane)
    (state : ι → GlobalWeakH2State volume w) (V : Set Plane) where
  representative : ι → Plane → ℝ
  memLp : ∀ i, MemLp (representative i) 2 volume
  weak : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
    ((state i).gradient 0) (representative i) (w 0) V

/-- Localize a family of normal-inverted retained equations on one common
compact set and expose exactly the normal-gain data used by the boundary
jet promotion. -/
def compactNormalGain
    {ι : Type*} {U K V : Set Plane}
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (state : ι → GlobalWeakH2State volume w)
    (data : ∀ i, NormalInvertedEquation w a (state i) U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hVU : V ⊆ U) (hVK : V ⊆ K) :
    CompactNormalGain ι w state V where
  representative := compactNormalFamily state data K
  memLp := compactNormalFamily_memLp state data hK hKU
  weak := compactNormalFamily_weak state data hVU hVK

/-- Invert the normal coefficient of an already retained equation without
discarding its source provenance. -/
def ofRetained
    {U : Set Plane}
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (hU : IsOpen U)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (hn : ∀ x ∈ U, a 0 0 x ≠ 0) :
    NormalInvertedEquation w a state U where
  retained := data
  normal_weak := normalHessianFormula_weak data hU ha hn
  normal_ae_eq := normalHessianFormula_ae_eq data hU ha hn

/-- Build the retained equation and normal inversion for an actual successor
of a weak-jet level.  Thus the PDE representative and the equation used at
the next bootstrap stage refer definitionally to the same child state. -/
def ofSuccessor
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n) (k : Fin 2)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (hatoms : ∀ q, SmoothLinearExpr.AtomsHaveWeakDerivative volume Ueq
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (equationSource w a (k :: (cycles word).directions)))
    (hsource : ∀ x ∈ Ueq,
      SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (equationSource w a (k :: (cycles word).directions)) x =
        (cycles word).nextSource k x)
    (hUeq : IsOpen Ueq)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) Ueq)
    (hn : ∀ x ∈ Ueq, a 0 0 x ≠ 0) :
    NormalInvertedEquation w a
      ((step.succ volume w).state (DirectionWord.cons k word)) Ueq :=
  ofRetained
    (successorLocalEquationFirstJet w a level step cycles hac has hplateau
      word k loadJet gradientJet hatoms hsource)
    hUeq ha hn

/-- The normal-direction specialization used in the pure-normal recursion.
Its retained source is the differentiated source in direction `0`, and its
normal formula is the next pure-normal representative. -/
def ofNormalSuccessor
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (hatoms : ∀ q, SmoothLinearExpr.AtomsHaveWeakDerivative volume Ueq
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (equationSource w a (0 :: (cycles word).directions)))
    (hsource : ∀ x ∈ Ueq,
      SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (equationSource w a (0 :: (cycles word).directions)) x =
        (cycles word).nextSource 0 x)
    (hUeq : IsOpen Ueq)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) Ueq)
    (hn : ∀ x ∈ Ueq, a 0 0 x ≠ 0) :
    NormalInvertedEquation w a
      ((step.succ volume w).state (DirectionWord.cons 0 word)) Ueq :=
  ofSuccessor w a level step cycles hac has hplateau word 0
    loadJet gradientJet hatoms hsource hUeq ha hn

/-- Run one complete finite analytic stage and invert the normal coefficient
for every retained child equation produced by that same stage.  This is the
levelwise form needed by the recursive bootstrap: no child equation is
reconstructed after representatives have been chosen. -/
theorem exists_step_and_successorNormalInvertedEquationsOfSecondReady
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      SecondReadyCycleData w a (level.state word))
    {Ueq : Set Plane}
    (hUeq : IsOpen Ueq)
    (hn : ∀ x ∈ Ueq, a 0 0 x ≠ 0)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ step : { step : Level.Step volume w level patch.V //
        step.cutoff = ψ },
      ∀ child : DirectionWord (n + 1),
        NormalInvertedEquation w a
          ((step.1.succ volume w).state child) Ueq) := by
  rcases exists_step_and_successorLocalEquationFirstJetsOfSecondReady
    w a level patch cycles ψ hψ hψc hψV hψone with
      ⟨step, children⟩
  have ha : ∀ i j, ContDiffOn ℝ 1 (a i j) Ueq := fun i j ↦
    (patch.a_smooth i j).contDiffOn.of_le (by simp)
  exact ⟨⟨step, fun child ↦ ofRetained (children child) hUeq ha hn⟩⟩

/-- One finite analytic stage with both outputs kept: the retained equations
needed for further differentiation and their compactly supported normal-gain
representatives on a common smaller domain. -/
theorem exists_step_equations_and_compactNormalGainOfSecondReady
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      SecondReadyCycleData w a (level.state word))
    {Ueq K V : Set Plane}
    (hUeq : IsOpen Ueq)
    (hn : ∀ x ∈ Ueq, a 0 0 x ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ Ueq)
    (hVU : V ⊆ Ueq) (hVK : V ⊆ K)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ step : { step : Level.Step volume w level patch.V //
        step.cutoff = ψ },
      let state := fun child : DirectionWord (n + 1) ↦
        (step.1.succ volume w).state child
      (∀ child, NormalInvertedEquation w a (state child) Ueq) ×
        CompactNormalGain (DirectionWord (n + 1)) w state V) := by
  rcases exists_step_and_successorNormalInvertedEquationsOfSecondReady
    w a level patch cycles hUeq hn ψ hψ hψc hψV hψone with
      ⟨step, children⟩
  let state := fun child : DirectionWord (n + 1) ↦
    (step.1.succ volume w).state child
  exact ⟨⟨step, children,
    compactNormalGain state children hK hKU hVU hVK⟩⟩

/-- Advance the absolute gradient bridge and, from the very same analytic
step, retain a normal-inverted equation for every child.  The equality in
the bridge component records that these equations live on exactly the new
level, which makes the result suitable as one recursive tower cell. -/
theorem exists_succGradientBridge_and_successorNormalInvertedEquations
    {n : ℕ} {Ueq : Set Plane} (w : Fin 2 → Plane)
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    {baseState : GlobalWeakH2State volume w}
    (bridge : { data : FiniteGradientLevelData n w baseState Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (data.jetData.jet j directions)
          (targetJet j directions) Ueq })
    (hnLevel : 1 ≤ n)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      SecondReadyCycleData w a (bridge.1.level.state word))
    (hUeq : IsOpen Ueq)
    (hnormal : ∀ x ∈ Ueq, a 0 0 x ≠ 0)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ step : { step : Level.Step volume w bridge.1.level patch.V //
        step.cutoff = ψ },
      ({ next : { data : FiniteGradientLevelData (n + 1) w baseState Ueq //
          ∀ j directions, directions.length ≤ 2 →
            Set.EqOn (data.jetData.jet j directions)
              (targetJet j directions) Ueq } //
        next.1.level = step.1.succ volume w }) ×
      (∀ child : DirectionWord (n + 1),
        NormalInvertedEquation w a
          ((step.1.succ volume w).state child) Ueq)) := by
  rcases exists_succGradientBridge_and_successorLocalEquationFirstJets
    w targetJet bridge hnLevel a patch cycles ψ hψ hψc hψV hψone with
      ⟨step, next, children⟩
  have ha : ∀ i j, ContDiffOn ℝ 1 (a i j) Ueq := fun i j ↦
    (patch.a_smooth i j).contDiffOn.of_le (by simp)
  exact ⟨⟨step, next, fun child ↦
    ofRetained (children child) hUeq ha hnormal⟩⟩

end NormalInvertedEquation

end SteklovLean.HalfSpaceLocalEquationNormalInversion

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.normalHessianFormula_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.normalHessianFormula_weak

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.normalHessianFormula_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.normalHessianFormula_ae_eq

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.ofSuccessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.ofSuccessor

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.compactNormal_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.compactNormal_memLp

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.compactNormal_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.compactNormal_weak

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.compactNormalFamily_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.compactNormalFamily_weak

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.compactNormalGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.compactNormalGain

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.ofNormalSuccessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.ofNormalSuccessor

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.exists_step_and_successorNormalInvertedEquationsOfSecondReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.exists_step_and_successorNormalInvertedEquationsOfSecondReady

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.exists_step_equations_and_compactNormalGainOfSecondReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.exists_step_equations_and_compactNormalGainOfSecondReady

/-- info: 'SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.exists_succGradientBridge_and_successorNormalInvertedEquations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation.exists_succGradientBridge_and_successorNormalInvertedEquations
