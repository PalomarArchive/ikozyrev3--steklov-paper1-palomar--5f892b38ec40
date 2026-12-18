module

public import SteklovLean.HalfSpaceLocalEquationNormalInversion
public import SteklovLean.HalfSpaceBoundaryH3FiniteJet
public import SteklovLean.HalfSpaceGlobalWeakH2InteriorApprox
public import SteklovLean.HalfSpaceWeakFirstApprox
public import SteklovLean.HalfSpaceSymmetricWeakSmooth
public import SteklovLean.HalfSpaceSymmetricWeakFiniteJet
public import SteklovLean.LinearWeakHarmonicTransport
public import SteklovLean.SmoothDirectionalLoadJet
public import SteklovLean.WeakDerivChangeOfVariables

@[expose] public section

/-!
# Transport pair-coordinate normal gains to the boundary symmetric jet

The variable-coefficient recursion is most convenient on `ℝ × ℝ`, whereas
the reflection and boundary Sobolev endpoint use `Fin 2 → ℝ`.  This module
uses Mathlib's measure-preserving coordinate equivalence to connect the two
without a Jacobian or a new analytic hypothesis.
-/

noncomputable section

open MeasureTheory Set Function Module
open scoped ContDiff Manifold

namespace SteklovLean.HalfSpacePairNormalGainTransport

open WeakDeriv HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceSymmetricWeakFiniteJet
open HalfSpaceFiniteReflectionSobolev AffineHaarWeakTransport
open HalfSpaceLocalEquationNormalInversion
open HalfSpaceLocalEquationNormalInversion.NormalInvertedEquation
open VariableEllipticWeakJetState
open VariableEllipticWeakJetLevel VariableEllipticWeakJetLevelAssembly

set_option autoImplicit false

abbrev PairPlane := ℝ × ℝ

/-- The canonical linear equivalence from pair coordinates to the function
coordinates used by the half-space boundary API. -/
def pairToArrow : PairPlane ≃L[ℝ] CoordinatePlane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

/-- The pair coordinate basis becomes the half-space coordinate axes. -/
@[simp] theorem pairToArrow_finTwoProd (i : Fin 2) :
    pairToArrow (Basis.finTwoProd ℝ i) = coordinateAxis i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [pairToArrow, Basis.finTwoProd_zero, Basis.finTwoProd_one,
      coordinateAxis]

/-- The canonical pair-to-arrow coordinate equivalence preserves Lebesgue
measure in the forward direction as well. -/
theorem measurePreserving_pairToArrow :
    MeasurePreserving (pairToArrow : PairPlane → CoordinatePlane)
      volume volume := by
  exact (volume_preserving_finTwoArrow ℝ).symm _

/-- Transport a complete pair-coordinate weak `H²` state to the canonical
half-space function coordinates. -/
def transportedState
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ)) :
    GlobalWeakH2State volume coordinateAxis where
  value := state.value ∘ pairToArrow.symm
  gradient := fun i ↦ state.gradient i ∘ pairToArrow.symm
  hessian := fun i j ↦ state.hessian i j ∘ pairToArrow.symm
  value_memLp := state.value_memLp.comp_measurePreserving
    (volume_preserving_finTwoArrow ℝ)
  gradient_memLp := fun i ↦
    (state.gradient_memLp i).comp_measurePreserving
      (volume_preserving_finTwoArrow ℝ)
  hessian_memLp := fun i j ↦
    (state.hessian_memLp i j).comp_measurePreserving
      (volume_preserving_finTwoArrow ℝ)
  first := fun i ↦ by
    simpa only [pairToArrow_finTwoProd] using
      SteklovLean.WeakDerivChangeOfVariables.HasWeakLineDerivAt.comp_continuousLinearEquiv
        pairToArrow measurePreserving_pairToArrow.map_eq (state.first i)
  second := fun i j ↦ by
    simpa only [pairToArrow_finTwoProd] using
      SteklovLean.WeakDerivChangeOfVariables.HasWeakLineDerivAt.comp_continuousLinearEquiv
        pairToArrow measurePreserving_pairToArrow.map_eq (state.second i j)

/-- Compact support survives the canonical pair-to-arrow transport. -/
theorem transportedState_value_hasCompactSupport
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (hcompact : HasCompactSupport state.value) :
    HasCompactSupport (transportedState state).value :=
  hcompact.comp_isClosedEmbedding
    pairToArrow.symm.toHomeomorph.isClosedEmbedding

theorem transportedState_gradient_hasCompactSupport
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (hcompact : ∀ i, HasCompactSupport (state.gradient i)) (i : Fin 2) :
    HasCompactSupport ((transportedState state).gradient i) :=
  (hcompact i).comp_isClosedEmbedding
    pairToArrow.symm.toHomeomorph.isClosedEmbedding

theorem transportedState_hessian_hasCompactSupport
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (hcompact : ∀ i j, HasCompactSupport (state.hessian i j))
    (i j : Fin 2) :
    HasCompactSupport ((transportedState state).hessian i j) :=
  (hcompact i j).comp_isClosedEmbedding
    pairToArrow.symm.toHomeomorph.isClosedEmbedding

/-- A compactly localized pair-coordinate first jet transports to the
canonical arrow-coordinate half-plane approximation.  This is the
first-order analogue of `transportedState`, with the cutoff Leibniz terms
kept explicitly. -/
def transportedLocalFirstApprox
    {f : PairPlane → ℝ} {g : Fin 2 → PairPlane → ℝ} {U : Set PairPlane}
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i)
      (Basis.finTwoProd ℝ i) U)
    (ψ : PairPlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    HalfSpaceWeakFirstApprox.Approx
      ((fun x ↦ ψ x * f x) ∘ pairToArrow.symm)
      (fun i ↦ (fun x ↦ ψ x * g i x +
        f x * fderiv ℝ ψ x (Basis.finTwoProd ℝ i)) ∘ pairToArrow.symm) := by
  have hglobal (i : Fin 2) := (H i).mul_smooth_global hψ hψc hψU
  have hvalue : MemLp ((fun x ↦ ψ x * f x) ∘ pairToArrow.symm) 2 volume :=
    (hglobal 0).1.comp_measurePreserving (volume_preserving_finTwoArrow ℝ)
  have hfirst (i : Fin 2) : MemLp
      ((fun x ↦ ψ x * g i x +
        f x * fderiv ℝ ψ x (Basis.finTwoProd ℝ i)) ∘ pairToArrow.symm)
      2 volume :=
    (hglobal i).2.1.comp_measurePreserving (volume_preserving_finTwoArrow ℝ)
  have hweak (i : Fin 2) : HasWeakLineDerivAt volume
      ((fun x ↦ ψ x * f x) ∘ pairToArrow.symm)
      ((fun x ↦ ψ x * g i x +
        f x * fderiv ℝ ψ x (Basis.finTwoProd ℝ i)) ∘ pairToArrow.symm)
      (coordinateAxis i) := by
    simpa only [pairToArrow_finTwoProd] using
      SteklovLean.WeakDerivChangeOfVariables.HasWeakLineDerivAt.comp_continuousLinearEquiv
        pairToArrow measurePreserving_pairToArrow.map_eq (hglobal i).2.2
  have hvalueCompact : HasCompactSupport
      ((fun x ↦ ψ x * f x) ∘ pairToArrow.symm) :=
    hψc.mul_right.comp_isClosedEmbedding
      pairToArrow.symm.toHomeomorph.isClosedEmbedding
  have hindicatorCompact : HasCompactSupport
      (upperHalfPlane.indicator
        ((fun x ↦ ψ x * f x) ∘ pairToArrow.symm)) := by
    apply hvalueCompact.mono
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    by_contra hzero
    by_cases hupper : x ∈ upperHalfPlane
    · rw [indicator_of_mem hupper] at hx
      exact hx hzero
    · rw [indicator_of_notMem hupper] at hx
      exact hx rfl
  exact HalfSpaceWeakFirstApprox.approx
    (hvalue.restrict upperHalfPlane)
    (fun i ↦ (hfirst i).restrict upperHalfPlane)
    (fun i ↦ (hweak i).toOn) hindicatorCompact

/-- At the newest level of a coupled gradient tower, the gradient of each
actual successor state agrees on the cutoff plateau with the corresponding
top absolute-jet representative. -/
theorem successorState_gradient_eqOn_top
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord (m + 1)) (j : Fin 2) :
    Set.EqOn
      (((step.succ volume (Basis.finTwoProd ℝ)).state word).gradient j)
      (tower.jetData.jet j word.1) U := by
  rw [← DirectionWord.cons_head_tail word]
  intro x hx
  calc
    ((step.succ volume (Basis.finTwoProd ℝ)).state
          (DirectionWord.cons (DirectionWord.head word)
            (DirectionWord.tail word))).gradient j x =
        (tower.level.state (DirectionWord.tail word)).hessian j
          (DirectionWord.head word) x :=
      step.succ_gradient_on_plateau volume (Basis.finTwoProd ℝ)
        (DirectionWord.tail word) (DirectionWord.head word) j
          (hplateau x hx)
    _ = tower.jetData.jet j
          (DirectionWord.head word :: (DirectionWord.tail word).1) x :=
      congrFun (tower.top_hessian_eq j (DirectionWord.head word)
        (DirectionWord.tail word).1 (DirectionWord.tail word).2).symm x

/-- The same top-state alignment after the exact pair-to-arrow coordinate
transport used by the boundary symmetric jet. -/
theorem transportedSuccessorState_gradient_eqOn_top
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord (m + 1)) (j : Fin 2) :
    Set.EqOn
      (((step.succ volume (Basis.finTwoProd ℝ)).state word).gradient j ∘
        pairToArrow.symm)
      (tower.jetData.jet j word.1 ∘ pairToArrow.symm)
      (pairToArrow '' U) := by
  rintro y ⟨x, hx, rfl⟩
  simpa using successorState_gradient_eqOn_top tower step hplateau word j hx

/-- A canonical ordered word of length `m + 1` with exactly `k` normal
directions.  It selects the parent of symmetric slot `k.succ` at order
`m + 2`; all normal directions are placed first because the symmetric jet
has already proved independence of their ordering. -/
def symmetricTailDirections (m : ℕ) (k : Fin (m + 2)) : List (Fin 2) :=
  List.replicate k.val 0 ++ List.replicate (m + 1 - k.val) 1

@[simp] theorem symmetricTailDirections_length
    (m : ℕ) (k : Fin (m + 2)) :
    (symmetricTailDirections m k).length = m + 1 := by
  simp [symmetricTailDirections]
  omega

@[simp] theorem symmetricTailDirections_normalCount
    (m : ℕ) (k : Fin (m + 2)) :
    normalCount (symmetricTailDirections m k) = k.val := by
  rw [normalCount, symmetricTailDirections, List.count_append,
    List.count_replicate_self,
    List.count_eq_zero_of_not_mem (by simp :
      (0 : Fin 2) ∉ List.replicate (m + 1 - k.val) 1)]
  simp

/-- The canonical absolute-tower word selecting the symmetric normal tail. -/
def symmetricTailWord (m : ℕ) (k : Fin (m + 2)) : DirectionWord (m + 1) :=
  ⟨symmetricTailDirections m k, symmetricTailDirections_length m k⟩

@[simp] theorem symmetricTailDirections_next_zero (m : ℕ) :
    symmetricTailDirections (m + 1) (0 : Fin (m + 3)) =
      1 :: symmetricTailDirections m 0 := by
  simp [symmetricTailDirections, List.replicate_succ]

@[simp] theorem symmetricTailDirections_next_succ
    (m : ℕ) (k : Fin (m + 2)) :
    symmetricTailDirections (m + 1) k.succ =
      0 :: symmetricTailDirections m k := by
  have hsub : m + 1 + 1 - (k.val + 1) = m + 1 - k.val := by omega
  simp [symmetricTailDirections, List.replicate_succ, hsub]

/-- If the finite absolute jet is almost everywhere locally identified with the symmetric jet
on the canonical word, the actual successor state has exactly the parent
reading required by the normal-tail promotion.  This is the local statement:
no equality of globally chosen Sobolev representatives is assumed. -/
theorem transportedSymmetricTailState_gradient_eqOn_slot
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V))
    (hVU : V ⊆ U)
    (halign : ∀ k : Fin (m + 2), ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 0 (symmetricTailWord m k).1 x =
        data.slot (m + 2) k.succ (pairToArrow x))
    (k : Fin (m + 2)) :
    ∀ᵐ y ∂volume, y ∈ pairToArrow '' V →
      (((step.succ volume (Basis.finTwoProd ℝ)).state
          (symmetricTailWord m k)).gradient 0 ∘ pairToArrow.symm) y =
        data.slot (m + 2) k.succ y := by
  have hlocal : ∀ᵐ x ∂volume, x ∈ V →
      ((step.succ volume (Basis.finTwoProd ℝ)).state
          (symmetricTailWord m k)).gradient 0 x =
        data.slot (m + 2) k.succ (pairToArrow x) := by
    filter_upwards [halign k] with x hx
    intro hxV
    calc
      ((step.succ volume (Basis.finTwoProd ℝ)).state
          (symmetricTailWord m k)).gradient 0 x =
          tower.jetData.jet 0 (symmetricTailWord m k).1 x :=
        successorState_gradient_eqOn_top tower step hplateau
          (symmetricTailWord m k) 0 (hVU hxV)
      _ = data.slot (m + 2) k.succ (pairToArrow x) := hx hxV
  have hp : MeasurePreserving
      (pairToArrow.symm : CoordinatePlane → PairPlane) volume volume := by
    exact volume_preserving_finTwoArrow ℝ
  have hpull := hp.quasiMeasurePreserving.ae hlocal
  filter_upwards [hpull] with y hy
  intro hyV
  rcases hyV with ⟨x, hx, rfl⟩
  simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    using hy hx

/-- The all-tangential selected child's tangential gradient is the pure
tangential top slot, after the same plateau and measure-preserving transport.
This is the energy-side counterpart of the normal-tail alignment. -/
theorem transportedPureTangentialState_gradient_eqOn_slot
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V))
    (hVU : V ⊆ U)
    (hpure : ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 1 (symmetricTailWord m 0).1 x =
        data.slot (m + 2) 0 (pairToArrow x)) :
    ∀ᵐ y ∂volume, y ∈ pairToArrow '' V →
      (((step.succ volume (Basis.finTwoProd ℝ)).state
          (symmetricTailWord m 0)).gradient 1 ∘ pairToArrow.symm) y =
        data.slot (m + 2) 0 y := by
  have hlocal : ∀ᵐ x ∂volume, x ∈ V →
      ((step.succ volume (Basis.finTwoProd ℝ)).state
          (symmetricTailWord m 0)).gradient 1 x =
        data.slot (m + 2) 0 (pairToArrow x) := by
    filter_upwards [hpure] with x hx
    intro hxV
    calc
      ((step.succ volume (Basis.finTwoProd ℝ)).state
          (symmetricTailWord m 0)).gradient 1 x =
          tower.jetData.jet 1 (symmetricTailWord m 0).1 x :=
        successorState_gradient_eqOn_top tower step hplateau
          (symmetricTailWord m 0) 1 (hVU hxV)
      _ = data.slot (m + 2) 0 (pairToArrow x) := hx hxV
  have hp : MeasurePreserving
      (pairToArrow.symm : CoordinatePlane → PairPlane) volume volume := by
    exact volume_preserving_finTwoArrow ℝ
  have hpull := hp.quasiMeasurePreserving.ae hlocal
  filter_upwards [hpull] with y hy
  intro hyV
  rcases hyV with ⟨x, hx, rfl⟩
  simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    using hy hx

/-- Select from a complete successor level precisely the states whose next
normal derivatives form the symmetric tail. -/
def symmetricTailState
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W) :
    Fin (m + 2) → GlobalWeakH2State volume (Basis.finTwoProd ℝ) :=
  fun k ↦ (step.succ volume (Basis.finTwoProd ℝ)).state
    (symmetricTailWord m k)

/-- The selected all-tangential child whose two Hessian entries supply the
energy-side seeds of the next symmetric layer. -/
def pureTangentialState
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W) :
    GlobalWeakH2State volume (Basis.finTwoProd ℝ) :=
  symmetricTailState tower step 0

/-- Read one Hessian entry of a pair-coordinate state in boundary function
coordinates. -/
def transportedStateHessian
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (j i : Fin 2) : CoordinatePlane → ℝ :=
  state.hessian j i ∘ pairToArrow.symm

theorem transportedStateHessian_memLp
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (j i : Fin 2) :
    MemLp (transportedStateHessian state j i) 2 volume := by
  exact (state.hessian_memLp j i).comp_measurePreserving
    (volume_preserving_finTwoArrow ℝ)

/-- Canonical pure-tangential successor representative from the selected
all-tangential H² state. -/
def canonicalTangentialSeed
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W) :
    CoordinatePlane → ℝ :=
  transportedStateHessian (pureTangentialState tower step) 1 1

/-- Canonical first-normal successor representative from the selected
all-tangential H² state. -/
def canonicalFirstNormalSeed
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W) :
    CoordinatePlane → ℝ :=
  transportedStateHessian (pureTangentialState tower step) 0 1

theorem canonicalTangentialSeed_memLp
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W) :
    MemLp (canonicalTangentialSeed tower step) 2 volume :=
  transportedStateHessian_memLp (pureTangentialState tower step) 1 1

theorem canonicalFirstNormalSeed_memLp
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W) :
    MemLp (canonicalFirstNormalSeed tower step) 2 volume :=
  transportedStateHessian_memLp (pureTangentialState tower step) 0 1

/-- The canonical tangential Hessian is the weak tangential derivative of
the pure-tangential symmetric parent. -/
theorem canonicalTangentialSeed_weak
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V))
    (hVU : V ⊆ U)
    (hpure : ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 1 (symmetricTailWord m 0).1 x =
        data.slot (m + 2) 0 (pairToArrow x)) :
    HasWeakLineDerivAtOnLocallyL2 volume (data.slot (m + 2) 0)
      (canonicalTangentialSeed tower step) (coordinateAxis 1)
      (pairToArrow '' V) := by
  let state := pureTangentialState tower step
  have Hpair := stateSecond_on (Basis.finTwoProd ℝ) state V 1 1
  have H := LinearWeakHarmonicTransport.weak_graph volume volume pairToArrow Hpair
  rw [pairToArrow_finTwoProd] at H
  simpa [state, canonicalTangentialSeed, pureTangentialState,
      transportedStateHessian, pairToArrow_finTwoProd] using
    H.congr_ae_on
      (transportedPureTangentialState_gradient_eqOn_slot
        tower step hplateau data hVU hpure)
      (.of_forall fun _ _ ↦ rfl)

/-- Mixed weak-derivative commutation makes the canonical `01` Hessian the
weak normal derivative of the same pure-tangential parent. -/
theorem canonicalFirstNormalSeed_weak
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V))
    (hVU : V ⊆ U)
    (hpure : ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 1 (symmetricTailWord m 0).1 x =
        data.slot (m + 2) 0 (pairToArrow x)) :
    HasWeakLineDerivAtOnLocallyL2 volume (data.slot (m + 2) 0)
      (canonicalFirstNormalSeed tower step) (coordinateAxis 0)
      (pairToArrow '' V) := by
  let state := pureTangentialState tower step
  have Hglobal := VariableEllipticDifferentiatedWeakEquation.mixedDerivative
    (Basis.finTwoProd ℝ) state.gradient state.hessian
      state.first state.second 1 0
  have Hpair : HasWeakLineDerivAtOnLocallyL2 volume
      (state.gradient 1) (state.hessian 0 1)
      (Basis.finTwoProd ℝ 0) V := by
    refine ⟨Hglobal.toOn, ?_⟩
    intro K _hK _hKV
    exact ⟨(state.gradient_memLp 1).restrict K,
      (state.hessian_memLp 0 1).restrict K⟩
  have H := LinearWeakHarmonicTransport.weak_graph volume volume pairToArrow Hpair
  rw [pairToArrow_finTwoProd] at H
  simpa [state, canonicalFirstNormalSeed, pureTangentialState,
      transportedStateHessian, pairToArrow_finTwoProd] using
    H.congr_ae_on
      (transportedPureTangentialState_gradient_eqOn_slot
        tower step hplateau data hVU hpure)
      (.of_forall fun _ _ ↦ rfl)

/-- Reindex a full successor-level normal gain by the canonical symmetric
tail words.  No representative is reconstructed. -/
def symmetricTailGain
    {m : ℕ} {U W V : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (gain : CompactNormalGain (DirectionWord (m + 1))
      (Basis.finTwoProd ℝ)
      ((step.succ volume (Basis.finTwoProd ℝ)).state) V) :
    CompactNormalGain (Fin (m + 2)) (Basis.finTwoProd ℝ)
      (symmetricTailState tower step) V where
  representative := fun k ↦ gain.representative (symmetricTailWord m k)
  memLp := fun k ↦ gain.memLp (symmetricTailWord m k)
  weak := fun k ↦ gain.weak (symmetricTailWord m k)

/-- A normal gain represents the state's stored pure-normal Hessian almost
everywhere on an open working domain.  This follows from uniqueness of local
weak derivatives and is the equality strength that survives recursion. -/
theorem compactNormalGain_representative_ae_eq_hessian
    {iota : Type*} {V : Set PairPlane}
    (state : iota → GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain iota (Basis.finTwoProd ℝ) state V)
    (hV : IsOpen V) (i : iota) :
    ∀ᵐ x ∂volume, x ∈ V →
      gain.representative i x = (state i).hessian 0 0 x :=
  (gain.weak i).unique_on hV
    (stateSecond_on (Basis.finTwoProd ℝ) (state i) V 0 0)

/-- At the following coupled level, the first canonical tail slot is the
mixed Hessian of the all-tangential selected parent. -/
theorem successorFiniteJet_symmetricTail_zero
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    (tower.succ step hplateau).jetData.jet 0
        (symmetricTailWord (m + 1) 0).1 =
      ((step.succ volume (Basis.finTwoProd ℝ)).state
        (symmetricTailWord m 0)).hessian 0 1 := by
  have H := (tower.succ step hplateau).top_hessian_eq 0 1
    (symmetricTailDirections m 0) (symmetricTailDirections_length m 0)
  have hlevel : (tower.succ step hplateau).level =
      step.succ volume (Basis.finTwoProd ℝ) := rfl
  rw [hlevel] at H
  simpa only [symmetricTailWord, symmetricTailDirections_next_zero] using H

/-- The pure-tangential absolute slot at the following level is the `11`
Hessian entry of the selected all-tangential parent. -/
theorem successorFiniteJet_pureTangential
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    (tower.succ step hplateau).jetData.jet 1
        (symmetricTailWord (m + 1) 0).1 =
      ((step.succ volume (Basis.finTwoProd ℝ)).state
        (symmetricTailWord m 0)).hessian 1 1 := by
  have H := (tower.succ step hplateau).top_hessian_eq 1 1
    (symmetricTailDirections m 0) (symmetricTailDirections_length m 0)
  have hlevel : (tower.succ step hplateau).level =
      step.succ volume (Basis.finTwoProd ℝ) := rfl
  rw [hlevel] at H
  simpa only [symmetricTailWord, symmetricTailDirections_next_zero] using H

/-- Every remaining canonical tail slot at the following coupled level is
the pure-normal Hessian of the preceding selected parent. -/
theorem successorFiniteJet_symmetricTail_succ
    {m : ℕ} {U W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (k : Fin (m + 2)) :
    (tower.succ step hplateau).jetData.jet 0
        (symmetricTailWord (m + 1) k.succ).1 =
      ((step.succ volume (Basis.finTwoProd ℝ)).state
        (symmetricTailWord m k)).hessian 0 0 := by
  have H := (tower.succ step hplateau).top_hessian_eq 0 0
    (symmetricTailDirections m k) (symmetricTailDirections_length m k)
  have hlevel : (tower.succ step hplateau).level =
      step.succ volume (Basis.finTwoProd ℝ) := rfl
  rw [hlevel] at H
  simpa only [symmetricTailWord, symmetricTailDirections_next_succ] using H

/-- Read a compact normal representative in half-space function
coordinates. -/
def transportedRepresentative
    {ι : Type*} {V : Set PairPlane}
    (state : ι → GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain ι (Basis.finTwoProd ℝ) state V)
    (i : ι) : CoordinatePlane → ℝ :=
  gain.representative i ∘ pairToArrow.symm

/-- Exact volume preservation transports the global L² bound. -/
theorem transportedRepresentative_memLp
    {ι : Type*} {V : Set PairPlane}
    (state : ι → GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain ι (Basis.finTwoProd ℝ) state V)
    (i : ι) :
    MemLp (transportedRepresentative state gain i) 2 volume := by
  have hp : MeasurePreserving
      (pairToArrow.symm : CoordinatePlane → PairPlane) volume volume := by
    exact volume_preserving_finTwoArrow ℝ
  exact (gain.memLp i).comp_measurePreserving hp

/-- The weak normal links transport to `coordinateAxis 0` on the exact image
of the pair-coordinate domain. -/
theorem transportedRepresentative_weak
    {ι : Type*} {V : Set PairPlane}
    (state : ι → GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain ι (Basis.finTwoProd ℝ) state V)
    (i : ι) :
    HasWeakLineDerivAtOnLocallyL2 volume
      ((state i).gradient 0 ∘ pairToArrow.symm)
      (transportedRepresentative state gain i) (coordinateAxis 0)
      (pairToArrow '' V) := by
  simpa only [transportedRepresentative, pairToArrow_finTwoProd] using
    LinearWeakHarmonicTransport.weak_graph volume volume pairToArrow
      (gain.weak i)

/-- Append the transported normal-chain representatives after the one new
pure-tangential representative. -/
def successorLayer
    {depth : ℕ} {V : Set PairPlane}
    (state : Fin (depth + 1) →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin (depth + 1))
      (Basis.finTwoProd ℝ) state V)
    (tangent : CoordinatePlane → ℝ) :
    Fin (depth + 2) → CoordinatePlane → ℝ :=
  Fin.cases tangent (transportedRepresentative state gain)

@[simp] theorem successorLayer_zero
    {depth : ℕ} {V : Set PairPlane}
    (state : Fin (depth + 1) →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin (depth + 1))
      (Basis.finTwoProd ℝ) state V)
    (tangent : CoordinatePlane → ℝ) :
    successorLayer state gain tangent 0 = tangent := rfl

@[simp] theorem successorLayer_succ
    {depth : ℕ} {V : Set PairPlane}
    (state : Fin (depth + 1) →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin (depth + 1))
      (Basis.finTwoProd ℝ) state V)
    (tangent : CoordinatePlane → ℝ) (k : Fin (depth + 1)) :
    successorLayer state gain tangent k.succ =
      transportedRepresentative state gain k := rfl

/-- Promote a symmetric boundary jet from exactly the two analytic outputs
of the corrected Dirichlet induction: one pure-tangential weak derivative
and the transported compact normal PDE chain. -/
def promoteWithCompactNormalGain
    {depth : ℕ} {V : Set PairPlane}
    (data : SymmetricUpperWeakFiniteJet depth (pairToArrow '' V))
    (state : Fin (depth + 1) →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin (depth + 1))
      (Basis.finTwoProd ℝ) state V)
    (hparent : ∀ k,
      ∀ᵐ x ∂volume, x ∈ pairToArrow '' V →
        ((state k).gradient 0 ∘ pairToArrow.symm) x = data.slot depth k x)
    (tangent : CoordinatePlane → ℝ)
    (htangentLp : MemLp tangent 2 volume)
    (htangent : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth 0) tangent (coordinateAxis 1) (pairToArrow '' V)) :
    SymmetricUpperWeakFiniteJet (depth + 1) (pairToArrow '' V) := by
  apply data.promoteWithPureTangentialNormal
    (successorLayer state gain tangent)
  · intro k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · exact htangentLp.restrict upperHalfPlane
    · exact (transportedRepresentative_memLp state gain i).restrict
        upperHalfPlane
  · simpa only [successorLayer_zero] using htangent
  · intro k
    have H := transportedRepresentative_weak state gain k
    exact H.congr_ae_on (hparent k) (.of_forall fun _ _ ↦ rfl)

@[simp] theorem promoteWithCompactNormalGain_slot_top
    {depth : ℕ} {V : Set PairPlane}
    (data : SymmetricUpperWeakFiniteJet depth (pairToArrow '' V))
    (state : Fin (depth + 1) →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin (depth + 1))
      (Basis.finTwoProd ℝ) state V)
    (hparent : ∀ k,
      ∀ᵐ x ∂volume, x ∈ pairToArrow '' V →
        ((state k).gradient 0 ∘ pairToArrow.symm) x = data.slot depth k x)
    (tangent : CoordinatePlane → ℝ)
    (htangentLp : MemLp tangent 2 volume)
    (htangent : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth 0) tangent (coordinateAxis 1) (pairToArrow '' V))
    (k : Fin (depth + 2)) :
    (promoteWithCompactNormalGain data state gain hparent tangent
        htangentLp htangent).slot (depth + 1) k =
      successorLayer state gain tangent k := by
  simp [promoteWithCompactNormalGain]

/-- The corrected Dirichlet successor layer: boundary energy supplies the
new pure-tangential component and the first normal component, while normal
PDE inversion supplies only the remaining tail. -/
def successorLayerFromTangentialSeed
    {depth : ℕ} {V : Set PairPlane}
    (state : Fin depth →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin depth)
      (Basis.finTwoProd ℝ) state V)
    (tangent normalSeed : CoordinatePlane → ℝ) :
    Fin (depth + 2) → CoordinatePlane → ℝ :=
  Fin.cons tangent (Fin.cons normalSeed
    (transportedRepresentative state gain))

@[simp] theorem successorLayerFromTangentialSeed_zero
    {depth : ℕ} {V : Set PairPlane}
    (state : Fin depth →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin depth)
      (Basis.finTwoProd ℝ) state V)
    (tangent normalSeed : CoordinatePlane → ℝ) :
    successorLayerFromTangentialSeed state gain tangent normalSeed 0 =
      tangent := by
  simp [successorLayerFromTangentialSeed]

@[simp] theorem successorLayerFromTangentialSeed_one
    {depth : ℕ} {V : Set PairPlane}
    (state : Fin depth →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin depth)
      (Basis.finTwoProd ℝ) state V)
    (tangent normalSeed : CoordinatePlane → ℝ) :
    successorLayerFromTangentialSeed state gain tangent normalSeed
        (Fin.succ 0) = normalSeed := by
  simp [successorLayerFromTangentialSeed]

@[simp] theorem successorLayerFromTangentialSeed_succ_succ
    {depth : ℕ} {V : Set PairPlane}
    (state : Fin depth →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin depth)
      (Basis.finTwoProd ℝ) state V)
    (tangent normalSeed : CoordinatePlane → ℝ) (k : Fin depth) :
    successorLayerFromTangentialSeed state gain tangent normalSeed
        k.succ.succ = transportedRepresentative state gain k := by
  simp [successorLayerFromTangentialSeed]

/-- Promote by the mathematically correct boundary induction: the zero-trace
energy estimate supplies the tangent and first-normal seed, and the retained
differentiated equations supply the normal tail starting at parent component
one. -/
def promoteWithTangentialSeedAndCompactNormalTail
    {depth : ℕ} {V : Set PairPlane}
    (data : SymmetricUpperWeakFiniteJet depth (pairToArrow '' V))
    (state : Fin depth →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin depth)
      (Basis.finTwoProd ℝ) state V)
    (hparent : ∀ k,
      ∀ᵐ x ∂volume, x ∈ pairToArrow '' V →
        ((state k).gradient 0 ∘ pairToArrow.symm) x =
          data.slot depth k.succ x)
    (tangent normalSeed : CoordinatePlane → ℝ)
    (htangentLp : MemLp tangent 2 volume)
    (hnormalSeedLp : MemLp normalSeed 2 volume)
    (htangent : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth 0) tangent (coordinateAxis 1) (pairToArrow '' V))
    (hnormalSeed : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth 0) normalSeed (coordinateAxis 0)
        (pairToArrow '' V)) :
    SymmetricUpperWeakFiniteJet (depth + 1) (pairToArrow '' V) := by
  apply data.promoteWithPureTangentialNormal
    (successorLayerFromTangentialSeed state gain tangent normalSeed)
  · intro k
    refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun i ↦ ?_) k) k
    · exact htangentLp.restrict upperHalfPlane
    · exact hnormalSeedLp.restrict upperHalfPlane
    · exact (transportedRepresentative_memLp state gain i).restrict
        upperHalfPlane
  · simpa only [successorLayerFromTangentialSeed_zero] using htangent
  · intro k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simpa only [successorLayerFromTangentialSeed_one] using hnormalSeed
    · have H := transportedRepresentative_weak state gain i
      exact H.congr_ae_on (hparent i) (.of_forall fun _ _ ↦ rfl)

@[simp] theorem promoteWithTangentialSeedAndCompactNormalTail_slot_top
    {depth : ℕ} {V : Set PairPlane}
    (data : SymmetricUpperWeakFiniteJet depth (pairToArrow '' V))
    (state : Fin depth →
      GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gain : CompactNormalGain (Fin depth)
      (Basis.finTwoProd ℝ) state V)
    (hparent : ∀ k,
      ∀ᵐ x ∂volume, x ∈ pairToArrow '' V →
        ((state k).gradient 0 ∘ pairToArrow.symm) x =
          data.slot depth k.succ x)
    (tangent normalSeed : CoordinatePlane → ℝ)
    (htangentLp : MemLp tangent 2 volume)
    (hnormalSeedLp : MemLp normalSeed 2 volume)
    (htangent : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth 0) tangent (coordinateAxis 1) (pairToArrow '' V))
    (hnormalSeed : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth 0) normalSeed (coordinateAxis 0)
        (pairToArrow '' V))
    (k : Fin (depth + 2)) :
    (promoteWithTangentialSeedAndCompactNormalTail data state gain hparent
        tangent normalSeed htangentLp hnormalSeedLp htangent hnormalSeed).slot
          (depth + 1) k =
      successorLayerFromTangentialSeed state gain tangent normalSeed k := by
  simp [promoteWithTangentialSeedAndCompactNormalTail]

/-- Promote one symmetric layer directly from a coupled absolute tower and
the normal gains for its complete successor level.  Canonical symmetric-tail
words and plateau equality discharge the former per-state `hparent`
obligation; the only semantic alignment left is between the absolute finite
jet and the already constructed symmetric slots on the smaller domain. -/
def promoteWithAbsoluteTowerNormalTail
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V))
    (hVU : V ⊆ U)
    (halign : ∀ k : Fin (m + 2), ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 0 (symmetricTailWord m k).1 x =
        data.slot (m + 2) k.succ (pairToArrow x))
    (gain : CompactNormalGain (DirectionWord (m + 1))
      (Basis.finTwoProd ℝ)
      ((step.succ volume (Basis.finTwoProd ℝ)).state) V)
    (tangent normalSeed : CoordinatePlane → ℝ)
    (htangentLp : MemLp tangent 2 volume)
    (hnormalSeedLp : MemLp normalSeed 2 volume)
    (htangent : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot (m + 2) 0) tangent (coordinateAxis 1)
        (pairToArrow '' V))
    (hnormalSeed : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot (m + 2) 0) normalSeed (coordinateAxis 0)
        (pairToArrow '' V)) :
    SymmetricUpperWeakFiniteJet ((m + 2) + 1) (pairToArrow '' V) :=
  promoteWithTangentialSeedAndCompactNormalTail data
    (symmetricTailState tower step) (symmetricTailGain tower step gain)
    (fun k ↦ transportedSymmetricTailState_gradient_eqOn_slot
      tower step hplateau data hVU halign k)
    tangent normalSeed htangentLp hnormalSeedLp htangent hnormalSeed

@[simp] theorem promoteWithAbsoluteTowerNormalTail_slot_top
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V))
    (hVU : V ⊆ U)
    (halign : ∀ k : Fin (m + 2), ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 0 (symmetricTailWord m k).1 x =
        data.slot (m + 2) k.succ (pairToArrow x))
    (gain : CompactNormalGain (DirectionWord (m + 1))
      (Basis.finTwoProd ℝ)
      ((step.succ volume (Basis.finTwoProd ℝ)).state) V)
    (tangent normalSeed : CoordinatePlane → ℝ)
    (htangentLp : MemLp tangent 2 volume)
    (hnormalSeedLp : MemLp normalSeed 2 volume)
    (htangent : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot (m + 2) 0) tangent (coordinateAxis 1)
        (pairToArrow '' V))
    (hnormalSeed : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot (m + 2) 0) normalSeed (coordinateAxis 0)
        (pairToArrow '' V))
    (k : Fin ((m + 2) + 2)) :
    (promoteWithAbsoluteTowerNormalTail tower step hplateau data hVU
      halign gain tangent normalSeed htangentLp hnormalSeedLp htangent
      hnormalSeed).slot ((m + 2) + 1) k =
      successorLayerFromTangentialSeed (symmetricTailState tower step)
        (symmetricTailGain tower step gain) tangent normalSeed k := by
  exact promoteWithTangentialSeedAndCompactNormalTail_slot_top data
    (symmetricTailState tower step) (symmetricTailGain tower step gain)
    (fun i ↦ transportedSymmetricTailState_gradient_eqOn_slot
      tower step hplateau data hVU halign i)
    tangent normalSeed htangentLp hnormalSeedLp htangent hnormalSeed k

/-- The local absolute/symmetric alignment is preserved by one assembled
promotion step.  The energy-provided first normal seed must be identified
with the selected mixed Hessian.  Every deeper normal slot is identified
automatically by weak-derivative uniqueness for `CompactNormalGain`. -/
theorem promoteWithAbsoluteTowerNormalTail_alignment
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V))
    (hVU : V ⊆ U) (hV : IsOpen V)
    (halign : ∀ k : Fin (m + 2), ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 0 (symmetricTailWord m k).1 x =
        data.slot (m + 2) k.succ (pairToArrow x))
    (gain : CompactNormalGain (DirectionWord (m + 1))
      (Basis.finTwoProd ℝ)
      ((step.succ volume (Basis.finTwoProd ℝ)).state) V)
    (tangent normalSeed : CoordinatePlane → ℝ)
    (htangentLp : MemLp tangent 2 volume)
    (hnormalSeedLp : MemLp normalSeed 2 volume)
    (htangent : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot (m + 2) 0) tangent (coordinateAxis 1)
        (pairToArrow '' V))
    (hnormalSeed : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot (m + 2) 0) normalSeed (coordinateAxis 0)
        (pairToArrow '' V))
    (hnormalSeedState : ∀ᵐ x ∂volume, x ∈ V →
      ((step.succ volume (Basis.finTwoProd ℝ)).state
          (symmetricTailWord m 0)).hessian 0 1 x =
        normalSeed (pairToArrow x)) :
    ∀ k : Fin (m + 3), ∀ᵐ x ∂volume, x ∈ V →
      (tower.succ step hplateau).jetData.jet 0
          (symmetricTailWord (m + 1) k).1 x =
        (promoteWithAbsoluteTowerNormalTail tower step hplateau data hVU
          halign gain tangent normalSeed htangentLp hnormalSeedLp htangent
          hnormalSeed).slot ((m + 2) + 1) k.succ (pairToArrow x) := by
  intro k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · filter_upwards [hnormalSeedState] with x hx
    intro hxV
    calc
      (tower.succ step hplateau).jetData.jet 0
          (symmetricTailWord (m + 1) 0).1 x =
          ((step.succ volume (Basis.finTwoProd ℝ)).state
            (symmetricTailWord m 0)).hessian 0 1 x :=
        congrFun (successorFiniteJet_symmetricTail_zero
          tower step hplateau) x
      _ = normalSeed (pairToArrow x) := hx hxV
      _ = (promoteWithAbsoluteTowerNormalTail tower step hplateau data hVU
          halign gain tangent normalSeed htangentLp hnormalSeedLp htangent
          hnormalSeed).slot ((m + 2) + 1) (0 : Fin (m + 3)).succ
            (pairToArrow x) := by
        rw [promoteWithAbsoluteTowerNormalTail_slot_top]
        exact congrFun (successorLayerFromTangentialSeed_one
          (symmetricTailState tower step) (symmetricTailGain tower step gain)
          tangent normalSeed).symm (pairToArrow x)
  · have hgain := compactNormalGain_representative_ae_eq_hessian
        ((step.succ volume (Basis.finTwoProd ℝ)).state) gain hV
        (symmetricTailWord m i)
    filter_upwards [hgain] with x hx
    intro hxV
    calc
      (tower.succ step hplateau).jetData.jet 0
          (symmetricTailWord (m + 1) i.succ).1 x =
          ((step.succ volume (Basis.finTwoProd ℝ)).state
            (symmetricTailWord m i)).hessian 0 0 x :=
        congrFun (successorFiniteJet_symmetricTail_succ
          tower step hplateau i) x
      _ = gain.representative (symmetricTailWord m i) x := (hx hxV).symm
      _ = (promoteWithAbsoluteTowerNormalTail tower step hplateau data hVU
          halign gain tangent normalSeed htangentLp hnormalSeedLp htangent
          hnormalSeed).slot ((m + 2) + 1) i.succ.succ
            (pairToArrow x) := by
        rw [promoteWithAbsoluteTowerNormalTail_slot_top]
        rw [successorLayerFromTangentialSeed_succ_succ]
        simp [symmetricTailGain, transportedRepresentative]

/-- Fully canonical one-step promotion.  Both energy-side representatives
are read from the selected all-tangential successor state, so only the two
absolute/symmetric gradient alignments and the PDE normal gain remain as
inputs. -/
def promoteWithAbsoluteTowerCanonicalSeeds
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V))
    (hVU : V ⊆ U)
    (halign : ∀ k : Fin (m + 2), ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 0 (symmetricTailWord m k).1 x =
        data.slot (m + 2) k.succ (pairToArrow x))
    (hpure : ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 1 (symmetricTailWord m 0).1 x =
        data.slot (m + 2) 0 (pairToArrow x))
    (gain : CompactNormalGain (DirectionWord (m + 1))
      (Basis.finTwoProd ℝ)
      ((step.succ volume (Basis.finTwoProd ℝ)).state) V) :
    SymmetricUpperWeakFiniteJet ((m + 2) + 1) (pairToArrow '' V) :=
  promoteWithAbsoluteTowerNormalTail tower step hplateau data hVU halign gain
    (canonicalTangentialSeed tower step)
    (canonicalFirstNormalSeed tower step)
    (canonicalTangentialSeed_memLp tower step)
    (canonicalFirstNormalSeed_memLp tower step)
    (canonicalTangentialSeed_weak tower step hplateau data hVU hpure)
    (canonicalFirstNormalSeed_weak tower step hplateau data hVU hpure)

/-- The fully canonical promotion preserves the whole normal-tail alignment
at the following depth with no additional representative identity. -/
theorem promoteWithAbsoluteTowerCanonicalSeeds_alignment
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V))
    (hVU : V ⊆ U) (hV : IsOpen V)
    (halign : ∀ k : Fin (m + 2), ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 0 (symmetricTailWord m k).1 x =
        data.slot (m + 2) k.succ (pairToArrow x))
    (hpure : ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 1 (symmetricTailWord m 0).1 x =
        data.slot (m + 2) 0 (pairToArrow x))
    (gain : CompactNormalGain (DirectionWord (m + 1))
      (Basis.finTwoProd ℝ)
      ((step.succ volume (Basis.finTwoProd ℝ)).state) V) :
    ∀ k : Fin (m + 3), ∀ᵐ x ∂volume, x ∈ V →
      (tower.succ step hplateau).jetData.jet 0
          (symmetricTailWord (m + 1) k).1 x =
        (promoteWithAbsoluteTowerCanonicalSeeds tower step hplateau data hVU
          halign hpure gain).slot ((m + 2) + 1) k.succ
            (pairToArrow x) := by
  simpa only [promoteWithAbsoluteTowerCanonicalSeeds] using
    promoteWithAbsoluteTowerNormalTail_alignment tower step hplateau data
      hVU hV halign gain (canonicalTangentialSeed tower step)
      (canonicalFirstNormalSeed tower step)
      (canonicalTangentialSeed_memLp tower step)
      (canonicalFirstNormalSeed_memLp tower step)
      (canonicalTangentialSeed_weak tower step hplateau data hVU hpure)
      (canonicalFirstNormalSeed_weak tower step hplateau data hVU hpure)
      (.of_forall fun x _hx ↦ by
        simp [canonicalFirstNormalSeed, transportedStateHessian,
          pureTangentialState, symmetricTailState])

/-- The pure-tangential alignment is also preserved by the canonical step.
Together with `promoteWithAbsoluteTowerCanonicalSeeds_alignment`, this gives
the complete pair of recursive alignment invariants. -/
theorem promoteWithAbsoluteTowerCanonicalSeeds_pureAlignment
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U)
    (step : Level.Step volume (Basis.finTwoProd ℝ) tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V))
    (hVU : V ⊆ U)
    (halign : ∀ k : Fin (m + 2), ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 0 (symmetricTailWord m k).1 x =
        data.slot (m + 2) k.succ (pairToArrow x))
    (hpure : ∀ᵐ x ∂volume, x ∈ V →
      tower.jetData.jet 1 (symmetricTailWord m 0).1 x =
        data.slot (m + 2) 0 (pairToArrow x))
    (gain : CompactNormalGain (DirectionWord (m + 1))
      (Basis.finTwoProd ℝ)
      ((step.succ volume (Basis.finTwoProd ℝ)).state) V) :
    ∀ᵐ x ∂volume, x ∈ V →
      (tower.succ step hplateau).jetData.jet 1
          (symmetricTailWord (m + 1) 0).1 x =
        (promoteWithAbsoluteTowerCanonicalSeeds tower step hplateau data hVU
          halign hpure gain).slot ((m + 2) + 1) 0 (pairToArrow x) := by
  filter_upwards [] with x
  intro _hxV
  calc
    (tower.succ step hplateau).jetData.jet 1
        (symmetricTailWord (m + 1) 0).1 x =
        ((step.succ volume (Basis.finTwoProd ℝ)).state
          (symmetricTailWord m 0)).hessian 1 1 x :=
      congrFun (successorFiniteJet_pureTangential tower step hplateau) x
    _ = canonicalTangentialSeed tower step (pairToArrow x) := by
      simp [canonicalTangentialSeed, transportedStateHessian,
        pureTangentialState, symmetricTailState]
    _ = (promoteWithAbsoluteTowerCanonicalSeeds tower step hplateau data hVU
        halign hpure gain).slot ((m + 2) + 1) 0 (pairToArrow x) := by
      unfold promoteWithAbsoluteTowerCanonicalSeeds
      rw [promoteWithAbsoluteTowerNormalTail_slot_top]
      simp

/-- One coupled recursive cell: an absolute gradient tower, a symmetric
boundary jet two orders ahead, and exactly the two almost-everywhere
alignment invariants needed by the next canonical promotion. -/
structure CoupledSymmetricTailData
    (m : ℕ) (U V : Set PairPlane)
    (baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)) where
  tower : FiniteGradientLevelData m (Basis.finTwoProd ℝ) baseState U
  symmetric : SymmetricUpperWeakFiniteJet (m + 2) (pairToArrow '' V)
  normalAlign : ∀ k : Fin (m + 2), ∀ᵐ x ∂volume, x ∈ V →
    tower.jetData.jet 0 (symmetricTailWord m k).1 x =
      symmetric.slot (m + 2) k.succ (pairToArrow x)
  pureAlign : ∀ᵐ x ∂volume, x ∈ V →
    tower.jetData.jet 1 (symmetricTailWord m 0).1 x =
      symmetric.slot (m + 2) 0 (pairToArrow x)
  root_eq : Set.EqOn (symmetric.slot 0 0)
    (transportedState baseState).value (pairToArrow '' V)

namespace CoupledSymmetricTailData

/-- Canonical order-zero coupling of a pair-coordinate global weak `H²`
state with its symmetric half-space `H²` jet.  The mixed starting slot is
identified by weak-derivative commutation and uniqueness, rather than by a
pointwise symmetry assumption on the stored Hessian representatives. -/
def base
    {U V : Set PairPlane}
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (hcompact : HasCompactSupport state.value)
    (hVupper : pairToArrow '' V ⊆ openUpperHalfPlane) :
    CoupledSymmetricTailData 0 U V state := by
  let arrowState := transportedState state
  let approximation :=
    HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox arrowState
      (transportedState_value_hasCompactSupport state hcompact)
  let symmetric : SymmetricUpperWeakFiniteJet 2 (pairToArrow '' V) :=
    HalfSpaceBoundaryH3FiniteJet.symmetricH2Seed approximation hVupper
      (fun _ _ ↦ 0) 0 0
  have hmixed : state.hessian 0 1 =ᵐ[volume] state.hessian 1 0 := by
    exact (state.second 0 1).unique
      (VariableEllipticDifferentiatedWeakEquation.mixedDerivative
        (Basis.finTwoProd ℝ) state.gradient state.hessian
          state.first state.second 0 1)
      ((state.hessian_memLp 0 1).locallyIntegrable (by norm_num))
      ((state.hessian_memLp 1 0).locallyIntegrable (by norm_num))
  refine
    { tower := FiniteGradientLevelData.base state
      symmetric := symmetric
      normalAlign := ?_
      pureAlign := ?_
      root_eq := fun _ _ ↦ rfl }
  · intro k
    fin_cases k
    · filter_upwards [hmixed] with x hx
      intro _hxV
      change state.hessian 0 1 x =
        state.hessian 1 0 (pairToArrow.symm (pairToArrow x))
      simpa using hx
    · filter_upwards [] with x
      intro _hxV
      change state.hessian 0 0 x =
        state.hessian 0 0 (pairToArrow.symm (pairToArrow x))
      simp
  · filter_upwards [] with x
    intro _hxV
    change state.hessian 1 1 x =
      state.hessian 1 1 (pairToArrow.symm (pairToArrow x))
    simp

/-- Shrink the boundary working domain while keeping the absolute tower and
all of its global states unchanged. -/
def restrict
    {m : ℕ} {U V Vnext : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (current : CoupledSymmetricTailData m U V baseState)
    (hnext : Vnext ⊆ V) :
    CoupledSymmetricTailData m U Vnext baseState where
  tower := current.tower
  symmetric := current.symmetric.restrict (Set.image_mono hnext)
  normalAlign := by
    intro k
    filter_upwards [current.normalAlign k] with x hx
    intro hxnext
    exact hx (hnext hxnext)
  pureAlign := by
    filter_upwards [current.pureAlign] with x hx
    intro hxnext
    exact hx (hnext hxnext)
  root_eq := current.root_eq.mono (Set.image_mono hnext)

/-- Restrict both the equation domain of the absolute tower and the boundary
working domain to one common smaller set.  This is the form needed by the
diagonal iteration, whose next coefficient is elliptic only on a newly
chosen inner plateau. -/
def restrictTo
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (current : CoupledSymmetricTailData m U V baseState)
    (hWU : W ⊆ U) (hWV : W ⊆ V) :
    CoupledSymmetricTailData m W W baseState where
  tower := current.tower.restrict hWU
  symmetric := current.symmetric.restrict (Set.image_mono hWV)
  normalAlign := by
    intro k
    filter_upwards [current.normalAlign k] with x hx
    intro hxW
    exact hx (hWV hxW)
  pureAlign := by
    filter_upwards [current.pureAlign] with x hx
    intro hxW
    exact hx (hWV hxW)
  root_eq := current.root_eq.mono (Set.image_mono hWV)

/-- One actual analytic level step and its complete normal PDE gain advance
the coupled absolute/symmetric recursion while preserving both invariants. -/
def succ
    {m : ℕ} {U V W : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (current : CoupledSymmetricTailData m U V baseState)
    (step : Level.Step volume (Basis.finTwoProd ℝ) current.tower.level W)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (hVU : V ⊆ U) (hV : IsOpen V)
    (gain : CompactNormalGain (DirectionWord (m + 1))
      (Basis.finTwoProd ℝ)
      ((step.succ volume (Basis.finTwoProd ℝ)).state) V) :
    CoupledSymmetricTailData (Nat.succ m) U V baseState where
  tower := current.tower.succ step hplateau
  symmetric := promoteWithAbsoluteTowerCanonicalSeeds current.tower step
    hplateau current.symmetric hVU current.normalAlign current.pureAlign gain
  normalAlign := by
    simpa only [Nat.succ_eq_add_one] using
      promoteWithAbsoluteTowerCanonicalSeeds_alignment current.tower step
        hplateau current.symmetric hVU hV current.normalAlign
        current.pureAlign gain
  pureAlign := by
    simpa only [Nat.succ_eq_add_one] using
      promoteWithAbsoluteTowerCanonicalSeeds_pureAlignment current.tower step
        hplateau current.symmetric hVU current.normalAlign
        current.pureAlign gain
  root_eq := by
    intro x hx
    simpa [promoteWithAbsoluteTowerCanonicalSeeds,
      promoteWithAbsoluteTowerNormalTail,
      promoteWithTangentialSeedAndCompactNormalTail] using current.root_eq hx

/-- Run one retained-equation analytic stage and immediately consume its
compact normal gain in the coupled symmetric recursion.  The retained child
equations are returned unchanged for construction of the following stage,
and the coupled data refer to the very same existentially chosen step. -/
theorem exists_succ_of_secondReady
    {m : ℕ} {U K V : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (current : CoupledSymmetricTailData m U V baseState)
    (a : Fin 2 → Fin 2 → PairPlane → ℝ)
    (patch : PatchData (Basis.finTwoProd ℝ) a)
    (cycles : ∀ word : DirectionWord m,
      SecondReadyCycleData (Basis.finTwoProd ℝ) a
        (current.tower.level.state word))
    (hU : IsOpen U) (hn : ∀ x ∈ U, a 0 0 x ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hVU : V ⊆ U) (hVK : V ⊆ K) (hV : IsOpen V)
    (ψ : PairPlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ U, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ step : { step : Level.Step volume (Basis.finTwoProd ℝ)
        current.tower.level patch.V // step.cutoff = ψ },
      (∀ child : DirectionWord (m + 1),
        NormalInvertedEquation (Basis.finTwoProd ℝ) a
          ((step.1.succ volume (Basis.finTwoProd ℝ)).state child) U) ×
      { next : CoupledSymmetricTailData (Nat.succ m) U V baseState //
        next.tower.level =
          step.1.succ volume (Basis.finTwoProd ℝ) }) := by
  rcases exists_step_equations_and_compactNormalGainOfSecondReady
      (Basis.finTwoProd ℝ) a current.tower.level patch cycles hU hn
      hK hKU hVU hVK ψ hψ hψc hψV hψone with
    ⟨step, children, gain⟩
  have hplateau : ∀ x ∈ U,
      step.1.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    rw [step.2]
    exact hψone x hx
  exact ⟨⟨step, children,
    ⟨current.succ step.1 hplateau hVU hV gain, rfl⟩⟩⟩

/-- A depth-two load-ready family supplies both sides of the next recursion
cell coherently.  The first chosen step advances the coupled symmetric data
and retains its normal-inverted equations; one common look-ahead step then
rebuilds a genuine second-ready family on that same successor level. -/
theorem exists_succ_and_secondReady_lookahead_of_loadReady
    {m r : ℕ} {U K V : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (current : CoupledSymmetricTailData m U V baseState)
    (a : Fin 2 → Fin 2 → PairPlane → ℝ)
    (patch : PatchData (Basis.finTwoProd ℝ) a)
    (cycles : ∀ word : DirectionWord m,
      LoadReadyCycleData r (Basis.finTwoProd ℝ) a
        (current.tower.level.state word))
    (hr : 2 ≤ r)
    (hU : IsOpen U) (hn : ∀ x ∈ U, a 0 0 x ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hVU : V ⊆ U) (hVK : V ⊆ K) (hV : IsOpen V)
    (ψ : PairPlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ U, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : PairPlane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (nextPatch : PatchData (Basis.finTwoProd ℝ)
      (VariableEllipticCutoffSource.coefficient χ a))
    (θ : PairPlane → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ nextPatch.V)
    (hVpatch : V ⊆ nextPatch.V)
    (hθone : ∀ x ∈ V, θ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : PairPlane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V) :
    Nonempty (Σ step : { step : Level.Step volume (Basis.finTwoProd ℝ)
        current.tower.level patch.V // step.cutoff = ψ },
      (∀ child : DirectionWord (m + 1),
        NormalInvertedEquation (Basis.finTwoProd ℝ) a
          ((step.1.succ volume (Basis.finTwoProd ℝ)).state child) U) ×
      CoupledSymmetricTailData (Nat.succ m) U V baseState ×
      (Σ _nextStep : { nextStep : Level.Step volume (Basis.finTwoProd ℝ)
          (step.1.succ volume (Basis.finTwoProd ℝ)) nextPatch.V //
            nextStep.cutoff = θ },
        ∀ child : DirectionWord (m + 1),
          SecondReadyCycleData (Basis.finTwoProd ℝ)
            (VariableEllipticCutoffSource.coefficient ζ a)
            ((step.1.succ volume (Basis.finTwoProd ℝ)).state child))) := by
  rcases current.exists_succ_of_secondReady a patch
      (fun word ↦ (cycles word).toSecondReady (by omega))
      hU hn hK hKU hVU hVK hV ψ hψ hψc hψV hψone with
    ⟨step, equations, nextData⟩
  let nextCoupled := nextData.1
  have hplateau : ∀ x ∈ U,
      step.1.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    rw [step.2]
    exact hψone x hx
  rcases exists_globalSecondStep_and_successorSecondReadyCyclesOfLoadReady
      (Basis.finTwoProd ℝ) a current.tower.level step.1 cycles hr
      patch.a_compact patch.a_smooth hplateau
      χ hχ hχc hχU nextPatch θ hθ hθc hθV
      hVU hVpatch hθone ζ hζ hζc hζV with
    ⟨nextStep, nextReady⟩
  exact ⟨⟨step, equations, nextCoupled, nextStep, nextReady⟩⟩

/-- Diagonal coupled recursion step.  Finite load readiness of depth `s+1`
chooses the main analytic step used by symmetric promotion, while the
existing shrinking look-ahead construction rebuilds depth-`s` readiness on
a smaller open domain around the fixed compact core.  The coupled jet is
restricted to exactly that returned domain. -/
theorem exists_succ_with_shrinkingLookahead
    {m s : ℕ} {U K V core : Set PairPlane}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (current : CoupledSymmetricTailData m U V baseState)
    (a : Fin 2 → Fin 2 → PairPlane → ℝ)
    (patch : PatchData (Basis.finTwoProd ℝ) a)
    (cycles : ∀ word : DirectionWord m,
      LoadReadyCycleData (s + 1) (Basis.finTwoProd ℝ) a
        (current.tower.level.state word))
    (hU : IsOpen U) (hn : ∀ x ∈ U, a 0 0 x ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hVU : V ⊆ U) (hVK : V ⊆ K) (hV : IsOpen V)
    (ψ : PairPlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ U, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (hcore : IsCompact core) (hcoreV : core ⊆ V)
    (κ : ℝ) (hκ : 0 < κ)
    (hell : ∀ y ∈ V, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j) :
    Nonempty (Σ step : { step : Level.Step volume (Basis.finTwoProd ℝ)
        current.tower.level patch.V // step.cutoff = ψ },
      (∀ child : DirectionWord (m + 1),
        NormalInvertedEquation (Basis.finTwoProd ℝ) a
          ((step.1.succ volume (Basis.finTwoProd ℝ)).state child) U) ×
      (Σ ready : ShrinkingReadyPlateau s (Basis.finTwoProd ℝ)
          core V a (step.1.succ volume (Basis.finTwoProd ℝ)),
        Σ nextDomain : Set PairPlane,
          { next : CoupledSymmetricTailData (Nat.succ m)
              nextDomain nextDomain baseState //
            next.tower.level =
                step.1.succ volume (Basis.finTwoProd ℝ) ∧
            IsOpen nextDomain ∧ core ⊆ nextDomain ∧
            IsCompact (closure nextDomain) ∧
            closure nextDomain ⊆ ready.plateau })) := by
  rcases current.exists_succ_of_secondReady a patch
      (fun word ↦ (cycles word).toSecondReady (by omega))
      hU hn hK hKU hVU hVK hV ψ hψ hψc hψV hψone with
    ⟨step, equations, nextData⟩
  let nextCoupled := nextData.1
  have hplateau : ∀ x ∈ U,
      step.1.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    rw [step.2]
    exact hψone x hx
  rcases shrinkingReadyPlateau_nonempty s (Basis.finTwoProd ℝ) a
      current.tower.level step.1 cycles patch.a_compact patch.a_smooth
      (fun x hx ↦ hplateau x (hVU hx)) hcore hV hcoreV κ hκ hell with
    ⟨ready⟩
  obtain ⟨Knext, hKnext, hKnextClosed, hcoreKnext, hKnextPlateau⟩ :=
    exists_compact_closed_between hcore ready.plateau_open ready.core_subset
  have hclosure : closure (interior Knext) ⊆ ready.plateau :=
    (closure_minimal interior_subset hKnextClosed).trans hKnextPlateau
  have hclosureCompact : IsCompact (closure (interior Knext)) :=
    hKnext.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset hKnextClosed)
  exact ⟨⟨step, equations, ready, interior Knext,
    ⟨nextCoupled.restrictTo
      (interior_subset.trans (hKnextPlateau.trans
        (ready.plateau_subset.trans
          (ready.lookahead.domain_subset.trans hVU))))
      (interior_subset.trans (hKnextPlateau.trans
        (ready.plateau_subset.trans ready.lookahead.domain_subset))),
      by
        change nextData.1.tower.level =
          step.1.succ volume (Basis.finTwoProd ℝ)
        exact nextData.2,
      isOpen_interior, hcoreKnext, hclosureCompact, hclosure⟩⟩⟩

end CoupledSymmetricTailData

/-- Complete state of the finite diagonal iteration.  The equation domain
has compact closure inside a larger coefficient plateau; the coefficient is
smooth, compactly supported, nondegenerate on the equation domain and
uniformly elliptic on the plateau.  Readiness is attached to the exact level
stored by the coupled symmetric tower. -/
structure CoupledDiagonalState
    (m r : ℕ) (core : Set PairPlane) (κ : ℝ)
    (baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)) where
  domain : Set PairPlane
  plateau : Set PairPlane
  domain_open : IsOpen domain
  core_subset : core ⊆ domain
  domain_compactClosure : IsCompact (closure domain)
  closure_subset_plateau : closure domain ⊆ plateau
  plateau_open : IsOpen plateau
  coefficient : Fin 2 → Fin 2 → PairPlane → ℝ
  coefficient_compact : ∀ i j, HasCompactSupport (coefficient i j)
  coefficient_smooth : ∀ i j, ContDiff ℝ ∞ (coefficient i j)
  normal_ne_zero : ∀ x ∈ domain, coefficient 0 0 x ≠ 0
  κ_pos : 0 < κ
  elliptic_on : ∀ y ∈ plateau, ∀ ξ : Fin 2 → ℝ,
    κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
      ∑ i : Fin 2, ∑ j : Fin 2,
        ξ i * coefficient i j y * ξ j
  coupled : CoupledSymmetricTailData m domain domain baseState
  ready : ∀ word : DirectionWord m,
    LoadReadyCycleData r (Basis.finTwoProd ℝ) coefficient
      (coupled.tower.level.state word)

namespace CoupledDiagonalState

/-- Install the canonical order-zero coupled jet and one genuine finite
load-readiness package as the root of the diagonal iteration. -/
def base
    {r : ℕ} {core domain plateau : Set PairPlane} {κ : ℝ}
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (hvalueCompact : HasCompactSupport state.value)
    (hupper : pairToArrow '' domain ⊆ openUpperHalfPlane)
    (hdomainOpen : IsOpen domain) (hcore : core ⊆ domain)
    (hdomainCompact : IsCompact (closure domain))
    (hclosurePlateau : closure domain ⊆ plateau)
    (hplateauOpen : IsOpen plateau)
    (a : Fin 2 → Fin 2 → PairPlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hn : ∀ x ∈ domain, a 0 0 x ≠ 0)
    (hκ : 0 < κ)
    (hell : ∀ y ∈ plateau, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j)
    (ready : LoadReadyCycleData r (Basis.finTwoProd ℝ) a state) :
    CoupledDiagonalState 0 r core κ state where
  domain := domain
  plateau := plateau
  domain_open := hdomainOpen
  core_subset := hcore
  domain_compactClosure := hdomainCompact
  closure_subset_plateau := hclosurePlateau
  plateau_open := hplateauOpen
  coefficient := a
  coefficient_compact := hac
  coefficient_smooth := has
  normal_ne_zero := hn
  κ_pos := hκ
  elliptic_on := hell
  coupled := CoupledSymmetricTailData.base state hvalueCompact hupper
  ready := by
    intro word
    have hword : word = ⟨[], by simp⟩ := by
      apply Subtype.ext
      exact List.eq_nil_of_length_eq_zero word.2
    subst word
    exact ready

/-- A nested smooth-load stage supplies all geometry needed by the coupled
diagonal root after inserting two compact buffers inside its open equation
domain.  The localized coefficient is elliptic on the larger buffer because
the stage cutoff is one there. -/
theorem base_nonempty_of_nestedLoadReadyStage
    {r : ℕ} {core U : Set PairPlane} {κ : ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {a : Fin 2 → Fin 2 → PairPlane → ℝ}
    (stage : SmoothDirectionalLoadJet.NestedLoadReadyStage
      r (Basis.finTwoProd ℝ) a baseState core U)
    (hvalueCompact : HasCompactSupport baseState.value)
    (hcoreCompact : IsCompact core)
    (hUupper : pairToArrow '' U ⊆ openUpperHalfPlane)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (κ_pos : 0 < κ)
    (hell : ∀ y ∈ U, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j) :
    Nonempty (CoupledDiagonalState 0 r core κ baseState) := by
  obtain ⟨K₀, hK₀, hK₀closed, hcoreK₀, hK₀domain⟩ :=
    exists_compact_closed_between hcoreCompact stage.domain_open
      stage.target_subset
  obtain ⟨K₁, hK₁, hK₁closed, hK₀K₁, hK₁domain⟩ :=
    exists_compact_closed_between hK₀ stage.domain_open hK₀domain
  let coefficient := VariableEllipticCutoffSource.coefficient stage.cutoff a
  have hclosure : closure (interior K₀) ⊆ interior K₁ :=
    (closure_minimal interior_subset hK₀closed).trans hK₀K₁
  have hclosureCompact : IsCompact (closure (interior K₀)) :=
    hK₀.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset hK₀closed)
  have hellCoefficient : ∀ y ∈ interior K₁, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * coefficient i j y * ξ j := by
    intro y hy ξ
    have hydomain : y ∈ stage.domain :=
      hK₁domain (interior_subset hy)
    simpa [coefficient, VariableEllipticCutoffSource.coefficient,
      stage.cutoff_one y hydomain] using
        hell y (stage.domain_subset hydomain) ξ
  have hnormal : ∀ y ∈ interior K₀, coefficient 0 0 y ≠ 0 := by
    intro y hy
    have hbound := hellCoefficient y (hclosure (subset_closure hy))
      (fun i ↦ if i = 0 then 1 else 0)
    have hpositive : 0 < coefficient 0 0 y := by
      apply lt_of_lt_of_le κ_pos
      simpa [Fin.sum_univ_two] using hbound
    exact ne_of_gt hpositive
  refine ⟨base baseState hvalueCompact ?_ isOpen_interior
    hcoreK₀ hclosureCompact hclosure
    isOpen_interior coefficient ?_ ?_ hnormal κ_pos hellCoefficient
    stage.ready⟩
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hUupper ⟨x,
      stage.domain_subset (hK₀domain (interior_subset hx)), rfl⟩
  · exact VariableEllipticCutoffSource.coefficient_hasCompactSupport
      a stage.cutoff_compact
  · exact VariableEllipticCutoffSource.coefficient_contDiff
      a stage.cutoff_smooth has

/-- One self-contained diagonal iteration cell.  All compact buffers, the
analytic cutoff and the next patch are constructed internally from the
nested-domain invariant.  The symmetric order rises by one while genuine
finite load readiness drops by one. -/
theorem succ_nonempty
    {m s : ℕ} {core : Set PairPlane} {κ : ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (state : CoupledDiagonalState m (s + 1) core κ baseState)
    (core_compact : IsCompact core) :
    Nonempty (CoupledDiagonalState (m + 1) s core κ baseState) := by
  obtain ⟨Kboundary, hKboundary, hKboundaryClosed,
      hcoreBoundary, hKboundaryDomain⟩ :=
    exists_compact_closed_between core_compact state.domain_open
      state.core_subset
  obtain ⟨Kpatch, hKpatch, hKpatchClosed,
      hclosurePatch, hKpatchPlateau⟩ :=
    exists_compact_closed_between state.domain_compactClosure
      state.plateau_open state.closure_subset_plateau
  obtain ⟨patch, hpatchV⟩ := PatchData.nonempty_ofCompactPlateau
    (w := Basis.finTwoProd ℝ)
    state.coefficient state.coefficient_compact state.coefficient_smooth
      hKpatch state.plateau_open hKpatchPlateau κ state.κ_pos
        state.elliptic_on
  obtain ⟨ψ, hψ, hψc, hψsupp, hψone, _⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      state.domain_compactClosure isOpen_interior hclosurePatch
  have hψpatch : tsupport ψ ⊆ patch.V := by
    rw [hpatchV]
    exact hψsupp.trans interior_subset
  have hψdomain : ∀ x ∈ state.domain,
      ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    exact eventually_nhdsSet_iff_forall.mp hψone x (subset_closure hx)
  let current := state.coupled.restrict
    (interior_subset.trans hKboundaryDomain)
  have hellBoundary : ∀ y ∈ interior Kboundary,
      ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * state.coefficient i j y * ξ j := by
    intro y hy
    exact state.elliptic_on y
      (state.closure_subset_plateau
        (subset_closure (hKboundaryDomain (interior_subset hy))))
  rcases current.exists_succ_with_shrinkingLookahead
      state.coefficient patch state.ready
      state.domain_open state.normal_ne_zero hKboundary
      hKboundaryDomain (interior_subset.trans hKboundaryDomain)
      interior_subset isOpen_interior ψ hψ hψc hψpatch hψdomain
      core_compact hcoreBoundary κ state.κ_pos hellBoundary with
    ⟨_step, _equations, nextReady, nextDomain, nextData⟩
  rcases nextData with
    ⟨nextCoupled, hnextLevel, hnextOpen, hcoreNext,
      hnextCompact, hnextPlateau⟩
  have hreferenceNormal : ∀ x ∈ interior Kboundary,
      state.coefficient 0 0 x ≠ 0 := by
    intro x hx
    exact state.normal_ne_zero x (hKboundaryDomain (interior_subset hx))
  have hreferenceElliptic : ∀ y ∈ interior Kboundary,
      ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * state.coefficient i j y * ξ j := hellBoundary
  exact ⟨
    { domain := nextDomain
      plateau := nextReady.plateau
      domain_open := hnextOpen
      core_subset := hcoreNext
      domain_compactClosure := hnextCompact
      closure_subset_plateau := hnextPlateau
      plateau_open := nextReady.plateau_open
      coefficient := nextReady.lookahead.coefficient
      coefficient_compact := nextReady.coefficient_compact
      coefficient_smooth := nextReady.coefficient_smooth
      normal_ne_zero := fun x hx ↦
        nextReady.coefficient_ne_zero 0 0 hreferenceNormal x
          (hnextPlateau (subset_closure hx))
      κ_pos := state.κ_pos
      elliptic_on := nextReady.elliptic_on κ hreferenceElliptic
      coupled := nextCoupled
      ready := by
        intro word
        rw [hnextLevel]
        exact nextReady.lookahead.data.ready word }⟩

/-- Iterate the self-contained diagonal cell through any finite readiness
budget.  No fixed coefficient or fixed working domain is assumed: both are
carried dependently by `CoupledDiagonalState` and reconstructed at every
successor. -/
theorem iterate_nonempty
    (steps : ℕ) {m r : ℕ} {core : Set PairPlane} {κ : ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (state : CoupledDiagonalState m (steps + r) core κ baseState)
    (core_compact : IsCompact core) :
    Nonempty (CoupledDiagonalState (m + steps) r core κ baseState) := by
  induction steps generalizing m with
  | zero =>
      simpa using Nonempty.intro state
  | succ steps ih =>
      have state' : CoupledDiagonalState m ((steps + r) + 1)
          core κ baseState := by
        have hdepth : steps.succ + r = (steps + r) + 1 := by omega
        exact hdepth ▸ state
      obtain ⟨next⟩ := state'.succ_nonempty core_compact
      obtain ⟨result⟩ := ih next
      have horder : (m + 1) + steps = m + steps.succ := by omega
      exact horder ▸ Nonempty.intro result

/-- Independent finite diagonal runs at readiness depths `2*n` provide the
family of symmetric jets consumed by the boundary all-orders Sobolev
endpoint.  All runs share the same physical scalar through the `root_eq`
invariant; their changing domains need only contain one fixed compact core. -/
theorem contDiffOn_infty_of_initial_states
    {core : Set PairPlane} {κ : ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (initial : ∀ n,
      CoupledDiagonalState 0 (2 * n) core κ baseState)
    (core_compact : IsCompact core)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiCore : tsupport chi ∩ openUpperHalfPlane ⊆ pairToArrow '' core)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (psi : EuclideanPlane → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsione : ∀ x ∈ O, psi x = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : (fun x ↦ chi ((affine planeEquiv 0).symm x) *
        (transportedState baseState).value
          ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
            (O ∩ euclideanUpperHalfPlane)] r) :
    ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane) := by
  let final (n : ℕ) : CoupledDiagonalState (2 * n) 0 core κ baseState :=
    Classical.choice (by
      simpa using CoupledDiagonalState.iterate_nonempty
        (2 * n) (m := 0) (r := 0) (initial n) core_compact)
  let V : ℕ → Set CoordinatePlane :=
    fun n ↦ pairToArrow '' (final n).domain
  let data : ∀ n, SymmetricUpperWeakFiniteJet (2 * (n + 1)) (V n) :=
    fun n ↦ by
      simpa [V, final, Nat.mul_add] using (final n).coupled.symmetric
  have hroot : ∀ n, Set.EqOn ((data n).slot 0 0)
      (transportedState baseState).value (V n) := by
    intro n
    simpa [data, final] using (final n).coupled.root_eq
  have hchiV : ∀ n, tsupport chi ∩ openUpperHalfPlane ⊆ V n := by
    intro n y hy
    rcases hchiCore hy with ⟨x, hx, rfl⟩
    exact ⟨x, (final n).core_subset hx, rfl⟩
  exact HalfSpaceSymmetricWeakSmooth.contDiffOn_infty_of_symmetric_upper_weak_jets_eqOn
    (transportedState baseState).value V data hroot
      chi hchi hchic hchiV hO psi hpsi hpsic hpsione r hr hfr

/-- End-to-end abstract consumer from one compactly supported weak `H²`
root with genuine finite load readiness at every even depth.  The initial
coupled state, all changing patches and domains, every finite diagonal run,
and the final symmetric Sobolev call are constructed internally. -/
theorem contDiffOn_infty_of_finite_ready_root
    {core domain plateau : Set PairPlane} {κ : ℝ}
    (baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (hvalueCompact : HasCompactSupport baseState.value)
    (hupper : pairToArrow '' domain ⊆ openUpperHalfPlane)
    (hdomainOpen : IsOpen domain) (hcore : core ⊆ domain)
    (hdomainCompact : IsCompact (closure domain))
    (hclosurePlateau : closure domain ⊆ plateau)
    (hplateauOpen : IsOpen plateau)
    (a : Fin 2 → Fin 2 → PairPlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hn : ∀ x ∈ domain, a 0 0 x ≠ 0)
    (κ_pos : 0 < κ)
    (hell : ∀ y ∈ plateau, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j)
    (ready : ∀ n,
      LoadReadyCycleData (2 * n) (Basis.finTwoProd ℝ) a baseState)
    (core_compact : IsCompact core)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiCore : tsupport chi ∩ openUpperHalfPlane ⊆ pairToArrow '' core)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (psi : EuclideanPlane → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsione : ∀ x ∈ O, psi x = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : (fun x ↦ chi ((affine planeEquiv 0).symm x) *
        (transportedState baseState).value
          ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
            (O ∩ euclideanUpperHalfPlane)] r) :
    ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane) := by
  let initial (n : ℕ) :
      CoupledDiagonalState 0 (2 * n) core κ baseState :=
    CoupledDiagonalState.base baseState hvalueCompact hupper
      hdomainOpen hcore hdomainCompact hclosurePlateau hplateauOpen
      a hac has hn κ_pos hell (ready n)
  exact contDiffOn_infty_of_initial_states initial core_compact
    chi hchi hchic hchiCore hO psi hpsi hpsic hpsione r hr hfr

/-- End-to-end boundary smoothness from the stronger nested stages produced
by the local smooth-load bootstrap. Each independent odd-depth stage is
lowered by one readiness layer and converted to a fully geometric coupled
diagonal root. -/
theorem contDiffOn_infty_of_odd_nested_stages
    {core U : Set PairPlane} {κ : ℝ}
    (baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (hvalueCompact : HasCompactSupport baseState.value)
    (a : Fin 2 → Fin 2 → PairPlane → ℝ)
    (stages : ∀ n,
      SmoothDirectionalLoadJet.NestedLoadReadyStage (2 * n + 1)
        (Basis.finTwoProd ℝ) a baseState core U)
    (core_compact : IsCompact core)
    (hUupper : pairToArrow '' U ⊆ openUpperHalfPlane)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (κ_pos : 0 < κ)
    (hell : ∀ y ∈ U, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiCore : tsupport chi ∩ openUpperHalfPlane ⊆ pairToArrow '' core)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (psi : EuclideanPlane → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsione : ∀ x ∈ O, psi x = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : (fun x ↦ chi ((affine planeEquiv 0).symm x) *
        (transportedState baseState).value
          ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
            (O ∩ euclideanUpperHalfPlane)] r) :
    ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane) := by
  let initial (n : ℕ) : CoupledDiagonalState 0 (2 * n) core κ baseState :=
    Classical.choice (base_nonempty_of_nestedLoadReadyStage
      ((stages n).mono (by omega)) hvalueCompact core_compact hUupper
      has κ_pos hell)
  exact contDiffOn_infty_of_initial_states initial core_compact
    chi hchi hchic hchiCore hO psi hpsi hpsic hpsione r hr hfr

end CoupledDiagonalState

/-- Convert smoothness on an open piece of the Euclidean closed half-space
back to manifold smoothness at a point of a half-space chart. This is the
article-facing final chart step for the boundary bootstrap. -/
theorem contMDiffAt_of_contDiffOn_chart_inter_euclideanUpper
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (f : M → ℝ) (c q : M)
    (hq : q ∈ (extChartAt (𝓡∂ 2) c).source)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (hqO : extChartAt (𝓡∂ 2) c q ∈ O)
    (hsmooth : ContDiffOn ℝ ∞
      (fun x ↦ f ((extChartAt (𝓡∂ 2) c).symm x))
      (O ∩ euclideanUpperHalfPlane)) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f q := by
  have hq' : q ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    rw [← extChartAt_source (𝓡∂ 2) c]
    exact hq
  apply (contMDiffAt_iff_source_of_mem_source
    (I' := 𝓘(ℝ, ℝ)) (x := c) hq').2
  have hqRange : extChartAt (𝓡∂ 2) c q ∈
      euclideanUpperHalfPlane := by
    rw [euclideanUpperHalfPlane_eq_model_range]
    exact extChartAt_target_subset_range c
      ((extChartAt (𝓡∂ 2) c).map_source hq)
  have hlocal := hsmooth.contDiffWithinAt ⟨hqO, hqRange⟩
  rw [← euclideanUpperHalfPlane_eq_model_range]
  apply ContDiffWithinAt.contMDiffWithinAt
  apply hlocal.congr_set
  filter_upwards [hO.mem_nhds hqO] with y hy
  exact propext (and_iff_right hy)

/-- A smooth Euclidean representative that agrees pointwise with the chart
pullback on the local closed half-space gives manifold smoothness of the
physical scalar. This is the representative-identification form used by the
Riemannian boundary bootstrap. -/
theorem contMDiffAt_of_contDiffOn_eqOn_chart_inter_euclideanUpper
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (f : M → ℝ) (c q : M)
    (hq : q ∈ (extChartAt (𝓡∂ 2) c).source)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (hqO : extChartAt (𝓡∂ 2) c q ∈ O)
    (r : EuclideanPlane → ℝ)
    (hsmooth : ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane))
    (hrf : Set.EqOn r
      (fun x ↦ f ((extChartAt (𝓡∂ 2) c).symm x))
      (O ∩ euclideanUpperHalfPlane)) :
    ContMDiffAt (𝓡∂ 2) (modelWithCornersSelf ℝ ℝ) ∞ f q := by
  apply contMDiffAt_of_contDiffOn_chart_inter_euclideanUpper
    f c q hq hO hqO
  exact hsmooth.congr fun x hx ↦ (hrf hx).symm

/-- Almost-everywhere identification is sufficient in the preceding chart
endpoint when both representatives are continuous on the local closed
half-space. Density of the relative interior upgrades the identification to
pointwise equality, including at the physical boundary. -/
theorem contMDiffAt_of_contDiffOn_ae_chart_inter_euclideanUpper
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (f : M → ℝ) (c q : M)
    (hq : q ∈ (extChartAt (𝓡∂ 2) c).source)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (hqO : extChartAt (𝓡∂ 2) c q ∈ O)
    (r : EuclideanPlane → ℝ)
    (hsmooth : ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane))
    (hphysical : ContinuousOn
      (fun x ↦ f ((extChartAt (𝓡∂ 2) c).symm x))
      (O ∩ euclideanUpperHalfPlane))
    (hrae : r =ᵐ[volume.restrict (O ∩ euclideanUpperHalfPlane)]
      (fun x ↦ f ((extChartAt (𝓡∂ 2) c).symm x))) :
    ContMDiffAt (𝓡∂ 2) (modelWithCornersSelf ℝ ℝ) ∞ f q := by
  apply contMDiffAt_of_contDiffOn_eqOn_chart_inter_euclideanUpper
    f c q hq hO hqO r hsmooth
  exact Measure.eqOn_of_ae_eq hrae hsmooth.continuousOn hphysical
    (open_inter_upper_subset_closure_interior hO)

/-- Pointwise version of the preceding chart endpoint.  This is the form
needed by an arbitrary-order bootstrap whose neighborhoods may shrink with
the requested derivative order: only a `C∞` germ at the represented chart
point is required. -/
theorem contMDiffAt_of_contDiffWithinAt_ae_chart_inter_euclideanUpper
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (f : M → ℝ) (c q : M)
    (hq : q ∈ (extChartAt (𝓡∂ 2) c).source)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (hqO : extChartAt (𝓡∂ 2) c q ∈ O)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hsmooth : ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane
      (extChartAt (𝓡∂ 2) c q))
    (hphysical : ContinuousOn
      (fun x ↦ f ((extChartAt (𝓡∂ 2) c).symm x))
      (O ∩ euclideanUpperHalfPlane))
    (hrae : r =ᵐ[volume.restrict (O ∩ euclideanUpperHalfPlane)]
      (fun x ↦ f ((extChartAt (𝓡∂ 2) c).symm x))) :
    ContMDiffAt (𝓡∂ 2) (modelWithCornersSelf ℝ ℝ) ∞ f q := by
  let x := extChartAt (𝓡∂ 2) c q
  have hxUpper : x ∈ euclideanUpperHalfPlane := by
    rw [euclideanUpperHalfPlane_eq_model_range]
    exact extChartAt_target_subset_range c
      ((extChartAt (𝓡∂ 2) c).map_source hq)
  have heq : Set.EqOn r
      (fun y ↦ f ((extChartAt (𝓡∂ 2) c).symm y))
      (O ∩ euclideanUpperHalfPlane) :=
    Measure.eqOn_of_ae_eq hrae hr.continuousOn hphysical
      (open_inter_upper_subset_closure_interior hO)
  have hevent :
      (fun y ↦ f ((extChartAt (𝓡∂ 2) c).symm y)) =ᶠ[
        nhdsWithin x euclideanUpperHalfPlane] r := by
    have hOn : ∀ᶠ y in nhdsWithin x euclideanUpperHalfPlane, y ∈ O :=
      Filter.Eventually.filter_mono inf_le_left (hO.mem_nhds hqO)
    filter_upwards [hOn, self_mem_nhdsWithin] with y hy hyUpper
    exact (heq ⟨hy, hyUpper⟩).symm
  have hpoint : f ((extChartAt (𝓡∂ 2) c).symm x) = r x :=
    (heq ⟨hqO, hxUpper⟩).symm
  have hpull : ContDiffWithinAt ℝ ∞
      (fun y ↦ f ((extChartAt (𝓡∂ 2) c).symm y))
      euclideanUpperHalfPlane x :=
    hsmooth.congr_of_eventuallyEq hevent hpoint
  have hq' : q ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    rw [← extChartAt_source (𝓡∂ 2) c]
    exact hq
  apply (contMDiffAt_iff_source_of_mem_source
    (I' := 𝓘(ℝ, ℝ)) (x := c) hq').2
  rw [← euclideanUpperHalfPlane_eq_model_range]
  exact hpull.contMDiffWithinAt

end SteklovLean.HalfSpacePairNormalGainTransport

/-! Axiom audit. -/

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.transportedRepresentative_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.transportedRepresentative_weak

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.successorState_gradient_eqOn_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.successorState_gradient_eqOn_top

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.transportedSymmetricTailState_gradient_eqOn_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.transportedSymmetricTailState_gradient_eqOn_slot

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.symmetricTailGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.symmetricTailGain

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.compactNormalGain_representative_ae_eq_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.compactNormalGain_representative_ae_eq_hessian

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.promoteWithCompactNormalGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.promoteWithCompactNormalGain

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.promoteWithTangentialSeedAndCompactNormalTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.promoteWithTangentialSeedAndCompactNormalTail

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.promoteWithAbsoluteTowerNormalTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.promoteWithAbsoluteTowerNormalTail

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.promoteWithAbsoluteTowerNormalTail_alignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.promoteWithAbsoluteTowerNormalTail_alignment

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.canonicalFirstNormalSeed_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.canonicalFirstNormalSeed_weak

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.promoteWithAbsoluteTowerCanonicalSeeds_alignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.promoteWithAbsoluteTowerCanonicalSeeds_alignment

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledSymmetricTailData.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledSymmetricTailData.succ

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledSymmetricTailData.exists_succ_of_secondReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledSymmetricTailData.exists_succ_of_secondReady

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledSymmetricTailData.exists_succ_and_secondReady_lookahead_of_loadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledSymmetricTailData.exists_succ_and_secondReady_lookahead_of_loadReady

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledSymmetricTailData.exists_succ_with_shrinkingLookahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledSymmetricTailData.exists_succ_with_shrinkingLookahead

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.succ_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.succ_nonempty

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.iterate_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.iterate_nonempty

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.transportedState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.transportedState

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.transportedState_hessian_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.transportedState_hessian_hasCompactSupport

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.transportedLocalFirstApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.transportedLocalFirstApprox

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledSymmetricTailData.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledSymmetricTailData.base

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.base

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.contDiffOn_infty_of_initial_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.contDiffOn_infty_of_initial_states

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.contDiffOn_infty_of_finite_ready_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.contDiffOn_infty_of_finite_ready_root

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.base_nonempty_of_nestedLoadReadyStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.base_nonempty_of_nestedLoadReadyStage

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.contDiffOn_infty_of_odd_nested_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.CoupledDiagonalState.contDiffOn_infty_of_odd_nested_stages

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.contMDiffAt_of_contDiffOn_chart_inter_euclideanUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.contMDiffAt_of_contDiffOn_chart_inter_euclideanUpper

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.contMDiffAt_of_contDiffOn_eqOn_chart_inter_euclideanUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.contMDiffAt_of_contDiffOn_eqOn_chart_inter_euclideanUpper

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.contMDiffAt_of_contDiffOn_ae_chart_inter_euclideanUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.contMDiffAt_of_contDiffOn_ae_chart_inter_euclideanUpper

/-- info: 'SteklovLean.HalfSpacePairNormalGainTransport.contMDiffAt_of_contDiffWithinAt_ae_chart_inter_euclideanUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePairNormalGainTransport.contMDiffAt_of_contDiffWithinAt_ae_chart_inter_euclideanUpper
