module

public import SteklovLean.HalfSpaceUpperGreenRetainedEquation
public import SteklovLean.HalfSpaceWithinApprox

@[expose] public section

/-!
# Load jets smooth only on the physical half-plane

A compact load smooth on the closed half-plane supplies every finite load
layer in the boundary recursion. Each derivative is extended by zero only
as an `L²` representative. Weak differentiation is asserted on the open
physical half-plane, so no smooth extension through the seam is assumed.
-/

noncomputable section
open MeasureTheory Set Function Module
open scoped ContDiff Topology

namespace SteklovLean.HalfSpaceWithinLoadJet

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWithinApprox HalfSpacePairNormalGainTransport
open HalfSpaceUpperGreenRetainedEquation WeakDeriv
open VariableEllipticWeakJetState VariableEllipticWeakJetLevelAssembly
open VariableEllipticSourceExpression WeakSmoothLinearExpression

set_option autoImplicit false

/-- Newest-first derivatives taken within the closed physical half-plane. -/
def jet (s : CoordinatePlane → ℝ) : List (Fin 2) → CoordinatePlane → ℝ
  | [] => s
  | q :: directions => withinPartial (jet s directions) q

theorem contDiffOn {s : CoordinatePlane → ℝ}
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) :
    ∀ directions, ContDiffOn ℝ ∞ (jet s directions) upperHalfPlane := by
  intro directions
  induction directions with
  | nil => exact hs
  | cons q directions ih =>
      exact (ih.fderivWithin uniqueDiffOn_upper (by simp)).clm_apply contDiffOn_const

theorem hasCompactSupport {s : CoordinatePlane → ℝ}
    (hs : HasCompactSupport s) :
    ∀ directions, HasCompactSupport (jet s directions) := by
  intro directions
  induction directions with
  | nil => exact hs
  | cons q directions ih => exact hasCompactSupport_withinPartial ih q

/-- Zero extensions are representatives, not derivatives across the seam. -/
def globalJet (s : CoordinatePlane → ℝ) (directions : List (Fin 2)) :
    CoordinatePlane → ℝ := upperHalfPlane.indicator (jet s directions)

theorem globalJet_eq (s : CoordinatePlane → ℝ) (directions : List (Fin 2))
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    globalJet s directions x = jet s directions x := indicator_of_mem hx _

theorem memLp {s : CoordinatePlane → ℝ}
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    (directions : List (Fin 2)) : MemLp (globalJet s directions) 2 volume := by
  apply (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).mpr
  exact memLp_restrict_of_continuousOn isClosed_upper
    (contDiffOn hs directions).continuousOn (hasCompactSupport hsc directions) 2

theorem weak {s : CoordinatePlane → ℝ}
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    (q : Fin 2) (directions : List (Fin 2)) :
    HasWeakLineDerivAtOnLocallyL2 volume (globalJet s directions)
      (globalJet s (q :: directions)) (coordinateAxis q) openUpperHalfPlane := by
  refine ⟨?_, fun K _ _ ↦ ⟨(memLp hs hsc directions).restrict K,
    (memLp hs hsc (q :: directions)).restrict K⟩⟩
  exact (weak_withinPartial ((contDiffOn hs directions).of_le (by simp)) q).congr_on
    (fun x hx ↦ (globalJet_eq s directions (open_upper_subset hx)).symm)
    (fun x hx ↦ (globalJet_eq s (q :: directions) (open_upper_subset hx)).symm)

/-- The same load representatives in the coordinates of the elliptic recursion. -/
def pairJet (s : CoordinatePlane → ℝ) (directions : List (Fin 2)) :
    PairPlane → ℝ := globalJet s directions ∘ pairToArrow

theorem pair_memLp {s : CoordinatePlane → ℝ}
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    (directions : List (Fin 2)) : MemLp (pairJet s directions) 2 volume :=
  (memLp hs hsc directions).comp_measurePreserving measurePreserving_pairToArrow

theorem pair_weak {s : CoordinatePlane → ℝ}
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    (q : Fin 2) (directions : List (Fin 2)) :
    HasWeakLineDerivAtOnLocallyL2 volume (pairJet s directions)
      (pairJet s (q :: directions)) (Basis.finTwoProd ℝ q)
      (pairToArrow.symm '' openUpperHalfPlane) := by
  simpa only [pairJet, ContinuousLinearEquiv.symm_symm, pairToArrow_symm_coordinateAxis]
    using LinearWeakHarmonicTransport.weak_graph volume volume pairToArrow.symm
      (weak hs hsc q directions)

/-- All finite load layers follow from one-sided smoothness and compact support. -/
def finiteLoadJetData (m : ℕ) {s : CoordinatePlane → ℝ}
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    {U : Set PairPlane} (hU : U ⊆ pairToArrow.symm '' openUpperHalfPlane) :
    FiniteLoadJetData m (Basis.finTwoProd ℝ) U where
  jet := pairJet s
  weak := fun q directions _ ↦ (pair_weak hs hsc q directions).restrict hU

/-- Retain the actual sourced equation with its one-sided load derivatives.
The state may be the finite reflection of a zero-trace physical solution;
the load need not vanish or have a smooth extension at the boundary. -/
def localEquationFirstJet {U : Set PairPlane}
    (hU : U ⊆ pairToArrow.symm '' openUpperHalfPlane)
    (a : Fin 2 → Fin 2 → PairPlane → ℝ)
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (s : CoordinatePlane → ℝ)
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    (hequation : ∀ φ : PairPlane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i, VariableEllipticWeakDivergence.flux a state.gradient i x *
        fderiv ℝ φ x (Basis.finTwoProd ℝ i)) volume ∧
      Integrable (fun x ↦ pairJet s [] x * φ x) volume ∧
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux a state.gradient i x *
        fderiv ℝ φ x (Basis.finTwoProd ℝ i)) = ∫ x, pairJet s [] x * φ x) :
    LocalEquationFirstJet (Basis.finTwoProd ℝ) a state U where
  loadJet := pairJet s
  gradientJet := ParentCycleData.baseGradientJet (Basis.finTwoProd ℝ) state
  directions := []
  source := pairJet s []
  sourceDerivative := fun q ↦ pairJet s [q]
  source_eqOn := by
    intro x _
    simp [equationSource, SmoothLinearExpr.eval, atomValue]
  sourceDerivative_eq := by
    intro q
    simp [equationSource, SmoothLinearExpr.eval, atomValue,
      SmoothLinearExpr.directionalDerivative, SourceAtom.next]
  source_memLp := pair_memLp hs hsc []
  source_weak := fun q ↦ (pair_weak hs hsc q []).restrict hU
  equation := hequation

/-- The same retained equation carries all source atoms needed by the next
recursive level, constructed from the one-sided load rather than postulated. -/
def localEquationWithLoadData {U : Set PairPlane}
    (hU : U ⊆ pairToArrow.symm '' openUpperHalfPlane)
    (a : Fin 2 → Fin 2 → PairPlane → ℝ)
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (s : CoordinatePlane → ℝ)
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    (hequation : ∀ φ : PairPlane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i, VariableEllipticWeakDivergence.flux a state.gradient i x *
        fderiv ℝ φ x (Basis.finTwoProd ℝ i)) volume ∧
      Integrable (fun x ↦ pairJet s [] x * φ x) volume ∧
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux a state.gradient i x *
        fderiv ℝ φ x (Basis.finTwoProd ℝ i)) = ∫ x, pairJet s [] x * φ x) :
    LocalEquationFirstJet.WithLoadData (Basis.finTwoProd ℝ) a state U := by
  let seed := localEquationFirstJet hU a state s hs hsc hequation
  refine
    { seed := seed
      loadData := finiteLoadJetData (seed.directions.length + 1) hs hsc hU
      load_eq := ?_ }
  intro directions _ x _
  rfl

/-- An original load jet valid to all orders on a physical test domain.
The global estimates are on the closed half-plane; derivatives remain local
and do not assert differentiation across the boundary. -/
structure Data (U : Set CoordinatePlane) where
  jet : List (Fin 2) → CoordinatePlane → ℝ
  memLp : ∀ directions, MemLp (jet directions) 2 (volume.restrict upperHalfPlane)
  weak : ∀ q directions, HasWeakLineDerivAtOnLocallyL2 volume
    (jet directions) (jet (q :: directions)) (coordinateAxis q) U

namespace Data

/-- Restriction preserves every representative of the original load. -/
def restrict {U V : Set CoordinatePlane} (data : Data U) (hVU : V ⊆ U) : Data V where
  jet := data.jet
  memLp := data.memLp
  weak := fun q directions ↦ (data.weak q directions).restrict hVU

/-- The homogeneous case, retained as a specialization of the sourced API. -/
def zero (U : Set CoordinatePlane) : Data U where
  jet := fun _ _ ↦ 0
  memLp := fun _ ↦ MemLp.zero
  weak := fun q _ ↦
    ⟨(hasWeakLineDerivAt_const (μ := volume) 0 (coordinateAxis q)).toOn,
      fun K _ _ ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩

/-- All load data are derived from smoothness only on the physical side. -/
def ofSmooth {U : Set CoordinatePlane} (hU : U ⊆ openUpperHalfPlane)
    {s : CoordinatePlane → ℝ} (hs : ContDiffOn ℝ ∞ s upperHalfPlane)
    (hsc : HasCompactSupport s) : Data U where
  jet := globalJet s
  memLp := fun directions ↦ (HalfSpaceWithinLoadJet.memLp hs hsc directions).restrict _
  weak := fun q directions ↦ (HalfSpaceWithinLoadJet.weak hs hsc q directions).restrict hU

end Data

end SteklovLean.HalfSpaceWithinLoadJet

/-- info: 'SteklovLean.HalfSpaceWithinLoadJet.finiteLoadJetData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinLoadJet.finiteLoadJetData

/-- info: 'SteklovLean.HalfSpaceWithinLoadJet.localEquationFirstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinLoadJet.localEquationFirstJet

/-- info: 'SteklovLean.HalfSpaceWithinLoadJet.localEquationWithLoadData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinLoadJet.localEquationWithLoadData

/-- info: 'SteklovLean.HalfSpaceWithinLoadJet.Data.ofSmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinLoadJet.Data.ofSmooth
