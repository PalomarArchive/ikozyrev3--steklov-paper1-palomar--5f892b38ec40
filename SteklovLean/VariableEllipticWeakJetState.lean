module

public import SteklovLean.VariableEllipticDifferentiatedWeakEquation
public import SteklovLean.WeakCompactLinearExpression

@[expose] public section

/-!
# Recursive state for a global weak H² jet

An arbitrary-order bootstrap follows one differentiated unknown at a time.
If `f` has weak gradient `G` and weak Hessian `H`, then after choosing a
direction `k` the new unknown is `G k`, its gradient is the `k`-column
`H · k`, and its Hessian is supplied by the next regularity gain.

The first derivative relation for this new state is not definitionally one of
the old relations: it is the commutation identity
`D_j G_k = D_k G_j`.  `advance` records the correct transition using the
proved `mixedDerivative` theorem, preventing an index-order assumption from
being hidden in the later induction.
-/

noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace SteklovLean.VariableEllipticWeakJetState

open WeakDeriv
open VariableEllipticDifferentiatedWeakEquation
open WeakCompactLinearExpression

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] (w : Fin 2 → E)

/-- A genuine global weak jet through order two for one scalar unknown. -/
structure GlobalWeakH2State where
  value : E → ℝ
  gradient : Fin 2 → E → ℝ
  hessian : Fin 2 → Fin 2 → E → ℝ
  value_memLp : MemLp value 2 μ
  gradient_memLp : ∀ j, MemLp (gradient j) 2 μ
  hessian_memLp : ∀ j i, MemLp (hessian j i) 2 μ
  first : ∀ i, HasWeakLineDerivAt μ value (gradient i) (w i)
  second : ∀ j i,
    HasWeakLineDerivAt μ (gradient j) (hessian j i) (w i)

namespace GlobalWeakH2State

/-- Replace only the scalar representative by an almost-everywhere equal
function. The gradient and Hessian representatives remain definitionally
unchanged, and the first weak graph transfers through quotient stability. -/
def replaceValue (state : GlobalWeakH2State μ w) (f : E → ℝ)
    (hf : state.value =ᵐ[μ] f) : GlobalWeakH2State μ w where
  value := f
  gradient := state.gradient
  hessian := state.hessian
  value_memLp := state.value_memLp.ae_eq hf
  gradient_memLp := state.gradient_memLp
  hessian_memLp := state.hessian_memLp
  first := fun i ↦ (state.first i).congr hf Filter.EventuallyEq.rfl
  second := state.second

@[simp] theorem replaceValue_value (state : GlobalWeakH2State μ w)
    (f : E → ℝ) (hf : state.value =ᵐ[μ] f) :
    (replaceValue μ w state f hf).value = f := rfl

@[simp] theorem replaceValue_gradient (state : GlobalWeakH2State μ w)
    (f : E → ℝ) (hf : state.value =ᵐ[μ] f) :
    (replaceValue μ w state f hf).gradient = state.gradient := rfl

@[simp] theorem replaceValue_hessian (state : GlobalWeakH2State μ w)
    (f : E → ℝ) (hf : state.value =ᵐ[μ] f) :
    (replaceValue μ w state f hf).hessian = state.hessian := rfl

/-- A compact cutoff of an arbitrary local jet, through two further orders,
is a genuine global weak H² state.  Direction lists are chronological here;
`cutoffJetExpression` handles the newest-first convention of the underlying
jet atoms. -/
def ofCutoffJet
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (jet : List (Fin 2) → E → ℝ) (directions : List (Fin 2))
    (hjet : ∀ q atomDirections,
      atomDirections.length ≤ directions.length + 1 →
      HasWeakLineDerivAtOnLocallyL2 μ
        (jet atomDirections) (jet (q :: atomDirections)) (w q) U) :
    GlobalWeakH2State μ w := by
  let F : List (Fin 2) → E → ℝ := fun ds ↦
    CompactLinearExpr.eval jet (CompactLinearExpr.cutoffJetExpression ψ w ds)
  have hstep (ds : List (Fin 2))
      (hds : ds.length ≤ directions.length + 1) (q : Fin 2) :
      MemLp (F ds) 2 μ ∧ MemLp (F (ds ++ [q])) 2 μ ∧
        HasWeakLineDerivAt μ (F ds) (F (ds ++ [q])) (w q) := by
    obtain ⟨hbase, hderivative, hweak⟩ :=
      CompactLinearExpr.globalize_cutoffJetExpression_step
        ψ hψ hψc hψU jet w ds q (fun atomDirections hatom ↦
          hjet q atomDirections (hatom.trans hds))
    rw [CompactLinearExpr.directionalDerivative_cutoffJetExpression]
      at hderivative hweak
    exact ⟨hbase, hderivative, hweak⟩
  exact
    { value := F directions
      gradient := fun j ↦ F (directions ++ [j])
      hessian := fun j i ↦ F (directions ++ [j, i])
      value_memLp := (hstep directions (by omega) 0).1
      gradient_memLp := fun j ↦ (hstep directions (by omega) j).2.1
      hessian_memLp := fun j i ↦
        by simpa [List.append_assoc] using
          (hstep (directions ++ [j]) (by simp) i).2.1
      first := fun i ↦ (hstep directions (by omega) i).2.2
      second := fun j i ↦
        by simpa [List.append_assoc] using
          (hstep (directions ++ [j]) (by simp) i).2.2 }

@[simp] theorem ofCutoffJet_value
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (jet : List (Fin 2) → E → ℝ) (directions : List (Fin 2))
    (hjet : ∀ q atomDirections,
      atomDirections.length ≤ directions.length + 1 →
      HasWeakLineDerivAtOnLocallyL2 μ
        (jet atomDirections) (jet (q :: atomDirections)) (w q) U) :
    (ofCutoffJet μ w ψ hψ hψc hψU jet directions hjet).value =
      CompactLinearExpr.eval jet
        (CompactLinearExpr.cutoffJetExpression ψ w directions) := rfl

@[simp] theorem ofCutoffJet_gradient
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (jet : List (Fin 2) → E → ℝ) (directions : List (Fin 2))
    (hjet : ∀ q atomDirections,
      atomDirections.length ≤ directions.length + 1 →
      HasWeakLineDerivAtOnLocallyL2 μ
        (jet atomDirections) (jet (q :: atomDirections)) (w q) U)
    (j : Fin 2) :
    (ofCutoffJet μ w ψ hψ hψc hψU jet directions hjet).gradient j =
      CompactLinearExpr.eval jet
        (CompactLinearExpr.cutoffJetExpression ψ w (directions ++ [j])) := rfl

@[simp] theorem ofCutoffJet_hessian
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (jet : List (Fin 2) → E → ℝ) (directions : List (Fin 2))
    (hjet : ∀ q atomDirections,
      atomDirections.length ≤ directions.length + 1 →
      HasWeakLineDerivAtOnLocallyL2 μ
        (jet atomDirections) (jet (q :: atomDirections)) (w q) U)
    (j i : Fin 2) :
    (ofCutoffJet μ w ψ hψ hψc hψU jet directions hjet).hessian j i =
      CompactLinearExpr.eval jet
        (CompactLinearExpr.cutoffJetExpression ψ w
          (directions ++ [j, i])) := rfl

/-- The genuinely local analytic output for one selected Hessian column. -/
structure LocalThirdColumn (state : GlobalWeakH2State μ w) (k : Fin 2)
    (U : Set E) where
  third : Fin 2 → Fin 2 → E → ℝ
  weak : ∀ j i, HasWeakLineDerivAtOnLocallyL2 μ
    (state.hessian j k) (third j i) (w i) U

/-- The local jet of the differentiated unknown `D_k state.value`, through
order two.  Only these three pattern depths are used by relocalization. -/
def childJet (state : GlobalWeakH2State μ w) (k : Fin 2)
    (third : Fin 2 → Fin 2 → E → ℝ) : List (Fin 2) → E → ℝ
  | [] => state.gradient k
  | [j] => state.hessian j k
  | q :: j :: _ => third j q

/-- A global weak derivative pair is locally L² on every explicit domain. -/
public theorem global_toOnLocallyL2
    {f g : E → ℝ} {v : E} {U : Set E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hweak : HasWeakLineDerivAt μ f g v) :
    HasWeakLineDerivAtOnLocallyL2 μ f g v U := by
  refine ⟨hweak.toOn, ?_⟩
  intro K _hK _hKU
  exact ⟨hf.restrict K, hg.restrict K⟩

/-- Correct recursive transition after a local elliptic gain: local third
derivatives are multiplied by a new compact cutoff.  This produces a global
H² state without pretending that a local derivative extends globally. -/
def relocalizeAdvance
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (state : GlobalWeakH2State μ w) (k : Fin 2)
    (data : LocalThirdColumn μ w state k U) : GlobalWeakH2State μ w := by
  let jet := childJet μ w state k data.third
  apply ofCutoffJet μ w ψ hψ hψc hψU jet []
  intro q atomDirections hlength
  cases atomDirections with
  | nil =>
      exact global_toOnLocallyL2 μ
        (state.gradient_memLp k) (state.hessian_memLp q k)
        (mixedDerivative w state.gradient state.hessian
          state.first state.second k q)
  | cons j tail =>
      cases tail with
      | nil => exact data.weak j q
      | cons r tail => simp at hlength

theorem relocalizeAdvance_value_on_plateau
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (state : GlobalWeakH2State μ w) (k : Fin 2)
    (data : LocalThirdColumn μ w state k U) {x : E}
    (hplateau : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    (relocalizeAdvance μ w ψ hψ hψc hψU state k data).value x =
      state.gradient k x := by
  change CompactLinearExpr.eval (childJet μ w state k data.third)
    (CompactLinearExpr.cutoffJetExpression ψ w []) x = _
  simpa [childJet] using
    CompactLinearExpr.eval_cutoffJetExpression_eq_of_eventually_one
      ψ (childJet μ w state k data.third) w [] hplateau

theorem relocalizeAdvance_gradient_on_plateau
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (state : GlobalWeakH2State μ w) (k j : Fin 2)
    (data : LocalThirdColumn μ w state k U) {x : E}
    (hplateau : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    (relocalizeAdvance μ w ψ hψ hψc hψU state k data).gradient j x =
      state.hessian j k x := by
  change CompactLinearExpr.eval (childJet μ w state k data.third)
    (CompactLinearExpr.cutoffJetExpression ψ w [j]) x = _
  simpa [childJet] using
    CompactLinearExpr.eval_cutoffJetExpression_eq_of_eventually_one
      ψ (childJet μ w state k data.third) w [j] hplateau

theorem relocalizeAdvance_hessian_on_plateau
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (state : GlobalWeakH2State μ w) (k j i : Fin 2)
    (data : LocalThirdColumn μ w state k U) {x : E}
    (hplateau : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    (relocalizeAdvance μ w ψ hψ hψc hψU state k data).hessian j i x =
      data.third j i x := by
  change CompactLinearExpr.eval (childJet μ w state k data.third)
    (CompactLinearExpr.cutoffJetExpression ψ w [j, i]) x = _
  simpa [childJet] using
    CompactLinearExpr.eval_cutoffJetExpression_eq_of_eventually_one
      ψ (childJet μ w state k data.third) w [j, i] hplateau

/-- Advance a weak H² state in direction `k` after supplying every derivative
of the corresponding Hessian column. Mixed-derivative recovery constructs the
new first-order graph; no Hessian symmetry is assumed pointwise. -/
def advance (state : GlobalWeakH2State μ w) (k : Fin 2)
    (third : Fin 2 → Fin 2 → E → ℝ)
    (hthirdMem : ∀ j i, MemLp (third j i) 2 μ)
    (hthird : ∀ j i,
      HasWeakLineDerivAt μ (state.hessian j k) (third j i) (w i)) :
    GlobalWeakH2State μ w where
  value := state.gradient k
  gradient := fun j ↦ state.hessian j k
  hessian := third
  value_memLp := state.gradient_memLp k
  gradient_memLp := fun j ↦ state.hessian_memLp j k
  hessian_memLp := hthirdMem
  first := fun j ↦ mixedDerivative w state.gradient state.hessian
    state.first state.second k j
  second := hthird

@[simp] theorem advance_value (state : GlobalWeakH2State μ w) (k : Fin 2)
    (third : Fin 2 → Fin 2 → E → ℝ)
    (hthirdMem : ∀ j i, MemLp (third j i) 2 μ)
    (hthird : ∀ j i,
      HasWeakLineDerivAt μ (state.hessian j k) (third j i) (w i)) :
    (advance μ w state k third hthirdMem hthird).value = state.gradient k := rfl

@[simp] theorem advance_gradient (state : GlobalWeakH2State μ w) (k j : Fin 2)
    (third : Fin 2 → Fin 2 → E → ℝ)
    (hthirdMem : ∀ j i, MemLp (third j i) 2 μ)
    (hthird : ∀ j i,
      HasWeakLineDerivAt μ (state.hessian j k) (third j i) (w i)) :
    (advance μ w state k third hthirdMem hthird).gradient j =
      state.hessian j k := rfl

@[simp] theorem advance_hessian (state : GlobalWeakH2State μ w) (k j i : Fin 2)
    (third : Fin 2 → Fin 2 → E → ℝ)
    (hthirdMem : ∀ j i, MemLp (third j i) 2 μ)
    (hthird : ∀ j i,
      HasWeakLineDerivAt μ (state.hessian j k) (third j i) (w i)) :
    (advance μ w state k third hthirdMem hthird).hessian j i = third j i := rfl

end GlobalWeakH2State

end SteklovLean.VariableEllipticWeakJetState

/-- info: 'SteklovLean.VariableEllipticWeakJetState.GlobalWeakH2State.ofCutoffJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetState.GlobalWeakH2State.ofCutoffJet

/-- info: 'SteklovLean.VariableEllipticWeakJetState.GlobalWeakH2State.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetState.GlobalWeakH2State.advance

/-- info: 'SteklovLean.VariableEllipticWeakJetState.GlobalWeakH2State.relocalizeAdvance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetState.GlobalWeakH2State.relocalizeAdvance

/-- info: 'SteklovLean.VariableEllipticWeakJetState.GlobalWeakH2State.replaceValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetState.GlobalWeakH2State.replaceValue
