module

public import SteklovLean.VariableEllipticWeakJetLevelAssembly
public import SteklovLean.SecondOrderPre

@[expose] public section

/-!
# Finite weak jets of a smooth compact load

A smooth compact right-hand side has a canonical directional jet of every
finite depth. This file packages that fact in the exact interfaces used by
the variable-coefficient bootstrap. In particular, the same jet can seed a
retained local equation; no unrelated derivative witnesses are chosen.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology BigOperators

namespace SteklovLean.SmoothDirectionalLoadJet

open WeakDeriv VariableEllipticWeakDivergence
open VariableEllipticWeakJetState
open VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticSourceExpression WeakSmoothLinearExpression

set_option autoImplicit false

abbrev Plane := ℝ × ℝ

/-- The newest-first classical directional jet of a scalar function. -/
def jet (w : Fin 2 → Plane) (s : Plane → ℝ) :
    List (Fin 2) → Plane → ℝ
  | [] => s
  | q :: directions => fun x ↦ fderiv ℝ (jet w s directions) x (w q)

@[simp] theorem jet_nil (w : Fin 2 → Plane) (s : Plane → ℝ) :
    jet w s [] = s := rfl

@[simp] theorem jet_cons (w : Fin 2 → Plane) (s : Plane → ℝ)
    (q : Fin 2) (directions : List (Fin 2)) :
    jet w s (q :: directions) =
      fun x ↦ fderiv ℝ (jet w s directions) x (w q) := rfl

/-- Every slot of the directional jet of a smooth scalar is smooth. -/
theorem contDiff (w : Fin 2 → Plane) {s : Plane → ℝ}
    (hs : ContDiff ℝ ∞ s) :
    ∀ directions, ContDiff ℝ ∞ (jet w s directions) := by
  intro directions
  induction directions with
  | nil => simpa using hs
  | cons q directions ih =>
      simpa only [jet_cons] using
        EuclideanClosable.contDiff_fderiv_apply ih (w q)

/-- Compact support is inherited by every directional derivative. -/
theorem hasCompactSupport (w : Fin 2 → Plane) {s : Plane → ℝ}
    (hs : HasCompactSupport s) :
    ∀ directions, HasCompactSupport (jet w s directions) := by
  intro directions
  induction directions with
  | nil => simpa using hs
  | cons q directions ih =>
      simpa only [jet_cons] using ih.fderiv_apply (𝕜 := ℝ) (w q)

/-- Consecutive slots form the corresponding global weak derivative graph. -/
theorem weak (w : Fin 2 → Plane) {s : Plane → ℝ}
    (hs : ContDiff ℝ ∞ s) (q : Fin 2) (directions : List (Fin 2)) :
    HasWeakLineDerivAt volume
      (jet w s directions) (jet w s (q :: directions)) (w q) := by
  have hcurrent := contDiff w hs directions
  have hnext := contDiff w hs (q :: directions)
  simpa only [jet_cons] using
    hasWeakLineDerivAt_of_differentiable (w q)
      (hcurrent.differentiable (by simp)) hcurrent.continuous hnext.continuous

/-- Every slot is globally `L²` when the original scalar is compactly
supported. -/
theorem memLp (w : Fin 2 → Plane) {s : Plane → ℝ}
    (hs : ContDiff ℝ ∞ s) (hsc : HasCompactSupport s)
    (directions : List (Fin 2)) :
    MemLp (jet w s directions) 2 volume :=
  (contDiff w hs directions).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport w hsc directions)

/-- The smooth directional jet as a finite local load package. -/
def finiteLoadJetData (m : ℕ) (w : Fin 2 → Plane)
    {s : Plane → ℝ} (hs : ContDiff ℝ ∞ s)
    (hsc : HasCompactSupport s) (U : Set Plane) :
    FiniteLoadJetData m w U where
  jet := jet w s
  weak := by
    intro q directions _
    exact (weak w hs q directions).toOnLocallyL2
      (memLp w hs hsc directions) (memLp w hs hsc (q :: directions))

/-- A global equation with a smooth compact load is finite-ready at every
requested depth. -/
def ofBaseEquationFiniteReady (m : ℕ) (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (s : Plane → ℝ) (hs : ContDiff ℝ ∞ s)
    (hsc : HasCompactSupport s)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a state.gradient i x) = ∫ x, φ x * s x) :
    LoadReadyCycleData m w a state :=
  ParentCycleData.ofBaseEquationFiniteReady m w a state (jet w s)
    (fun directions _ ↦ memLp w hs hsc directions)
    (fun q directions _ ↦ weak w hs q directions) (by
      simpa using hequation)

/-- Retain a local divergence equation with a smooth compact source and the
canonical first source layer. -/
def localEquationFirstJet
    {U : Set Plane} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (s : Plane → ℝ) (hs : ContDiff ℝ ∞ s)
    (hsc : HasCompactSupport s)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ s x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, s x * φ x) :
    LocalEquationFirstJet w a state U where
  loadJet := jet w s
  gradientJet := ParentCycleData.baseGradientJet w state
  directions := []
  source := s
  sourceDerivative := fun q ↦ jet w s [q]
  source_eqOn := by
    intro x _
    simp [equationSource, SmoothLinearExpr.eval, atomValue]
  sourceDerivative_eq := by
    intro q
    simp [equationSource, SmoothLinearExpr.eval, atomValue,
      SmoothLinearExpr.directionalDerivative, SourceAtom.next]
  source_memLp := memLp w hs hsc []
  source_weak := fun q ↦
    (weak w hs q []).toOnLocallyL2
      (memLp w hs hsc []) (memLp w hs hsc [q])
  equation := hequation

/-- The retained smooth-load equation carries its canonical finite load data. -/
def localEquationWithLoadData
    {U : Set Plane} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (s : Plane → ℝ) (hs : ContDiff ℝ ∞ s)
    (hsc : HasCompactSupport s)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ s x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, s x * φ x) :
    LocalEquationFirstJet.WithLoadData w a state U := by
  let seed := localEquationFirstJet w a state s hs hsc hequation
  refine
    { seed := seed
      loadData := finiteLoadJetData (seed.directions.length + 1)
        w hs hsc U
      load_eq := ?_ }
  intro directions _ x _
  rfl

/-- Feed any genuinely constructed finite gradient tower back into the
retained equation with smooth physical load.  The smooth load supplies every
absolute load atom, while the tower supplies every gradient atom; hence the
root equation becomes load-ready to exactly the constructed tower depth.

This is the reusable closing edge of the bootstrap cycle.  In particular it
does not postulate regularity of a cutoff commutator: that commutator is
recomputed by `LocalEquationFirstJet.toLoadReadyOfFiniteJetData` from the two
finite atom packages. -/
def loadReadyOfFiniteGradientLevel
    (m : ℕ) {U F : Set Plane} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (s : Plane → ℝ) (hs : ContDiff ℝ ∞ s)
    (hsc : HasCompactSupport s)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ s x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, s x * φ x)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hFU : F ⊆ U)
    (τ : Plane → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (hτc : HasCompactSupport τ) (hτF : tsupport τ ⊆ F)
    (bridge : FiniteGradientLevelData m w state F) :
    LoadReadyCycleData m w
      (VariableEllipticCutoffSource.coefficient τ a) state := by
  let retained := localEquationWithLoadData w a state s hs hsc hequation
  let retainedF := retained.restrict hFU
  let loadData : FiniteLoadJetData m w F :=
    finiteLoadJetData m w hs hsc F
  apply retainedF.seed.toLoadReadyOfFiniteJetData
    m τ hτ hτc hτF hac has loadData bridge.jetData
      (by simp [retainedF, retained, localEquationWithLoadData,
        LocalEquationFirstJet.WithLoadData.restrict,
        LocalEquationFirstJet.restrict, localEquationFirstJet])
      bridge.jetData
  · intro directions _ x _
    rfl
  · intro j directions hlength x hx
    cases directions with
    | nil =>
        exact congrFun (bridge.jetData.gradient_eq j) x
    | cons i tail =>
        have hlength' : (i :: tail).length ≤ 1 := by
          simpa [retainedF, retained, localEquationWithLoadData,
            LocalEquationFirstJet.WithLoadData.restrict,
            LocalEquationFirstJet.restrict, localEquationFirstJet] using hlength
        have htail : tail = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_cons] at hlength'
          omega
        subst tail
        exact congrFun (bridge.jetData.hessian_eq j i) x

/-- One noncircular outer-induction successor for the smooth physical root.
Starting from root readiness `s+1` for a current compact coefficient `b`,
construct a fresh first analytic step, a shrinking look-ahead of the remaining
length, and its genuine terminal extension.  The resulting absolute gradient
tower has depth `s+2`; feeding it back through the physical equation localizes
the new readiness with an independently chosen inner cutoff `τ`.

Keeping `b` and `coefficient τ a` distinct is essential: at successive outer
stages the elliptic plateau shrinks, so one fixed compactly supported
coefficient cannot remain uniformly elliptic on an open set containing its
entire support. -/
theorem loadReadySuccWithGradient_nonempty
    (s : ℕ) {U initialDomain core target : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (b : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (source : Plane → ℝ) (hsource : ContDiff ℝ ∞ source)
    (hsourcec : HasCompactSupport source)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ source x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, source x * φ x)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hbc : ∀ i j, HasCompactSupport (b i j))
    (hbs : ∀ i j, ContDiff ℝ ∞ (b i j))
    (τ : Plane → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (hτc : HasCompactSupport τ) (hτcore : tsupport τ ⊆ core)
    (ready : LoadReadyCycleData (s + 1) w b state)
    (patch : PatchData w b)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ initialDomain,
      ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (core_compact : IsCompact core)
    (initial_open : IsOpen initialDomain)
    (core_subset : core ⊆ initialDomain)
    (target_subset : target ⊆ core)
    (initial_subset_U : initialDomain ⊆ U)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ initialDomain, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * b i j y * ξ j) :
    ∃ _ : FiniteGradientJetData (s + 2) w state target,
      Nonempty (LoadReadyCycleData (s + 2) w
        (VariableEllipticCutoffSource.coefficient τ a) state) := by
  let level : Level volume w 0 := { state := fun _ ↦ state }
  let cycles : ∀ word : DirectionWord 0,
      LoadReadyCycleData (s + 1) w b (level.state word) := fun _ ↦ ready
  obtain ⟨step, hstep⟩ := exists_step_with_cutoff
    w b level patch (fun word ↦ (cycles word).cycle)
      ψ hψ hψc hψV
  have hstepPlateau : ∀ x ∈ initialDomain,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    simpa [hstep] using hψone x hx
  obtain ⟨nextDomain, _nextOpen, hcoreNext, hnextInitial,
      bridges_nonempty⟩ := exists_nextDepthGradientBridgesOfLoadReady
    w b level step cycles hbc hbs hstepPlateau
      core_compact initial_open core_subset κ κ_pos elliptic_on
  obtain ⟨bridges⟩ := bridges_nonempty
  let root : DirectionWord 0 := ⟨[], rfl⟩
  let bridge := (bridges root).1
  refine ⟨bridge.jetData.restrict
      (target_subset.trans hcoreNext), ?_⟩
  exact ⟨loadReadyOfFiniteGradientLevel (s + 2) w a state
    source hsource hsourcec hequation hac has
      (hnextInitial.trans initial_subset_U) τ hτ hτc
      (hτcore.trans hcoreNext) bridge⟩

/-- Readiness-only projection of `loadReadySuccWithGradient_nonempty`. -/
theorem loadReadySucc_nonempty
    (s : ℕ) {U initialDomain core : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (b : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (source : Plane → ℝ) (hsource : ContDiff ℝ ∞ source)
    (hsourcec : HasCompactSupport source)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ source x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, source x * φ x)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hbc : ∀ i j, HasCompactSupport (b i j))
    (hbs : ∀ i j, ContDiff ℝ ∞ (b i j))
    (τ : Plane → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (hτc : HasCompactSupport τ) (hτcore : tsupport τ ⊆ core)
    (ready : LoadReadyCycleData (s + 1) w b state)
    (patch : PatchData w b)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ initialDomain,
      ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (core_compact : IsCompact core)
    (initial_open : IsOpen initialDomain)
    (core_subset : core ⊆ initialDomain)
    (initial_subset_U : initialDomain ⊆ U)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ initialDomain, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * b i j y * ξ j) :
    Nonempty (LoadReadyCycleData (s + 2) w
      (VariableEllipticCutoffSource.coefficient τ a) state) := by
  obtain ⟨_data, readyNext⟩ := loadReadySuccWithGradient_nonempty
    s w a b state source hsource hsourcec hequation hac has hbc hbs
      τ hτ hτc hτcore ready patch ψ hψ hψc hψV hψone
      core_compact initial_open core_subset (target := core) Set.Subset.rfl
      initial_subset_U κ κ_pos elliptic_on
  exact readyNext

/-- One state of the outer root bootstrap.  The coefficient is a compact
localization of the physical matrix, while `domain` is an inner open plateau
on which that cutoff is literally one.  Successive stages may therefore use
different cutoffs without losing the fixed target core or the physical
equation domain. -/
structure NestedLoadReadyStage
    (m : ℕ) (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w) (target U : Set Plane) where
  domain : Set Plane
  domain_open : IsOpen domain
  target_subset : target ⊆ domain
  domain_subset : domain ⊆ U
  cutoff : Plane → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  cutoff_compact : HasCompactSupport cutoff
  cutoff_one : ∀ x ∈ domain, cutoff x = 1
  ready : LoadReadyCycleData m w
    (VariableEllipticCutoffSource.coefficient cutoff a) state

namespace NestedLoadReadyStage

/-- Forget excess finite readiness while preserving the geometrically chosen
domain and coefficient localization. -/
def mono
    {m r : ℕ} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w} {target U : Set Plane}
    (stage : NestedLoadReadyStage m w a state target U) (hrm : r ≤ m) :
    NestedLoadReadyStage r w a state target U where
  domain := stage.domain
  domain_open := stage.domain_open
  target_subset := stage.target_subset
  domain_subset := stage.domain_subset
  cutoff := stage.cutoff
  cutoff_smooth := stage.cutoff_smooth
  cutoff_compact := stage.cutoff_compact
  cutoff_one := stage.cutoff_one
  ready := stage.ready.mono hrm

/-- Replace only the a.e. scalar representative of the root state throughout
a nested stage. All analytic domains, coefficients and readiness graphs stay
unchanged. -/
def replaceValue
    {m : ℕ} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w} {target U : Set Plane}
    (stage : NestedLoadReadyStage m w a state target U)
    (f : Plane → ℝ) (hf : state.value =ᵐ[volume] f) :
    NestedLoadReadyStage m w a
      (GlobalWeakH2State.replaceValue volume w state f hf) target U where
  domain := stage.domain
  domain_open := stage.domain_open
  target_subset := stage.target_subset
  domain_subset := stage.domain_subset
  cutoff := stage.cutoff
  cutoff_smooth := stage.cutoff_smooth
  cutoff_compact := stage.cutoff_compact
  cutoff_one := stage.cutoff_one
  ready := stage.ready.replaceValue f hf

end NestedLoadReadyStage

/-- A geometrically constructed outer successor.  Two compact buffers choose
the next analytic plateau and the still smaller plateau retained by the output
stage.  Besides the new readiness, the theorem returns the actual gradient jet
on the unchanged target core, ready for the all-orders Sobolev endpoint. -/
theorem NestedLoadReadyStage.successor_nonempty
    (s : ℕ) {U target : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (source : Plane → ℝ) (hsource : ContDiff ℝ ∞ source)
    (hsourcec : HasCompactSupport source)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ source x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, source x * φ x)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (target_compact : IsCompact target)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ U, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j)
    (stage : NestedLoadReadyStage (s + 1) w a state target U) :
    ∃ _ : FiniteGradientJetData (s + 2) w state target,
      Nonempty (NestedLoadReadyStage (s + 2) w a state target U) := by
  obtain ⟨K₀, hK₀, _hK₀closed, htargetK₀, hK₀domain⟩ :=
    exists_compact_closed_between target_compact stage.domain_open
      stage.target_subset
  obtain ⟨K₁, hK₁, _hK₁closed, hK₀K₁, hK₁domain⟩ :=
    exists_compact_closed_between hK₀ stage.domain_open hK₀domain
  obtain ⟨ψ, hψ, hψc, hψsupp, hψone, _hψpoint⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      hK₁ stage.domain_open hK₁domain
  obtain ⟨τ, hτ, hτc, hτsupp, _hτevent, hτpoint⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      hK₀ isOpen_interior hK₀K₁
  obtain ⟨patch, hpatchV⟩ := PatchData.nonempty_localized_ofCompactPlateau
    a has stage.cutoff stage.cutoff_smooth stage.cutoff_compact
      hψc stage.domain_open hψsupp stage.cutoff_one κ κ_pos
      (fun y hy ξ ↦ elliptic_on y (stage.domain_subset hy) ξ)
  have htargetSupport : target ⊆ tsupport τ := by
    intro x hx
    apply subset_tsupport τ
    change τ x ≠ 0
    rw [hτpoint x (interior_subset (htargetK₀ hx))]
    norm_num
  have hcurrentElliptic : ∀ y ∈ interior K₁, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * VariableEllipticCutoffSource.coefficient
            stage.cutoff a i j y * ξ j := by
    intro y hy ξ
    have hydomain : y ∈ stage.domain := hK₁domain (interior_subset hy)
    simpa [VariableEllipticCutoffSource.coefficient,
      stage.cutoff_one y hydomain] using
        elliptic_on y (stage.domain_subset hydomain) ξ
  obtain ⟨gradientData, readyNext⟩ := loadReadySuccWithGradient_nonempty
    s w a (VariableEllipticCutoffSource.coefficient stage.cutoff a)
      state source hsource hsourcec hequation hac has
      (VariableEllipticCutoffSource.coefficient_hasCompactSupport
        a stage.cutoff_compact)
      (VariableEllipticCutoffSource.coefficient_contDiff
        a stage.cutoff_smooth has)
      τ hτ hτc Set.Subset.rfl stage.ready patch
      ψ hψ hψc (by rw [hpatchV])
      (fun x hx ↦ eventually_nhdsSet_iff_forall.mp hψone x
        (interior_subset hx))
      hτc isOpen_interior hτsupp htargetSupport
      (interior_subset.trans (hK₁domain.trans stage.domain_subset))
      κ κ_pos hcurrentElliptic
  refine ⟨gradientData, ?_⟩
  refine ⟨
    { domain := interior K₀
      domain_open := isOpen_interior
      target_subset := htargetK₀
      domain_subset := interior_subset.trans
        (hK₀domain.trans stage.domain_subset)
      cutoff := τ
      cutoff_smooth := hτ
      cutoff_compact := hτc
      cutoff_one := ?_
      ready := Classical.choice readyNext }⟩
  intro x hx
  exact hτpoint x (interior_subset hx)

/-- Iterate a coefficient-changing stage successor from depth two.  The
result retains the final stage and, unlike a readiness-only induction, also
returns the genuinely constructed gradient jet at every requested depth at
least three. -/
theorem NestedLoadReadyStage.exists_gradient_addThree_of_successor
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w} {target U : Set Plane}
    (stageTwo : NestedLoadReadyStage 2 w a state target U)
    (successor : ∀ s : ℕ,
      NestedLoadReadyStage (s + 1) w a state target U →
        ∃ _ : FiniteGradientJetData (s + 2) w state target,
          Nonempty (NestedLoadReadyStage (s + 2) w a state target U)) :
    ∀ r : ℕ,
      ∃ _ : FiniteGradientJetData (r + 3) w state target,
        Nonempty (NestedLoadReadyStage (r + 3) w a state target U) := by
  intro r
  induction r with
  | zero =>
      simpa using successor 1 stageTwo
  | succ r ih =>
      obtain ⟨_data, stageNext⟩ := ih
      obtain ⟨stage⟩ := stageNext
      simpa only [Nat.succ_eq_add_one] using successor (r + 2) stage

/-- The constructed nested-cutoff successor iterates to every finite gradient
depth at least three.  Each requested depth is allowed to choose its own
finite chain, which is exactly the independence accepted by
`exists_contDiff_infty_ae_of_finiteGradientData`. -/
theorem NestedLoadReadyStage.exists_gradient_addThree
    {U target : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (source : Plane → ℝ) (hsource : ContDiff ℝ ∞ source)
    (hsourcec : HasCompactSupport source)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ source x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, source x * φ x)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (target_compact : IsCompact target)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ U, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j)
    (stageTwo : NestedLoadReadyStage 2 w a state target U) :
    ∀ r : ℕ,
      ∃ _ : FiniteGradientJetData (r + 3) w state target,
        Nonempty (NestedLoadReadyStage (r + 3) w a state target U) :=
  NestedLoadReadyStage.exists_gradient_addThree_of_successor stageTwo
    (fun s stage ↦ stage.successor_nonempty s w a state
      source hsource hsourcec hequation hac has target_compact
      κ κ_pos elliptic_on)

/-- A depth-one gradient jet and a depth-two nested-readiness stage generate
the odd depths `2*order+1` required by the scalar all-orders endpoint.  The
finite construction for each order is independent; no infinite nested family
of open sets is asserted. -/
theorem NestedLoadReadyStage.oddGradientData_nonempty_of_successor
    {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w} {target U : Set Plane}
    (dataOne : FiniteGradientJetData 1 w state target)
    (stageTwo : NestedLoadReadyStage 2 w a state target U)
    (successor : ∀ s : ℕ,
      NestedLoadReadyStage (s + 1) w a state target U →
        ∃ _ : FiniteGradientJetData (s + 2) w state target,
          Nonempty (NestedLoadReadyStage (s + 2) w a state target U)) :
    Nonempty (∀ order : ℕ,
      FiniteGradientJetData (2 * order + 1) w state target) := by
  let higher (r : ℕ) :
      ∃ _ : FiniteGradientJetData (r + 3) w state target,
        Nonempty (NestedLoadReadyStage (r + 3) w a state target U) :=
    NestedLoadReadyStage.exists_gradient_addThree_of_successor
      stageTwo successor r
  refine ⟨fun order ↦ ?_⟩
  cases order with
  | zero => simpa using dataOne
  | succ order =>
      let data := Classical.choose (higher (2 * order))
      have hdepth : 2 * (order + 1) + 1 = 2 * order + 3 := by omega
      rw [hdepth]
      exact data

/-- Iterate any verified one-order root-readiness successor from a depth-two
base.  This is a purely dependent arithmetic lemma.  Its fixed-coefficient
hypothesis must be established independently; the geometric successor
`loadReadySucc_nonempty` changes the localized coefficient and therefore does
not instantiate it directly. -/
theorem loadReady_addTwo_nonempty_of_succ
    {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (readyTwo : LoadReadyCycleData 2 w a state)
    (successor : ∀ s : ℕ, LoadReadyCycleData (s + 1) w a state →
      Nonempty (LoadReadyCycleData (s + 2) w a state)) :
    ∀ m : ℕ, Nonempty (LoadReadyCycleData (m + 2) w a state) := by
  intro m
  induction m with
  | zero => exact ⟨readyTwo⟩
  | succ m ih =>
      obtain ⟨ready⟩ := ih
      simpa only [Nat.succ_eq_add_one] using successor (m + 1) ready

/-- One preparatory elliptic gain turns a retained smooth-load equation into
the second-ready root needed by the forward recursion.  The gain is performed
from the ordinary localized parent first; its newly constructed third columns
are then fed back into the retained equation.  Thus no third derivative of the
unknown is assumed in order to produce that same derivative. -/
theorem secondReady_nonempty
    {U : Set Plane} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (s : Plane → ℝ) (hs : ContDiff ℝ ∞ s)
    (hsc : HasCompactSupport s)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ s x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, s x * φ x)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (patch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    {V : Set Plane} (hVU : V ⊆ U) (hVpatch : V ⊆ patch.V)
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V) :
    ∃ _ : FiniteGradientJetData 1 w state V,
      Nonempty (SecondReadyCycleData w
        (VariableEllipticCutoffSource.coefficient ζ a) state) := by
  let retained := localEquationWithLoadData w a state s hs hsc hequation
  let retainedV := retained.restrict hVU
  let level : Level volume w 0 := { state := fun _ ↦ state }
  let cycles : ∀ word : DirectionWord 0,
      ParentCycleData w (VariableEllipticCutoffSource.coefficient χ a)
        (level.state word) :=
    fun _ ↦ retained.seed.toParent χ hχ hχc hχU hac has
  obtain ⟨step, _hstep⟩ := exists_step_with_cutoff
    w (VariableEllipticCutoffSource.coefficient χ a)
      level patch cycles ψ hψ hψc hψV
  let root : DirectionWord 0 := ⟨[], rfl⟩
  let columns : ∀ k,
      GlobalWeakH2State.LocalThirdColumn volume w state k patch.V :=
    fun k ↦ step.data root k
  let gradientData : FiniteGradientJetData 1 w state V :=
    (FiniteGradientJetData.ofLocalThirdColumns state columns).restrict hVpatch
  refine ⟨gradientData, ?_⟩
  refine ⟨retainedV.toSecondReady ζ hζ hζc hζV hac has
    gradientData (by simp [retainedV, retained, localEquationWithLoadData,
      LocalEquationFirstJet.WithLoadData.restrict,
      LocalEquationFirstJet.restrict, localEquationFirstJet]) gradientData ?_⟩
  intro j directions hlength x hx
  cases directions with
  | nil => rfl
  | cons i tail =>
      have hlength' : (i :: tail).length ≤ 1 := by
        simpa [retainedV, retained, localEquationWithLoadData,
          LocalEquationFirstJet.WithLoadData.restrict,
          LocalEquationFirstJet.restrict, localEquationFirstJet] using hlength
      have htail : tail = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_cons] at hlength'
        omega
      subst tail
      rfl

/-- Construct the first nested-readiness stage directly from the physical
smooth-load equation.  Four compact buffers separate the fixed target, the
output readiness cutoff, the analytic cutoff, and the coefficient cutoff.
The preparatory elliptic gain also returns the genuine depth-one gradient jet
on the target. -/
theorem nestedLoadReadyOne_nonempty
    {U target : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (source : Plane → ℝ) (hsource : ContDiff ℝ ∞ source)
    (hsourcec : HasCompactSupport source)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ source x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, source x * φ x)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (target_compact : IsCompact target)
    (U_open : IsOpen U) (target_subset_U : target ⊆ U)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ U, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j) :
    ∃ _ : FiniteGradientJetData 1 w state target,
      Nonempty (NestedLoadReadyStage 1 w a state target U) := by
  obtain ⟨K₀, hK₀, _hK₀closed, htargetK₀, hK₀U⟩ :=
    exists_compact_closed_between target_compact U_open target_subset_U
  obtain ⟨K₁, hK₁, _hK₁closed, hK₀K₁, hK₁U⟩ :=
    exists_compact_closed_between hK₀ U_open hK₀U
  obtain ⟨K₂, hK₂, _hK₂closed, hK₁K₂, hK₂U⟩ :=
    exists_compact_closed_between hK₁ U_open hK₁U
  obtain ⟨K₃, hK₃, _hK₃closed, hK₂K₃, hK₃U⟩ :=
    exists_compact_closed_between hK₂ U_open hK₂U
  obtain ⟨ζ, hζ, hζc, hζsupp, _hζevent, hζpoint⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      hK₀ isOpen_interior hK₀K₁
  obtain ⟨ψ, hψ, hψc, hψsupp, _hψevent, hψpoint⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      hK₁ isOpen_interior hK₁K₂
  obtain ⟨χ, hχ, hχc, hχsupp, _hχevent, hχpoint⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open hK₃ U_open hK₃U
  have hψK₃ : tsupport ψ ⊆ interior K₃ :=
    hψsupp.trans (interior_subset.trans hK₂K₃)
  obtain ⟨patch, hpatchV⟩ :=
    PatchData.nonempty_localized_ofCompactPlateau
      (w := w) a has χ hχ hχc hψc isOpen_interior hψK₃
      (fun y hy ↦ hχpoint y (interior_subset hy)) κ κ_pos
      (fun y hy ξ ↦ elliptic_on y
        (hK₃U (interior_subset hy)) ξ)
  have hVpatch : interior K₁ ⊆ patch.V := by
    rw [hpatchV]
    intro x hx
    apply subset_tsupport ψ
    change ψ x ≠ 0
    rw [hψpoint x (interior_subset hx)]
    norm_num
  obtain ⟨dataV, ready_nonempty⟩ := secondReady_nonempty
    w a state source hsource hsourcec hequation
      χ hχ hχc hχsupp hac has patch ψ hψ hψc
      (by rw [hpatchV])
      (interior_subset.trans hK₁U) hVpatch ζ hζ hζc hζsupp
  obtain ⟨ready⟩ := ready_nonempty
  have htargetV : target ⊆ interior K₁ :=
    htargetK₀.trans (interior_subset.trans hK₀K₁)
  refine ⟨dataV.restrict htargetV, ?_⟩
  refine ⟨
    { domain := interior K₀
      domain_open := isOpen_interior
      target_subset := htargetK₀
      domain_subset := interior_subset.trans hK₀U
      cutoff := ζ
      cutoff_smooth := hζ
      cutoff_compact := hζc
      cutoff_one := ?_
      ready := ready.toLoadReadyOne }⟩
  intro x hx
  exact hζpoint x (interior_subset hx)

/-- The smooth physical equation, local uniform ellipticity, and one compact
target construct the complete odd-depth gradient family needed for interior
smoothness.  Every finite depth uses a finite nested-cutoff chain; there is no
fixed-cutoff or infinite-intersection premise. -/
theorem oddGradientData_nonempty
    {U target : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (source : Plane → ℝ) (hsource : ContDiff ℝ ∞ source)
    (hsourcec : HasCompactSupport source)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ source x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, source x * φ x)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (target_compact : IsCompact target)
    (U_open : IsOpen U) (target_subset_U : target ⊆ U)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ U, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j) :
    Nonempty (∀ order : ℕ,
      FiniteGradientJetData (2 * order + 1) w state target) := by
  obtain ⟨dataOne, stageOne_nonempty⟩ := nestedLoadReadyOne_nonempty
    w a state source hsource hsourcec hequation hac has target_compact
      U_open target_subset_U κ κ_pos elliptic_on
  obtain ⟨stageOne⟩ := stageOne_nonempty
  obtain ⟨_dataTwo, stageTwo_nonempty⟩ := stageOne.successor_nonempty
    0 w a state source hsource hsourcec hequation hac has target_compact
      κ κ_pos elliptic_on
  obtain ⟨stageTwo⟩ := stageTwo_nonempty
  exact NestedLoadReadyStage.oddGradientData_nonempty_of_successor
    dataOne stageTwo (fun s stage ↦ stage.successor_nonempty s w a state
      source hsource hsourcec hequation hac has target_compact
      κ κ_pos elliptic_on)

/-- The same finite construction retained at its stronger interface: for
every requested odd depth it returns the actual nested domain, cutoff
coefficient and root readiness, not only the resulting gradient jet. -/
theorem oddNestedLoadReadyStage_nonempty
    {U target : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (source : Plane → ℝ) (hsource : ContDiff ℝ ∞ source)
    (hsourcec : HasCompactSupport source)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ source x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, source x * φ x)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (target_compact : IsCompact target)
    (U_open : IsOpen U) (target_subset_U : target ⊆ U)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ U, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j) :
    Nonempty (∀ order : ℕ,
      NestedLoadReadyStage (2 * order + 1) w a state target U) := by
  obtain ⟨_dataOne, stageOne_nonempty⟩ := nestedLoadReadyOne_nonempty
    w a state source hsource hsourcec hequation hac has target_compact
      U_open target_subset_U κ κ_pos elliptic_on
  obtain ⟨stageOne⟩ := stageOne_nonempty
  obtain ⟨_dataTwo, stageTwo_nonempty⟩ := stageOne.successor_nonempty
    0 w a state source hsource hsourcec hequation hac has target_compact
      κ κ_pos elliptic_on
  obtain ⟨stageTwo⟩ := stageTwo_nonempty
  let higher (r : ℕ) :
      ∃ _ : FiniteGradientJetData (r + 3) w state target,
        Nonempty (NestedLoadReadyStage (r + 3) w a state target U) :=
    NestedLoadReadyStage.exists_gradient_addThree_of_successor stageTwo
      (fun s stage ↦ stage.successor_nonempty s w a state
        source hsource hsourcec hequation hac has target_compact
        κ κ_pos elliptic_on) r
  refine ⟨fun order ↦ ?_⟩
  cases order with
  | zero => simpa using stageOne
  | succ order =>
      have hdepth : 2 * (order + 1) + 1 = 2 * order + 3 := by omega
      rw [hdepth]
      exact Classical.choice (Classical.choose_spec (higher (2 * order)))

/-- Two successive genuine analytic levels feed back into the retained root
equation and make its localized source ready through depth two.  This is the
first nontrivial complete forward cycle: the fourth-order root jet is built
from successor equations rather than supplied as a premise. -/
theorem loadReadyTwo_nonempty
    {U : Set Plane} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (s : Plane → ℝ) (hs : ContDiff ℝ ∞ s)
    (hsc : HasCompactSupport s)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ s x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, s x * φ x)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (χ₀ : Plane → ℝ) (hχ₀ : ContDiff ℝ ∞ χ₀)
    (hχ₀c : HasCompactSupport χ₀) (hχ₀U : tsupport χ₀ ⊆ U)
    (patch₀ : PatchData w
      (VariableEllipticCutoffSource.coefficient χ₀ a))
    (ψ₀ : Plane → ℝ) (hψ₀ : ContDiff ℝ ∞ ψ₀)
    (hψ₀c : HasCompactSupport ψ₀) (hψ₀V : tsupport ψ₀ ⊆ patch₀.V)
    {F : Set Plane} (hFU : F ⊆ U) (hFpatch₀ : F ⊆ patch₀.V)
    (ζ₀ : Plane → ℝ) (hζ₀ : ContDiff ℝ ∞ ζ₀)
    (hζ₀c : HasCompactSupport ζ₀) (hζ₀F : tsupport ζ₀ ⊆ F)
    (patch₁ : PatchData w
      (VariableEllipticCutoffSource.coefficient ζ₀ a))
    (ψ₁ : Plane → ℝ) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₁c : HasCompactSupport ψ₁) (hψ₁V : tsupport ψ₁ ⊆ patch₁.V)
    (hψ₁one : ∀ x ∈ F, ψ₁ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ₂ : Plane → ℝ) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hχ₂c : HasCompactSupport χ₂) (hχ₂F : tsupport χ₂ ⊆ F)
    (patch₂ : PatchData w
      (VariableEllipticCutoffSource.coefficient χ₂
        (VariableEllipticCutoffSource.coefficient ζ₀ a)))
    (ψ₂ : Plane → ℝ) (hψ₂ : ContDiff ℝ ∞ ψ₂)
    (hψ₂c : HasCompactSupport ψ₂) (hψ₂V : tsupport ψ₂ ⊆ patch₂.V)
    (hψ₂one : ∀ x ∈ F, ψ₂ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (τ : Plane → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (hτc : HasCompactSupport τ) (hτF : tsupport τ ⊆ F) :
    Nonempty (LoadReadyCycleData 2 w
      (VariableEllipticCutoffSource.coefficient τ a) state) := by
  obtain ⟨_gradientData, ready_nonempty⟩ := secondReady_nonempty
    w a state s hs hsc hequation
    χ₀ hχ₀ hχ₀c hχ₀U hac has patch₀ ψ₀ hψ₀ hψ₀c hψ₀V
      hFU hFpatch₀ ζ₀ hζ₀ hζ₀c hζ₀F
  obtain ⟨ready⟩ := ready_nonempty
  let level₀ : Level volume w 0 := { state := fun _ ↦ state }
  let cycles₀ : ∀ word : DirectionWord 0,
      SecondReadyCycleData w
        (VariableEllipticCutoffSource.coefficient ζ₀ a)
        (level₀.state word) := fun _ ↦ ready
  obtain ⟨step₁, children₁⟩ :=
    exists_step_and_successorLocalEquationFirstJetsOfSecondReady
      w (VariableEllipticCutoffSource.coefficient ζ₀ a)
        level₀ patch₁ cycles₀ ψ₁ hψ₁ hψ₁c hψ₁V hψ₁one
  have hstep₁plateau : ∀ x ∈ F,
      step₁.1.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    simpa [step₁.2] using hψ₁one x hx
  let bridge₀ : FiniteGradientLevelData 0 w state F :=
    FiniteGradientLevelData.base state
  let bridge₁ : FiniteGradientLevelData 1 w state F :=
    bridge₀.succ step₁.1 hstep₁plateau
  let cycles₁ : ∀ child : DirectionWord 1,
      ParentCycleData w
        (VariableEllipticCutoffSource.coefficient χ₂
          (VariableEllipticCutoffSource.coefficient ζ₀ a))
        (bridge₁.level.state child) := fun child ↦
    (children₁ child).toParent χ₂ hχ₂ hχ₂c hχ₂F
      patch₁.a_compact patch₁.a_smooth
  obtain ⟨step₂, hstep₂⟩ := exists_step_with_cutoff
    w (VariableEllipticCutoffSource.coefficient χ₂
      (VariableEllipticCutoffSource.coefficient ζ₀ a))
      bridge₁.level patch₂ cycles₁ ψ₂ hψ₂ hψ₂c hψ₂V
  have hstep₂plateau : ∀ x ∈ F,
      step₂.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    simpa [hstep₂] using hψ₂one x hx
  let bridge₂ : FiniteGradientLevelData 2 w state F :=
    bridge₁.succ step₂ hstep₂plateau
  exact ⟨loadReadyOfFiniteGradientLevel 2 w a state s hs hsc hequation
    hac has hFU τ hτ hτc hτF bridge₂⟩

end SteklovLean.SmoothDirectionalLoadJet

section AxiomCheck

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.ofBaseEquationFiniteReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.ofBaseEquationFiniteReady

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.localEquationWithLoadData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.localEquationWithLoadData

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.loadReadyOfFiniteGradientLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.loadReadyOfFiniteGradientLevel

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.loadReadySuccWithGradient_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.loadReadySuccWithGradient_nonempty

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.loadReadySucc_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.loadReadySucc_nonempty

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.nestedLoadReadyOne_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.nestedLoadReadyOne_nonempty

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.oddGradientData_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.oddGradientData_nonempty

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.oddNestedLoadReadyStage_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.oddNestedLoadReadyStage_nonempty

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.NestedLoadReadyStage.replaceValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.NestedLoadReadyStage.replaceValue

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.NestedLoadReadyStage.successor_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.NestedLoadReadyStage.successor_nonempty

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.NestedLoadReadyStage.exists_gradient_addThree_of_successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.NestedLoadReadyStage.exists_gradient_addThree_of_successor

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.NestedLoadReadyStage.exists_gradient_addThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.NestedLoadReadyStage.exists_gradient_addThree

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.NestedLoadReadyStage.oddGradientData_nonempty_of_successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.NestedLoadReadyStage.oddGradientData_nonempty_of_successor

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.loadReady_addTwo_nonempty_of_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.loadReady_addTwo_nonempty_of_succ

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.secondReady_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.secondReady_nonempty

/-- info: 'SteklovLean.SmoothDirectionalLoadJet.loadReadyTwo_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothDirectionalLoadJet.loadReadyTwo_nonempty

end AxiomCheck
