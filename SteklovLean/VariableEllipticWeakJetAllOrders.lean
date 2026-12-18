module

public import SteklovLean.VariableEllipticWeakJetLevelAssembly
public import SteklovLean.FiniteWeakJetSobolev
public import SteklovLean.SmoothDirectionalLoadJet

@[expose] public section

/-!
# Arbitrary-order smoothness from the shrinking variable-elliptic bootstrap

This module converts the gradient-indexed finite jets used by the elliptic
recursion into ordinary scalar jets.  It then feeds independently constructed
finite depths into the all-orders Sobolev compatibility endpoint.
-/

noncomputable section

open Filter Function MeasureTheory Module Set
open scoped ContDiff

namespace SteklovLean.VariableEllipticWeakJetAllOrders

open WeakDeriv VariableEllipticWeakDivergence
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly

set_option autoImplicit false

abbrev Plane := ℝ × ℝ

/-- The ordinary coordinate plane equipped with the Euclidean product norm.
The `WithLp 2` wrapper is needed because the native product norm on
`ℝ × ℝ` is the maximum norm, so it does not carry the intended inner
product structure. -/
abbrev PlaneL2 := WithLp 2 Plane

/-- The canonical linear identification from ordinary pair coordinates to
the Euclidean `WithLp 2` realization. -/
def pairL2Equiv : Plane ≃L[ℝ] PlaneL2 :=
  (WithLp.linearEquiv 2 ℝ Plane).symm.toContinuousLinearEquiv

/-- The standard orthonormal basis of the Euclidean pair realization. -/
def pairL2OrthonormalBasis : OrthonormalBasis (Fin 2) ℝ PlaneL2 :=
  ((OrthonormalBasis.singleton (Fin 1) ℝ).prod
    (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
      (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)

/-- The Euclidean pair identification sends the algebraic coordinate basis
to the standard orthonormal basis. -/
theorem pairL2Equiv_finTwoProd (i : Fin 2) :
    pairL2Equiv (Basis.finTwoProd ℝ i) = pairL2OrthonormalBasis i := by
  fin_cases i
  · change pairL2Equiv (Basis.finTwoProd ℝ 0) = pairL2OrthonormalBasis 0
    unfold pairL2OrthonormalBasis
    rw [OrthonormalBasis.reindex_apply]
    rw [show (0 : Fin 2) = Fin.castAdd 1 0 by rfl,
      finSumFinEquiv_symm_apply_castAdd]
    simp [pairL2Equiv, Basis.finTwoProd_zero]
  · change pairL2Equiv (Basis.finTwoProd ℝ 1) = pairL2OrthonormalBasis 1
    unfold pairL2OrthonormalBasis
    rw [OrthonormalBasis.reindex_apply]
    rw [show (1 : Fin 2) = Fin.last 1 by rfl,
      finSumFinEquiv_symm_last]
    simp [pairL2Equiv, Basis.finTwoProd_one]

/-- Read a gradient-indexed jet as the scalar jet whose last (oldest)
direction selects the gradient component. -/
def scalarJet {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U) :
    List (Fin 2) → Plane → ℝ := fun directions ↦
  if h : directions = [] then state.value
  else data.jet (directions.getLast h) directions.dropLast

@[simp] theorem scalarJet_nil
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U) :
    scalarJet data [] = state.value := by
  simp [scalarJet]

/-- The scalar reading has every local weak graph through total order
`m+2`: order zero uses the state's genuine first derivative, while all later
orders are the stored finite gradient jet. -/
theorem scalarJet_weak
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U)
    (q : Fin 2) (directions : List (Fin 2))
    (hlength : directions.length < m + 2) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (scalarJet data directions) (scalarJet data (q :: directions))
      (w q) U := by
  cases directions with
  | nil =>
      have H : HasWeakLineDerivAtOnLocallyL2 volume
          state.value (state.gradient q) (w q) U := by
        refine ⟨(state.first q).toOn, ?_⟩
        intro K _ _
        exact ⟨state.value_memLp.restrict K,
          (state.gradient_memLp q).restrict K⟩
      simpa [scalarJet, data.gradient_eq] using H
  | cons i tail =>
      have hatom : (i :: tail).dropLast.length ≤ m := by
        rw [List.length_dropLast]
        simp only [List.length_cons] at hlength ⊢
        omega
      have H := data.weak q ((i :: tail).getLast (by simp))
        (i :: tail).dropLast hatom
      cases tail with
      | nil =>
          simpa [scalarJet] using H
      | cons j rest =>
          simpa [scalarJet, List.dropLast_cons_cons,
            List.getLast_cons_cons] using H

/-- Independently constructed finite gradient jets of every requested depth
give one smooth representative of their common scalar root.  No common
coefficient or readiness family is required here: all compatibility needed by
the Sobolev endpoint is carried by the literal root `state.value` and by
restriction of every jet to the same core.  This is the endpoint suited to an
outer elliptic induction whose cutoff coefficient changes at each depth. -/
theorem exists_contDiff_infty_ae_of_finiteGradientData
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : Plane ≃L[ℝ] F) (b : OrthonormalBasis (Fin 2) ℝ F)
    {core : Set Plane} {O : Set F}
    (w : Fin 2 → Plane) (hw : ∀ i, L (w i) = b i)
    (state : GlobalWeakH2State volume w)
    (gradientData : ∀ order : ℕ,
      FiniteGradientJetData (2 * order + 1) w state core)
    (hO : IsOpen O)
    (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψcore : tsupport ψ ⊆ L '' core)
    (hψone : ∀ y ∈ O, ψ y = 1) :
    ∃ r : F → ℝ, ContDiffOn ℝ ∞ r O ∧
      (state.value ∘ L.symm) =ᵐ[volume.restrict O] r := by
  let transportedJet : ℕ → List (Fin 2) → F → ℝ :=
    fun order directions ↦ scalarJet (gradientData order) directions ∘ L.symm
  have hroot (order : ℕ) :
      transportedJet order [] = state.value ∘ L.symm := by
    simp only [transportedJet, scalarJet_nil]
  have hweak (order : ℕ) (q : Fin 2) (directions : List (Fin 2))
      (hlength : directions.length < 2 * (order + 1)) :
      HasWeakLineDerivAtOnLocallyL2 volume
        (transportedJet order directions)
        (transportedJet order (q :: directions)) (b q) (L '' core) := by
    have Hsource := scalarJet_weak (gradientData order) q directions (by
      omega)
    have H := LinearWeakHarmonicTransport.weak_graph
      (volume : Measure Plane) (volume : Measure F) L Hsource
    simpa only [transportedJet, hw q] using H
  exact FiniteWeakJetSobolev.exists_contDiff_infty_ae_of_local_weak_jets
    b hO ψ hψ hψc hψcore hψone
      (state.value ∘ L.symm) transportedJet hroot hweak

/-- Pair-coordinate form of the arbitrary finite-jet endpoint.  It uses the
canonical Euclidean realization internally and returns both the smooth
representative and the almost-everywhere equality in the original
`ℝ × ℝ` coordinates.  Preservation of Lebesgue measure by `WithLp.toLp`
is supplied by Mathlib, rather than assumed. -/
theorem exists_contDiff_infty_ae_of_finiteGradientData_plane
    {core O : Set Plane}
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (gradientData : ∀ order : ℕ,
      FiniteGradientJetData (2 * order + 1) (Basis.finTwoProd ℝ) state core)
    (hO : IsOpen O)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψcore : tsupport ψ ⊆ core)
    (hψone : ∀ y ∈ O, ψ y = 1) :
    ∃ r : Plane → ℝ, ContDiffOn ℝ ∞ r O ∧
      state.value =ᵐ[volume.restrict O] r := by
  let L : Plane ≃L[ℝ] PlaneL2 := pairL2Equiv
  let b : OrthonormalBasis (Fin 2) ℝ PlaneL2 := pairL2OrthonormalBasis
  have hOF : IsOpen (L '' O) := L.isOpenMap O hO
  have hψF : ContDiff ℝ ∞ (ψ ∘ L.symm) := hψ.comp L.symm.contDiff
  have hψFc : HasCompactSupport (ψ ∘ L.symm) :=
    hψc.comp_homeomorph L.symm.toHomeomorph
  have hψFcore : tsupport (ψ ∘ L.symm) ⊆ L '' core := by
    intro y hy
    have hy' : L.symm y ∈ tsupport ψ := by
      exact (Set.ext_iff.mp
        (tsupport_comp_eq_preimage ψ L.symm.toHomeomorph) y).mp (by
          simpa using hy)
    exact ⟨L.symm y, hψcore hy', by simp⟩
  have hψFone : ∀ y ∈ L '' O, (ψ ∘ L.symm) y = 1 := by
    rintro y ⟨x, hx, rfl⟩
    simpa using hψone x hx
  obtain ⟨rF, hrFsmooth, hrFae⟩ :=
    exists_contDiff_infty_ae_of_finiteGradientData
      L b (Basis.finTwoProd ℝ) (fun i ↦ pairL2Equiv_finTwoProd i)
        state gradientData hOF (ψ ∘ L.symm) hψF hψFc hψFcore hψFone
  refine ⟨rF ∘ L, hrFsmooth.image_comp_contDiff L.contDiff, ?_⟩
  have hmp : MeasurePreserving (L : Plane → PlaneL2)
      (volume.restrict O) (volume.restrict (L '' O)) :=
    (WithLp.volume_preserving_toLp ℝ ℝ).restrict_image_emb
      L.toHomeomorph.measurableEmbedding O
  have hpull := hmp.quasiMeasurePreserving.ae_eq_comp hrFae
  simpa [Function.comp_def] using hpull

/-- End-to-end interior regularity for a smooth compactly extended uniformly
elliptic divergence equation with a smooth compact load.  All finite gradient
jets are constructed by the nested changing-cutoff bootstrap, then consumed
by the common-root Sobolev endpoint. -/
theorem exists_contDiff_infty_ae_of_smoothLoadEquation
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : Plane ≃L[ℝ] F) (b : OrthonormalBasis (Fin 2) ℝ F)
    {U target : Set Plane} {O : Set F}
    (w : Fin 2 → Plane) (hw : ∀ i, L (w i) = b i)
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
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j)
    (hO : IsOpen O)
    (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψtarget : tsupport ψ ⊆ L '' target)
    (hψone : ∀ y ∈ O, ψ y = 1) :
    ∃ r : F → ℝ, ContDiffOn ℝ ∞ r O ∧
      (state.value ∘ L.symm) =ᵐ[volume.restrict O] r := by
  obtain ⟨gradientData⟩ :=
    SmoothDirectionalLoadJet.oddGradientData_nonempty
      w a state source hsource hsourcec hequation hac has target_compact
        U_open target_subset_U κ κ_pos elliptic_on
  exact exists_contDiff_infty_ae_of_finiteGradientData
    L b w hw state gradientData hO ψ hψ hψc hψtarget hψone

/-- Plane-coordinate end-to-end regularity for a smooth uniformly elliptic
divergence equation.  All recursive jets are constructed internally and the
result is returned in the same ordinary pair coordinates as the equation. -/
theorem exists_contDiff_infty_ae_of_smoothLoadEquation_plane
    {U target O : Set Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (source : Plane → ℝ) (hsource : ContDiff ℝ ∞ source)
    (hsourcec : HasCompactSupport source)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x *
          fderiv ℝ φ x (Basis.finTwoProd ℝ i)) volume ∧
      Integrable (fun x ↦ source x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x *
          fderiv ℝ φ x (Basis.finTwoProd ℝ i)) =
        ∫ x, source x * φ x)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (target_compact : IsCompact target)
    (U_open : IsOpen U) (target_subset_U : target ⊆ U)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ U, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j)
    (hO : IsOpen O)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψtarget : tsupport ψ ⊆ target)
    (hψone : ∀ y ∈ O, ψ y = 1) :
    ∃ r : Plane → ℝ, ContDiffOn ℝ ∞ r O ∧
      state.value =ᵐ[volume.restrict O] r := by
  obtain ⟨gradientData⟩ :=
    SmoothDirectionalLoadJet.oddGradientData_nonempty
      (Basis.finTwoProd ℝ) a state source hsource hsourcec hequation
        hac has target_compact U_open target_subset_U κ κ_pos elliptic_on
  exact exists_contDiff_infty_ae_of_finiteGradientData_plane
    state gradientData hO ψ hψ hψc hψtarget hψone

/-- A shrinking look-ahead at every finite depth supplies one smooth
representative of the original parent scalar on a fixed compact core.  The
look-aheads and their higher derivative representatives may be chosen
independently: restriction to the common core and equality of the scalar root
are the only compatibility used by the Sobolev endpoint. -/
theorem exists_contDiff_infty_ae_of_shrinkingReadyLookaheads
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : Plane ≃L[ℝ] F) (b : OrthonormalBasis (Fin 2) ℝ F)
    {n : ℕ} {U initialDomain core : Set Plane} {O : Set F}
    (w : Fin 2 → Plane) (hw : ∀ i, L (w i) = b i)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ m, ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (initialPlateau : ∀ x ∈ initialDomain,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (lookahead : ∀ m, ShrinkingReadyLookahead m w core initialDomain
      (step.succ volume w))
    (word : DirectionWord n) (hO : IsOpen O)
    (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψcore : tsupport ψ ⊆ L '' core)
    (hψone : ∀ y ∈ O, ψ y = 1) :
    ∃ r : F → ℝ, ContDiffOn ℝ ∞ r O ∧
      ((level.state word).value ∘ L.symm) =ᵐ[volume.restrict O] r := by
  let gradientData (order : ℕ) : FiniteGradientJetData (2 * order + 1) w
      (level.state word) core :=
    ((absoluteGradientBridgeOfForwardStepChain
      level step word (cycles (2 * order) word).cycle
        (cycles (2 * order) word).directions_eq_nil
        (fun x hx ↦ initialPlateau x ((lookahead (2 * order)).domain_subset hx))
        (lookahead (2 * order)).data.chain).1.jetData).restrict
          (lookahead (2 * order)).core_subset
  exact exists_contDiff_infty_ae_of_finiteGradientData
    L b w hw (level.state word) gradientData hO ψ hψ hψc hψcore hψone

/-- End-to-end abstract variable-coefficient regularity constructor.  Smooth
uniformly elliptic coefficients and finite load readiness at every requested
depth construct the shrinking look-aheads internally and yield one smooth
representative of the original parent scalar on the chosen core plateau. -/
theorem exists_contDiff_infty_ae_of_finiteLoadReady
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : Plane ≃L[ℝ] F) (b : OrthonormalBasis (Fin 2) ℝ F)
    {n : ℕ} {U initialDomain core : Set Plane} {O : Set F}
    (w : Fin 2 → Plane) (hw : ∀ i, L (w i) = b i)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ m, ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (initialPlateau : ∀ x ∈ initialDomain,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (core_compact : IsCompact core) (initial_open : IsOpen initialDomain)
    (core_subset : core ⊆ initialDomain)
    (κ : ℝ) (hκ : 0 < κ)
    (elliptic_on : ∀ y ∈ initialDomain, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j)
    (word : DirectionWord n) (hO : IsOpen O)
    (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψcore : tsupport ψ ⊆ L '' core)
    (hψone : ∀ y ∈ O, ψ y = 1) :
    ∃ r : F → ℝ, ContDiffOn ℝ ∞ r O ∧
      ((level.state word).value ∘ L.symm) =ᵐ[volume.restrict O] r := by
  let lookahead (m : ℕ) : ShrinkingReadyLookahead m w core initialDomain
      (step.succ volume w) := Classical.choice
    (shrinkingReadyLookahead_nonempty m w a level step (cycles m)
      hac has initialPlateau core_compact initial_open core_subset
        κ hκ elliptic_on)
  exact exists_contDiff_infty_ae_of_shrinkingReadyLookaheads
    L b w hw a level step cycles initialPlateau lookahead word
      hO ψ hψ hψc hψcore hψone

end SteklovLean.VariableEllipticWeakJetAllOrders

section AxiomCheck

/-- info: 'SteklovLean.VariableEllipticWeakJetAllOrders.scalarJet_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetAllOrders.scalarJet_weak

/-- info: 'SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_finiteGradientData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_finiteGradientData

/-- info: 'SteklovLean.VariableEllipticWeakJetAllOrders.pairL2Equiv_finTwoProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetAllOrders.pairL2Equiv_finTwoProd

/-- info: 'SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_finiteGradientData_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_finiteGradientData_plane

/-- info: 'SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_smoothLoadEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_smoothLoadEquation

/-- info: 'SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_smoothLoadEquation_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_smoothLoadEquation_plane

/-- info: 'SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_shrinkingReadyLookaheads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_shrinkingReadyLookaheads

/-- info: 'SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_finiteLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_finiteLoadReady

end AxiomCheck
