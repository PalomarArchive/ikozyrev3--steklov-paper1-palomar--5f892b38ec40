module

public import SteklovLean.ChartWeakSecond
public import SteklovLean.ChartPush
public import SteklovLean.ContGrad
public import SteklovLean.MeasureFinite
public import SteklovLean.GlobalHessian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# An unweighted chart-local `H²` predicate

This module combines the already fixed weak second-directional-derivative predicate with the
three Euclidean `L²` slots of a single chart reading.  It is a local, unweighted building block:
no comparison between chart transitions, no Riemannian-volume transport, and no weighted global
`W^(2,2)` space are claimed here.
-/

open MeasureTheory Set Bundle Filter
open scoped Manifold ENNReal Topology ContDiff

noncomputable section

namespace SteklovLean.ChartLocalH2

open SteklovLean SteklovLean.ChartBridge SteklovLean.ClosableManifold
open SteklovLean.WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]

/-- The Euclidean `L²` slots and weak second derivatives of a single chart reading.
The first and second derivatives are witnesses rather than pointwise `fderiv`s, so the predicate
can describe genuinely weak functions. This is not yet a chart-invariant manifold Sobolev
predicate. -/
def HasChartH2 (mu : Measure E) (x0 : M) (h : M → ℝ) : Prop :=
  ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
    MemLp (chartRep I x0 h) 2 mu ∧
    (∀ v : E, MemLp (derivOne v) 2 mu) ∧
    (∀ v w : E, MemLp (derivTwo v w) 2 mu) ∧
    (∀ v w : E,
      HasWeakSecondLineDerivAt mu (chartRep I x0 h) (derivOne v) (derivTwo v w) v w)

/-- A chart-local second-order witness with the three measures that occur in the paper's
weighted norm.  `weakMu` is kept separate from `mu0`, `mu1`, and `mu2`: the weak integration by
parts identities use the raw Haar measure, while the three finiteness slots carry the zeroth,
first, and second weighted densities.

This is still a one-chart predicate.  It contains no chart-transition theorem, no Riemannian
volume comparison, and no global `W^(2,2)_δ` construction.  The older `HasChartH2` is the special
case in which all four measures are the same. -/
def HasWeightedChartH2 (weakMu mu0 mu1 mu2 : Measure E) (x0 : M) (h : M → ℝ) : Prop :=
  ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
    MemLp (chartRep I x0 h) 2 mu0 ∧
    (∀ v : E, MemLp (derivOne v) 2 mu1) ∧
    (∀ v w : E, MemLp (derivTwo v w) 2 mu2) ∧
    (∀ v w : E,
      HasWeakSecondLineDerivAt weakMu (chartRep I x0 h) (derivOne v) (derivTwo v w) v w)

/-- The compact-local counterpart of `HasWeightedChartH2`.  Its three `L²` slots are measured
on the displayed compact piece, and its weak identities are tested only there.  In particular it
does not promote a compact overlap witness to a global chart or weighted Sobolev statement. -/
def HasWeightedChartH2On (weakMu mu0 mu1 mu2 : Measure E) (x0 : M) (h : M → ℝ)
    (K : Set E) : Prop :=
  ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
    MemLp (chartRep I x0 h) 2 mu0 ∧
    (∀ v : E, MemLp (derivOne v) 2 mu1) ∧
    (∀ v w : E, MemLp (derivTwo v w) 2 mu2) ∧
    (∀ v w : E,
      HasWeakSecondLineDerivAtOnLocallyL2 weakMu (chartRep I x0 h)
        (derivOne v) (derivTwo v w) v w K)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
/-- A weighted compact chart witness restricts to a smaller compact test domain, with each
weighted slot explicitly restricted to that smaller set.  The raw weak measure is not changed:
only its test domain shrinks.  This is a localization rule, not a chart-overlap or gluing theorem. -/
theorem HasWeightedChartH2On.restrict
    {weakMu mu0 mu1 mu2 : Measure E} {x0 : M} {h : M → ℝ} {K L : Set E}
    (H : HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 h K) (hLK : L ⊆ K) :
    HasWeightedChartH2On I weakMu (mu0.restrict L) (mu1.restrict L) (mu2.restrict L) x0 h L := by
  rcases H with ⟨derivOne, derivTwo, hf, hg, hh, hweak⟩
  refine ⟨derivOne, derivTwo, hf.restrict L, fun v ↦ (hg v).restrict L,
    fun v w ↦ (hh v w).restrict L, fun v w ↦ (hweak v w).restrict hLK⟩

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- A compact-local weighted chart witness is unchanged when its chart reading is replaced by a
pointwise equal reading on the displayed compact domain.  The three `L²` measures are explicitly
restrictions to that domain, so the resulting almost-everywhere replacement is justified only
there; the raw weak identities use the existing local congruence theorem.  This is same-chart
local quotient stability, not a relation between chart transition witnesses or a gluing theorem. -/
theorem HasWeightedChartH2On.congr_chartRep_on_restrict
    {weakMu ν0 ν1 ν2 : Measure E} {x0 : M} {K : Set E} {f g : M → ℝ}
    (H : HasWeightedChartH2On I weakMu (ν0.restrict K) (ν1.restrict K) (ν2.restrict K) x0 f K)
    (hK : MeasurableSet K)
    (hfg : ∀ y ∈ K, chartRep I x0 f y = chartRep I x0 g y) :
    HasWeightedChartH2On I weakMu (ν0.restrict K) (ν1.restrict K) (ν2.restrict K) x0 g K := by
  rcases H with ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
  refine ⟨derivOne, derivTwo, h0.ae_eq (ae_restrict_of_forall_mem hK hfg), h1, h2, ?_⟩
  intro v w
  exact (hweak v w).congr_on hfg (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
/-- A compact weighted chart witness can be viewed with the raw weak measure restricted to any
measurable envelope of its test domain.  Its three weighted `L²` slots are unchanged, while the
underlying weak identities use the proved restricted-measure transport.  This is the precise
same-chart measure normalization needed before applying weak uniqueness on an overlap; it is not
an atlas gluing or a global `W^(2,2)` statement. -/
theorem HasWeightedChartH2On.restrict_weak_measure
    {weakMu mu0 mu1 mu2 : Measure E} {x0 : M} {h : M → ℝ} {K L : Set E}
    (H : HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 h K)
    (hL : MeasurableSet L) (hKL : K ⊆ L) :
    HasWeightedChartH2On I (weakMu.restrict L) mu0 mu1 mu2 x0 h K := by
  rcases H with ⟨derivOne, derivTwo, hf, hg, hh, hweak⟩
  exact ⟨derivOne, derivTwo, hf, hg, hh, fun v w ↦
    (hweak v w).restrict_measure hL hKL⟩

omit [IsManifold I 2 M] in
/-- Two compact weighted chart witnesses for the same chart reading, whose raw weak measures are
`μ` and `μ.restrict L`, have extracted first and ordered-second representatives that agree almost
everywhere on the interior of the compact test piece.  The conclusion is deliberately existential
because each compact witness stores its own representatives.  It is same-chart canonicality over
one common overlap measure, not equality of nonlinear chart-transition formulas or atlas gluing. -/
theorem HasWeightedChartH2On.exists_weak_representatives_agree_on_interior_restrict_measure
    {weakMu mu0 mu1 mu2 nu0 nu1 nu2 : Measure E} [IsFiniteMeasureOnCompacts weakMu]
    {x0 : M} {h : M → ℝ} {K L : Set E}
    (H₁ : HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 h K)
    (H₂ : HasWeightedChartH2On I (weakMu.restrict L) nu0 nu1 nu2 x0 h K)
    (hL : MeasurableSet L) (hKL : K ⊆ L) :
    ∃ (derivOne₁ : E → E → ℝ) (derivTwo₁ : E → E → E → ℝ)
      (derivOne₂ : E → E → ℝ) (derivTwo₂ : E → E → E → ℝ),
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 weakMu (chartRep I x0 h)
        (derivOne₁ v) (derivTwo₁ v w) v w K) ∧
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 (weakMu.restrict L) (chartRep I x0 h)
        (derivOne₂ v) (derivTwo₂ v w) v w K) ∧
      ∀ v w,
        (∀ᵐ z ∂(weakMu.restrict L), z ∈ interior K → derivOne₁ v z = derivOne₂ v z) ∧
          (∀ᵐ z ∂(weakMu.restrict L), z ∈ interior K → derivTwo₁ v w z = derivTwo₂ v w z) := by
  rcases H₁ with ⟨derivOne₁, derivTwo₁, _, _, _, hweak₁⟩
  rcases H₂ with ⟨derivOne₂, derivTwo₂, _, _, _, hweak₂⟩
  refine ⟨derivOne₁, derivTwo₁, derivOne₂, derivTwo₂, hweak₁, hweak₂, ?_⟩
  intro v w
  exact (hweak₁ v w).unique_on_interior_restrict_measure (hweak₂ v w) hL hKL

omit [IsManifold I 2 M] in
/-- Three compact weighted witnesses for one chart reading, with raw weak measures `μ`,
`μ.restrict L`, and `μ.restrict S`, have pairwise compatible first and ordered-second
representatives on the common interior overlap.  The two one-sided comparisons are restricted
to `L ∩ S`; the third comparison is performed after both witnesses are restricted to that same
measure.  This is a finite overlap-consistency lemma, not an atlas-wide representative or a
global `W^(2,2)` construction. -/
theorem HasWeightedChartH2On.exists_three_weak_representatives_agree_on_interior_restrict_inter
    {weakMu mu0 mu1 mu2 nu0 nu1 nu2 xi0 xi1 xi2 : Measure E}
    [IsFiniteMeasureOnCompacts weakMu] {x0 : M} {h : M → ℝ} {K L S : Set E}
    (H₀ : HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 h K)
    (H₁ : HasWeightedChartH2On I (weakMu.restrict L) nu0 nu1 nu2 x0 h K)
    (H₂ : HasWeightedChartH2On I (weakMu.restrict S) xi0 xi1 xi2 x0 h K)
    (hL : MeasurableSet L) (hS : MeasurableSet S)
    (hKL : K ⊆ L) (hKS : K ⊆ S) :
    ∃ (derivOne₀ : E → E → ℝ) (derivTwo₀ : E → E → E → ℝ)
      (derivOne₁ : E → E → ℝ) (derivTwo₁ : E → E → E → ℝ)
      (derivOne₂ : E → E → ℝ) (derivTwo₂ : E → E → E → ℝ),
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 weakMu (chartRep I x0 h)
        (derivOne₀ v) (derivTwo₀ v w) v w K) ∧
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 (weakMu.restrict L) (chartRep I x0 h)
        (derivOne₁ v) (derivTwo₁ v w) v w K) ∧
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 (weakMu.restrict S) (chartRep I x0 h)
        (derivOne₂ v) (derivTwo₂ v w) v w K) ∧
      ∀ v w,
        (∀ᵐ z ∂(weakMu.restrict (L ∩ S)), z ∈ interior K →
          derivOne₀ v z = derivOne₁ v z) ∧
        (∀ᵐ z ∂(weakMu.restrict (L ∩ S)), z ∈ interior K →
          derivOne₀ v z = derivOne₂ v z) ∧
        (∀ᵐ z ∂(weakMu.restrict (L ∩ S)), z ∈ interior K →
          derivOne₁ v z = derivOne₂ v z) ∧
        (∀ᵐ z ∂(weakMu.restrict (L ∩ S)), z ∈ interior K →
          derivTwo₀ v w z = derivTwo₁ v w z) ∧
        (∀ᵐ z ∂(weakMu.restrict (L ∩ S)), z ∈ interior K →
          derivTwo₀ v w z = derivTwo₂ v w z) ∧
        (∀ᵐ z ∂(weakMu.restrict (L ∩ S)), z ∈ interior K →
          derivTwo₁ v w z = derivTwo₂ v w z) := by
  rcases H₀ with ⟨derivOne₀, derivTwo₀, _, _, _, hweak₀⟩
  rcases H₁ with ⟨derivOne₁, derivTwo₁, _, _, _, hweak₁⟩
  rcases H₂ with ⟨derivOne₂, derivTwo₂, _, _, _, hweak₂⟩
  have hKLS : K ⊆ L ∩ S := fun z hz ↦ ⟨hKL hz, hKS hz⟩
  have hLS : MeasurableSet (L ∩ S) := hL.inter hS
  refine ⟨derivOne₀, derivTwo₀, derivOne₁, derivTwo₁, derivOne₂, derivTwo₂,
    hweak₀, hweak₁, hweak₂, ?_⟩
  intro v w
  have h01 := (hweak₀ v w).unique_on_interior_restrict_measure
    (hweak₁ v w) hL hKL
  have h02 := (hweak₀ v w).unique_on_interior_restrict_measure
    (hweak₂ v w) hS hKS
  have h₁' := (hweak₁ v w).restrict_measure hLS hKLS
  have h₂' := (hweak₂ v w).restrict_measure hLS hKLS
  rw [Measure.restrict_restrict_of_subset inter_subset_left] at h₁'
  rw [Measure.restrict_restrict_of_subset inter_subset_right] at h₂'
  have h12 := h₁'.unique_on_interior h₂'
  refine ⟨ae_restrict_of_ae_restrict_of_subset inter_subset_left h01.1,
    ae_restrict_of_ae_restrict_of_subset inter_subset_right h02.1,
    h12.1, ae_restrict_of_ae_restrict_of_subset inter_subset_left h01.2,
    ae_restrict_of_ae_restrict_of_subset inter_subset_right h02.2, h12.2⟩

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Compact-local weighted chart `H²` witnesses are closed under addition on the same displayed
set.  The chart reading, every weighted `L²` slot, and the raw-Haar weak witness are combined
separately; this creates neither chart-transition compatibility nor a global Sobolev object. -/
theorem HasWeightedChartH2On.add {weakMu mu0 mu1 mu2 : Measure E}
    [IsFiniteMeasureOnCompacts weakMu] {x0 : M} {f g : M → ℝ} {K : Set E}
    (hf : HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 f K)
    (hg : HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 g K) :
    HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 (f + g) K := by
  rcases hf with ⟨df1, d2f, hf0, hf1, hf2, hfweak⟩
  rcases hg with ⟨dg1, d2g, hg0, hg1, hg2, hgweak⟩
  refine ⟨df1 + dg1, d2f + d2g, ?_, ?_, ?_, ?_⟩
  · rw [ChartBridge.chartRep_add I x0 f g]
    exact hf0.add hg0
  · intro v
    exact (hf1 v).add (hg1 v)
  · intro v w
    exact (hf2 v w).add (hg2 v w)
  · intro v w
    rw [ChartBridge.chartRep_add I x0 f g]
    change HasWeakSecondLineDerivAtOnLocallyL2 weakMu
      (fun y ↦ chartRep I x0 f y + chartRep I x0 g y)
      (fun y ↦ df1 v y + dg1 v y) (fun y ↦ d2f v w y + d2g v w y) v w K
    exact (hfweak v w).add (hgweak v w)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Compact-local weighted chart `H²` witnesses are closed under scalar multiplication on the
same displayed set.  All three weighted slots and the raw weak identity are rescaled in lockstep,
without asserting a relation between distinct compact sets or charts. -/
theorem HasWeightedChartH2On.smul {weakMu mu0 mu1 mu2 : Measure E}
    [IsFiniteMeasureOnCompacts weakMu] {x0 : M} {f : M → ℝ} {K : Set E}
    (c : ℝ) (hf : HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 f K) :
    HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 (c • f) K := by
  rcases hf with ⟨df1, d2f, hf0, hf1, hf2, hfweak⟩
  refine ⟨(fun v y ↦ c * df1 v y), (fun v w y ↦ c * d2f v w y), ?_, ?_, ?_, ?_⟩
  · rw [ChartBridge.chartRep_smul I x0 c f]
    change MemLp (fun y ↦ c * chartRep I x0 f y) 2 mu0
    exact hf0.const_mul c
  · intro v
    exact (hf1 v).const_mul c
  · intro v w
    exact (hf2 v w).const_mul c
  · intro v w
    rw [ChartBridge.chartRep_smul I x0 c f]
    change HasWeakSecondLineDerivAtOnLocallyL2 weakMu
      (fun y ↦ c * chartRep I x0 f y) (fun y ↦ c * df1 v y)
      (fun y ↦ c * d2f v w y) v w K
    exact (hfweak v w).const_smul c

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
/-- The compact-local weighted chart predicate contains the actual zero function.  Its weak
identities are proved directly from zero integrands, so this does not obtain a zero witness by
assuming the carrier is inhabited. -/
theorem HasWeightedChartH2On.zero {weakMu mu0 mu1 mu2 : Measure E} {x0 : M} {K : Set E} :
    HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 (0 : M → ℝ) K := by
  refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
  · rw [ChartBridge.chartRep_zero]
    exact MemLp.zero'
  · intro v
    exact MemLp.zero'
  · intro v w
    exact MemLp.zero'
  · intro v w
    rw [ChartBridge.chartRep_zero]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro phi _ _ _
      simp
    · intro phi _ _ _
      simp
    · intro L _ _
      exact ⟨MemLp.zero', MemLp.zero', MemLp.zero'⟩

/-- For fixed chart data, compact set, and three displayed weighted measures, the functions
with a compact-local weighted chart `H²` witness form a real submodule.  This packages only the
proved same-chart linearity; it does not glue different compact sets or charts into paper's
global `W^(2,2)_δ`. -/
def weightedChartH2OnSubmodule (weakMu mu0 mu1 mu2 : Measure E)
    [IsFiniteMeasureOnCompacts weakMu] (x0 : M) (K : Set E) : Submodule ℝ (M → ℝ) where
  carrier := {h | HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 h K}
  zero_mem' := HasWeightedChartH2On.zero I
  add_mem' := HasWeightedChartH2On.add I
  smul_mem' := fun c _ hc ↦ HasWeightedChartH2On.smul I c hc

/-- Restriction to a smaller displayed set is a genuine linear map between the corresponding
compact-local weighted chart `H²` submodules.  The function representative and raw weak measure
are unchanged; only the three weighted `L²` measures are restricted.  This is a localization map
for a future cover construction, not a gluing theorem or a global `W^(2,2)_δ` space. -/
def weightedChartH2OnRestrict (weakMu mu0 mu1 mu2 : Measure E)
    [IsFiniteMeasureOnCompacts weakMu] (x0 : M) {K L : Set E} (hLK : L ⊆ K) :
    weightedChartH2OnSubmodule I weakMu mu0 mu1 mu2 x0 K →ₗ[ℝ]
      weightedChartH2OnSubmodule I weakMu (mu0.restrict L) (mu1.restrict L) (mu2.restrict L)
        x0 L where
  toFun h := ⟨h, HasWeightedChartH2On.restrict (I := I) h.2 hLK⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical compact-measure local carrier: at a displayed set `K`, each of the three
weighted slots is measured against the restriction of its ambient measure to `K`.  This is the
measure convention used by the source-overlap construction, packaged separately so that the
unrestricted-measure interface remains available where needed. -/
def compactWeightedChartH2OnSubmodule (weakMu mu0 mu1 mu2 : Measure E)
    [IsFiniteMeasureOnCompacts weakMu] (x0 : M) (K : Set E) : Submodule ℝ (M → ℝ) :=
  weightedChartH2OnSubmodule I weakMu (mu0.restrict K) (mu1.restrict K) (mu2.restrict K) x0 K

/-- Canonical compact-measure restriction.  The nested restrictions obtained from the underlying
witness are normalized using the displayed inclusion, so the codomain has precisely the three
ambient measures restricted to its own set. -/
def compactWeightedChartH2OnRestrict (weakMu mu0 mu1 mu2 : Measure E)
    [IsFiniteMeasureOnCompacts weakMu] (x0 : M) {K L : Set E} (hLK : L ⊆ K) :
    compactWeightedChartH2OnSubmodule I weakMu mu0 mu1 mu2 x0 K →ₗ[ℝ]
      compactWeightedChartH2OnSubmodule I weakMu mu0 mu1 mu2 x0 L where
  toFun h := ⟨h, by
    change HasWeightedChartH2On I weakMu (mu0.restrict L) (mu1.restrict L) (mu2.restrict L)
      x0 (h : M → ℝ) L
    simpa only [Measure.restrict_restrict_of_subset hLK] using
      HasWeightedChartH2On.restrict (I := I) h.2 hLK⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Restricting the canonical compact-measure carrier to the same set is the identity map. -/
theorem compactWeightedChartH2OnRestrict_self (weakMu mu0 mu1 mu2 : Measure E)
    [IsFiniteMeasureOnCompacts weakMu] (x0 : M) (K : Set E) :
    compactWeightedChartH2OnRestrict I weakMu mu0 mu1 mu2 x0 (subset_rfl : K ⊆ K) =
      LinearMap.id := by
  ext h
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Canonical compact-measure restrictions compose along nested displayed sets.  This is only
the presheaf-style localization law; it supplies no converse extension or overlap gluing. -/
theorem compactWeightedChartH2OnRestrict_comp (weakMu mu0 mu1 mu2 : Measure E)
    [IsFiniteMeasureOnCompacts weakMu] (x0 : M) {K L N : Set E}
    (hLK : L ⊆ K) (hNL : N ⊆ L) :
    compactWeightedChartH2OnRestrict I weakMu mu0 mu1 mu2 x0 (hNL.trans hLK) =
      (compactWeightedChartH2OnRestrict I weakMu mu0 mu1 mu2 x0 hNL).comp
        (compactWeightedChartH2OnRestrict I weakMu mu0 mu1 mu2 x0 hLK) := by
  ext h
  rfl

/-- The compact weighted chart predicate, required uniformly on every compact subset of one
displayed test domain.  The three ambient slot measures are restricted separately on each such
compact set, while the raw weak measure is fixed.  This is the local-domain object supplied by
the overlap transport theorem; it is not a global manifold Sobolev space and carries no finite
global norm. -/
def HasWeightedChartH2OnDomain (weakMu mu0 mu1 mu2 : Measure E) (x0 : M) (h : M → ℝ)
    (U : Set E) : Prop :=
  ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ U →
    HasWeightedChartH2On I weakMu (mu0.restrict K) (mu1.restrict K) (mu2.restrict K) x0 h K

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
/-- A domain-level weighted chart witness restricts to a smaller test domain.  Its ambient
measures and weak measure are unchanged; only the class of compact test pieces shrinks. -/
theorem HasWeightedChartH2OnDomain.mono {weakMu mu0 mu1 mu2 : Measure E}
    {x0 : M} {h : M → ℝ} {U V : Set E}
    (H : HasWeightedChartH2OnDomain I weakMu mu0 mu1 mu2 x0 h U) (hVU : V ⊆ U) :
    HasWeightedChartH2OnDomain I weakMu mu0 mu1 mu2 x0 h V := by
  intro K hK hKV
  exact H hK (hKV.trans hVU)

/-- For fixed chart and test domain, functions admitting the exact three weighted local `H²`
slots on every compact test piece form a real submodule.  This packages only pointwise-domain
localization and linearity; it neither identifies distinct chart domains nor performs overlap
gluing. -/
def weightedChartH2OnDomainSubmodule (weakMu mu0 mu1 mu2 : Measure E)
    [IsFiniteMeasureOnCompacts weakMu] (x0 : M) (U : Set E) : Submodule ℝ (M → ℝ) where
  carrier := {h | HasWeightedChartH2OnDomain I weakMu mu0 mu1 mu2 x0 h U}
  zero_mem' := by
    intro K _ _
    exact HasWeightedChartH2On.zero I
  add_mem' := by
    intro f g hf hg K hK hKU
    exact HasWeightedChartH2On.add I (hf hK hKU) (hg hK hKU)
  smul_mem' := by
    intro c f hf K hK hKU
    exact HasWeightedChartH2On.smul I c (hf hK hKU)

/-- Restriction of the domain-level local carrier to a smaller test domain.  The underlying
manifold function and all ambient measures are unchanged; this map only forgets compact test
pieces outside the smaller domain. -/
def weightedChartH2OnDomainRestrict (weakMu mu0 mu1 mu2 : Measure E)
    [IsFiniteMeasureOnCompacts weakMu] (x0 : M) {U V : Set E} (hVU : V ⊆ U) :
    weightedChartH2OnDomainSubmodule I weakMu mu0 mu1 mu2 x0 U →ₗ[ℝ]
      weightedChartH2OnDomainSubmodule I weakMu mu0 mu1 mu2 x0 V where
  toFun h := ⟨h, HasWeightedChartH2OnDomain.mono I h.2 hVU⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Domain restriction to the same test domain is the identity linear map. -/
theorem weightedChartH2OnDomainRestrict_self (weakMu mu0 mu1 mu2 : Measure E)
    [IsFiniteMeasureOnCompacts weakMu] (x0 : M) (U : Set E) :
    weightedChartH2OnDomainRestrict I weakMu mu0 mu1 mu2 x0 (subset_rfl : U ⊆ U) =
      LinearMap.id := by
  ext h
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Domain restrictions compose along nested test domains.  This is a presheaf-style identity
only; it contains no converse extension or compatible-family gluing theorem. -/
theorem weightedChartH2OnDomainRestrict_comp (weakMu mu0 mu1 mu2 : Measure E)
    [IsFiniteMeasureOnCompacts weakMu] (x0 : M) {U V W : Set E}
    (hVU : V ⊆ U) (hWV : W ⊆ V) :
    weightedChartH2OnDomainRestrict I weakMu mu0 mu1 mu2 x0 (hWV.trans hVU) =
      (weightedChartH2OnDomainRestrict I weakMu mu0 mu1 mu2 x0 hWV).comp
        (weightedChartH2OnDomainRestrict I weakMu mu0 mu1 mu2 x0 hVU) := by
  ext h
  rfl

/-- The finite-basis compact overlap fragment of weighted chart `H²`.  Unlike
`HasWeightedChartH2On`, it asks only for the displayed finite basis directions, so it accurately
records what overlap transport currently proves and makes no all-directions or global claim. -/
def HasWeightedChartBasisSecondOn {ι : Type*} [Fintype ι]
    (weakMu mu0 mu1 mu2 : Measure E) (b : Module.Basis ι ℝ E) (x0 : M) (q : M → ℝ)
    (K : Set E) : Prop :=
  ∃ derivOne : ι → E → ℝ, ∃ derivTwo : ι → ι → E → ℝ, ∀ i j,
    HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
      (derivOne i) (derivTwo i j) (b i) (b j) K

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- A weighted compact basis-second fragment supplies the corresponding finite linear
combination in its **second** basis direction, while retaining the same first basis direction.
The reference index is used only to construct the zero-sum witness.  This is a finite
coordinate-span consequence of the displayed witnesses, not an arbitrary-direction closure or
a global weighted `H²` statement. -/
theorem exists_weighted_basis_second_finset_sum_of_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι] {weakMu mu0 mu1 mu2 : Measure E}
    [IsFiniteMeasureOnCompacts weakMu] (b : Module.Basis ι ℝ E) {x0 : M} {q : M → ℝ}
    {K : Set E} (H : HasWeightedChartBasisSecondOn I weakMu mu0 mu1 mu2 b x0 q K)
    (i j0 : ι) (s : Finset ι) (c : ι → ℝ) :
    ∃ derivOne : ι → E → ℝ, ∃ derivTwo : ι → ι → E → ℝ,
      (∀ a d,
        HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
          (derivOne a) (derivTwo a d) (b a) (b d) K) ∧
      HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
        (derivOne i) (fun z ↦ ∑ j ∈ s, c j * derivTwo i j z) (b i)
        (∑ j ∈ s, c j • b j) K := by
  rcases H with ⟨derivOne, derivTwo, hderiv⟩
  refine ⟨derivOne, derivTwo, hderiv, ?_⟩
  have hsum := (hderiv i j0).finset_sum_second_direction s
    (fun j _ ↦ (hderiv i j).const_smul_second_direction (c j))
  simpa only [smul_eq_mul] using hsum

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- A weighted compact basis-second fragment also supplies a finite linear combination in its
**first** basis direction while its second basis direction is fixed.  The reference index only
serves the zero-sum case.  This is still a finite coordinate-span statement and neither creates
an all-directions derivative family nor promotes the compact witness to global weighted `H²`. -/
theorem exists_weighted_basis_first_finset_sum_of_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι] {weakMu mu0 mu1 mu2 : Measure E}
    [IsFiniteMeasureOnCompacts weakMu] (b : Module.Basis ι ℝ E) {x0 : M} {q : M → ℝ}
    {K : Set E} (H : HasWeightedChartBasisSecondOn I weakMu mu0 mu1 mu2 b x0 q K)
    (i0 j : ι) (s : Finset ι) (c : ι → ℝ) :
    ∃ derivOne : ι → E → ℝ, ∃ derivTwo : ι → ι → E → ℝ,
      (∀ a d,
        HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
          (derivOne a) (derivTwo a d) (b a) (b d) K) ∧
      HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
        (fun z ↦ ∑ i ∈ s, c i * derivOne i z)
        (fun z ↦ ∑ i ∈ s, c i * derivTwo i j z)
        (∑ i ∈ s, c i • b i) (b j) K := by
  rcases H with ⟨derivOne, derivTwo, hderiv⟩
  refine ⟨derivOne, derivTwo, hderiv, ?_⟩
  have hsum := (hderiv i0 j).finset_sum_first_direction s
    (fun i _ ↦ hderiv i j) c
  simpa only [smul_eq_mul] using hsum

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- The two finite coordinate closures compose: a weighted compact basis-second fragment gives
an ordered weak-second witness for displayed finite linear combinations in both directions.  The
two reference indices only supply the two zero-sum cases.  This remains a statement about one
compact set, finite coefficients, and the original three weighted slots; it does not claim a
global or arbitrary-direction chart `H²` predicate. -/
theorem exists_weighted_basis_bifinset_sum_of_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι] {weakMu mu0 mu1 mu2 : Measure E}
    [IsFiniteMeasureOnCompacts weakMu] (b : Module.Basis ι ℝ E) {x0 : M} {q : M → ℝ}
    {K : Set E} (H : HasWeightedChartBasisSecondOn I weakMu mu0 mu1 mu2 b x0 q K)
    (i0 j0 : ι) (s t : Finset ι) (a c : ι → ℝ) :
    ∃ derivOne : ι → E → ℝ, ∃ derivTwo : ι → ι → E → ℝ,
      (∀ i j,
        HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
          (derivOne i) (derivTwo i j) (b i) (b j) K) ∧
      HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
        (fun z ↦ ∑ i ∈ s, a i * derivOne i z)
        (fun z ↦ ∑ j ∈ t, c j * (∑ i ∈ s, a i * derivTwo i j z))
        (∑ i ∈ s, a i • b i) (∑ j ∈ t, c j • b j) K := by
  rcases H with ⟨derivOne, derivTwo, hderiv⟩
  refine ⟨derivOne, derivTwo, hderiv, ?_⟩
  have hfirst : ∀ j,
      HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
        (fun z ↦ ∑ i ∈ s, a i * derivOne i z)
        (fun z ↦ ∑ i ∈ s, a i * derivTwo i j z)
        (∑ i ∈ s, a i • b i) (b j) K := by
    intro j
    simpa only [smul_eq_mul] using
      (hderiv i0 j).finset_sum_first_direction s (fun i _ ↦ hderiv i j) a
  have hsum := (hfirst j0).finset_sum_second_direction t
    (fun j _ ↦ (hfirst j).const_smul_second_direction (c j))
  simpa only [smul_eq_mul] using hsum

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- A nonempty finite basis turns the compact finite-coordinate fragment into the full
all-directions compact chart predicate by expanding both directions through `Basis.repr`.
The conclusion remains on the displayed compact set and retains the same raw weak measure and
three weighted slots.  The nonempty-basis hypothesis is explicit because the construction needs
a genuine basis witness to obtain the shared zeroth slot; the zero-dimensional case is not
silently discharged by a vacuous choice. -/
theorem hasWeightedChartH2On_of_basisSecondOn
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {weakMu mu0 mu1 mu2 : Measure E} [IsFiniteMeasureOnCompacts weakMu]
    (b : Module.Basis ι ℝ E) {x0 : M} {q : M → ℝ} {K : Set E}
    (H : HasWeightedChartBasisSecondOn I weakMu mu0 mu1 mu2 b x0 q K) :
    HasWeightedChartH2On I weakMu mu0 mu1 mu2 x0 q K := by
  classical
  let i0 : ι := Classical.choice inferInstance
  rcases H with ⟨derivOne, derivTwo, hderiv⟩
  let D1 : E → E → ℝ := fun v z ↦ ∑ i, b.repr v i * derivOne i z
  let D2 : E → E → E → ℝ := fun v w z ↦
    ∑ j, b.repr w j * (∑ i, b.repr v i * derivTwo i j z)
  have hcombo : ∀ v w : E,
      HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
        (D1 v) (D2 v w) v w K := by
    intro v w
    have hsum := (hderiv i0 i0).finset_sum_first_direction (Finset.univ)
      (fun i _ ↦ hderiv i i0) (b.repr v)
    have hfirst :
        HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
          (D1 v) (fun z ↦ ∑ i, b.repr v i * derivTwo i i0 z) v (b i0) K := by
      simpa only [D1, smul_eq_mul, b.sum_repr] using hsum
    have hsum2 := hfirst.finset_sum_second_direction (Finset.univ)
      (fun j _ ↦ by
        have hj := (hderiv i0 j).finset_sum_first_direction (Finset.univ)
          (fun i _ ↦ hderiv i j) (b.repr v)
        have hj' :
            HasWeightedSecondLineDerivAtOnLocallyL2 weakMu mu0 mu1 mu2 (chartRep I x0 q)
              (D1 v) (fun z ↦ ∑ i, b.repr v i * derivTwo i j z) v (b j) K := by
          simpa only [D1, smul_eq_mul, b.sum_repr] using hj
        exact hj'.const_smul_second_direction (b.repr w j))
    simpa only [D1, D2, smul_eq_mul, b.sum_repr] using hsum2
  refine ⟨D1, D2, ?_, ?_, ?_, ?_⟩
  · exact (hderiv i0 i0).2.1
  · intro v
    exact (hcombo v (b i0)).2.2.1
  · intro v w
    exact (hcombo v w).2.2.2
  · intro v w
    exact (hcombo v w).1

/-- A compact-local raw-Haar second weak witness acquires the three exact chart-weighted `L²`
slots once those slots are obtained by the proved compact density comparison.  Its weak measure
is deliberately unchanged: this is a local measure-side conversion, not a weighted weak identity
or a nonlinear chart-transition theorem. -/
theorem hasWeightedSecondLineDerivAtOnLocallyL2_withChartWeightedSlots
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t0 t1 t2 : ℝ)
    {U K : Set E} {f g h : E → ℝ} {v w : E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 (μ.restrict U) f g h v w K)
    (hK : IsCompact K) (hKU : K ⊆ U) (hKtarget : K ⊆ (extChartAt I x).target) :
    HasWeightedSecondLineDerivAtOnLocallyL2 (μ.restrict U)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t0).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t1).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t2).restrict K) f g h v w K := by
  have hslots := H.2 K hK (subset_rfl)
  have hf : MemLp f 2 (μ.restrict K) := by
    rw [← Measure.restrict_restrict_of_subset hKU]
    exact hslots.1
  have hg : MemLp g 2 (μ.restrict K) := by
    rw [← Measure.restrict_restrict_of_subset hKU]
    exact hslots.2.1
  have hh : MemLp h 2 (μ.restrict K) := by
    rw [← Measure.restrict_restrict_of_subset hKU]
    exact hslots.2.2
  exact H.withWeightedSlots
    (ChartTransport.memLp_chartWeightedMeasure_of_memLp_restrict I μ b x hrho hrhop t0 hK
      hKtarget hf)
    (ChartTransport.memLp_chartWeightedMeasure_of_memLp_restrict I μ b x hrho hrhop t1 hK
      hKtarget hg)
    (ChartTransport.memLp_chartWeightedMeasure_of_memLp_restrict I μ b x hrho hrhop t2 hK
      hKtarget hh)

/-- The finite transformed-overlap second-witness family has the three exact weighted compact
slots in the target chart.  This combines only the preceding compact measure conversion with the
already proved raw overlap family: weak identities still use the restricted raw Haar measure,
the conclusion is only on `K`, and it concerns basis directions rather than a global `H²` atlas. -/
theorem exists_weighted_fullTransformedFirst_second_family_of_second
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x x' : M) {f : E → ℝ} {g : ι → E → ℝ}
    {h : ι → ι → E → ℝ}
    (hweak : ∀ i j, HasWeakSecondLineDerivAt μ f (g i) (h i j) (b i) (b j))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) (hh : ∀ i j, MemLp (h i j) 2 μ)
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t0 t1 t2 : ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ D : ι → ι → E → ℝ, ∀ i j,
      HasWeightedSecondLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t0).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t1).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t2).restrict K)
        (fun z ↦ f (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (fullTransformedFirst (I := I) b x x' (b i) f g) (D i j) (b i) (b j) K := by
  obtain ⟨D, hD⟩ := exists_fullTransformedFirst_second_family_of_second
    (I := I) (n := (1 : WithTop ℕ∞)) (by norm_num) μ b x x' hweak hf hg hh hK hKoverlap hKint
  refine ⟨D, fun i j ↦ ?_⟩
  have hKtarget : K ⊆ (extChartAt I x).target := by
    intro z hz
    have hz' := hKoverlap hz
    rw [PartialEquiv.trans_target] at hz'
    exact hz'.1
  exact hasWeightedSecondLineDerivAtOnLocallyL2_withChartWeightedSlots I μ b x hrho hrhop
    t0 t1 t2 (hD i j) hK hKoverlap hKtarget

omit [MeasurableSpace E] [BorelSpace E] in
/-- On the interior of an honest chart overlap, the two extension-by-zero chart readings of the
same manifold function agree after the literal transition.  This is a pointwise coordinate
identity only: it transports neither a weak derivative nor an `L²` slot. -/
theorem chartRep_ext_coord_change_eq (x x' : M) (h : M → ℝ) {y : E}
    (hy : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I)) :
    chartRep I x' h y =
      chartRep I x h (((extChartAt I x').symm.trans (extChartAt I x)) y) := by
  have hyx' : y ∈ (extChartAt I x').target := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy
    exact hy.1
  have hyU : y ∈ chartU I x' := ⟨hyx', hyint⟩
  have hTtarget := ((extChartAt I x').symm.trans (extChartAt I x)).map_source hy
  rw [PartialEquiv.trans_target] at hTtarget
  have hTint : ((extChartAt I x').symm.trans (extChartAt I x)) y ∈ interior (range I) :=
    (mem_interior_range_ext_coord_change_iff x x' hy).mp hyint
  have hTU : ((extChartAt I x').symm.trans (extChartAt I x)) y ∈ chartU I x :=
    ⟨hTtarget.1, hTint⟩
  rw [ChartBridge.chartRep_eq_of_mem' I x' h hyU,
    ChartBridge.chartRep_eq_of_mem' I x h hTU]
  have hT : (extChartAt I x) ((extChartAt I x').symm y) =
      ((extChartAt I x').symm.trans (extChartAt I x)) y := by
    rfl
  have hpx : (extChartAt I x').symm y ∈ (extChartAt I x).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy
    exact hy.2
  rw [← hT]
  exact congrArg h ((extChartAt I x).left_inv hpx).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- The target-side form of `chartRep_ext_coord_change_eq`.  It identifies the literal inverse
chart pullback with the target chart reading on the interior overlap, which is the exact base
function replacement needed by a local weak-derivative congruence argument.  No derivative or
integrability transport is asserted. -/
theorem chartRep_ext_coord_change_symm_eq (x x' : M) (h : M → ℝ) {z : E}
    (hz : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)) :
    chartRep I x h z =
      chartRep I x' h (((extChartAt I x').symm.trans (extChartAt I x)).symm z) := by
  let T := ((extChartAt I x').symm.trans (extChartAt I x))
  have hy : T.symm z ∈ T.source := T.map_target hz.1
  have hT : T (T.symm z) = z := T.right_inv hz.1
  have hyint : T.symm z ∈ interior (range I) := by
    apply (mem_interior_range_ext_coord_change_iff x x' hy).mpr
    rw [hT]
    exact hz.2
  have heq := chartRep_ext_coord_change_eq I x x' h hy hyint
  rw [hT] at heq
  exact heq.symm

/-- On an overlap whose whole target is inside the interior of the model range, the literal
extension-by-zero chart readings have exactly equivalent weighted `MemLp` slots.  The
measurability premise is deliberately retained: this theorem transports one zeroth-order slot
only, and neither asserts an arbitrary boundary-touching overlap result nor transports weak
derivative witnesses. -/
theorem memLp_chartRep_ext_coord_change
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (h : M → ℝ) {rho : M → ℝ}
    (hrho : Measurable rho) (t : ℝ) {p : ℝ≥0∞}
    (hinterior : ((extChartAt I x').symm.trans (extChartAt I x)).target ⊆ interior (range I))
    (hmeas : AEStronglyMeasurable (chartRep I x h)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t).restrict
        ((extChartAt I x').symm.trans (extChartAt I x)).target)) :
    MemLp (chartRep I x h) p
        ((ChartTransport.chartWeightedMeasure I μ b x rho t).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).target) ↔
      MemLp (chartRep I x' h) p
        ((ChartTransport.chartWeightedMeasure I μ b x' rho t).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).source) := by
  rw [ChartTransport.memLp_chartWeightedMeasure_ext_coord_change I μ b x x' hrho t hmeas]
  apply memLp_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_ext_coord_change_source x x')] with y hy
  have hyint : y ∈ interior (range I) :=
    (mem_interior_range_ext_coord_change_iff x x' hy).mpr
      (hinterior (((extChartAt I x').symm.trans (extChartAt I x)).map_source hy))
  exact (chartRep_ext_coord_change_eq I x x' h hy hyint).symm

/-- If the source weak data are the actual source chart reading, the weighted finite transformed
overlap family has the actual target chart reading as its base representative on `K`.  The only
replacement is the proved pointwise chart identity on the explicit compact interior overlap; all
three measures remain restricted to `K`, and no global chart equivalence is asserted. -/
theorem exists_weighted_chartRep_fullTransformedFirst_second_family_of_second
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (q : M → ℝ) {g : ι → E → ℝ}
    {h : ι → ι → E → ℝ}
    (hweak : ∀ i j, HasWeakSecondLineDerivAt μ (chartRep I x' q) (g i) (h i j) (b i) (b j))
    (hf : MemLp (chartRep I x' q) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hh : ∀ i j, MemLp (h i j) 2 μ)
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t0 t1 t2 : ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ D : ι → ι → E → ℝ, ∀ i j,
      HasWeightedSecondLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t0).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t1).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t2).restrict K)
        (chartRep I x q)
        (fullTransformedFirst (I := I) b x x' (b i) (chartRep I x' q) g)
        (D i j) (b i) (b j) K := by
  obtain ⟨D, hD⟩ := exists_weighted_fullTransformedFirst_second_family_of_second
    I μ b x x' hweak hf hg hh hrho hrhop t0 t1 t2 hK hKoverlap hKint
  refine ⟨D, fun i j ↦ ?_⟩
  exact (hD i j).congr_on_restrict hK.measurableSet
    (fun z hz ↦ (chartRep_ext_coord_change_symm_eq I x x' q ⟨hKoverlap hz, hKint hz⟩).symm)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Source chart weak second data give the exact finite-basis weighted compact target fragment.
The selected first representatives are the literal Jacobian-corrected transformed expressions;
the conclusion retains the honest target overlap measure and the compact set `K`. -/
theorem hasWeightedChartBasisSecondOn_of_source
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (q : M → ℝ) {g : ι → E → ℝ}
    {h : ι → ι → E → ℝ}
    (hweak : ∀ i j, HasWeakSecondLineDerivAt μ (chartRep I x' q) (g i) (h i j) (b i) (b j))
    (hf : MemLp (chartRep I x' q) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hh : ∀ i j, MemLp (h i j) 2 μ)
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t0 t1 t2 : ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    HasWeightedChartBasisSecondOn I
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t0).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t1).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t2).restrict K) b x q K := by
  obtain ⟨D, hD⟩ := exists_weighted_chartRep_fullTransformedFirst_second_family_of_second
    I μ b x x' q hweak hf hg hh hrho hrhop t0 t1 t2 hK hKoverlap hKint
  exact ⟨fun i ↦ fullTransformedFirst (I := I) b x x' (b i) (chartRep I x' q) g, D, hD⟩

/-- With a nonempty finite model basis, the source overlap hypotheses yield the full
all-directions compact target chart predicate.  This is just the proved basis-coordinate closure
applied to the existing source-to-basis theorem: it remains on `K` with the restricted raw Haar
weak measure and does not provide global chart gluing or a paper `W^{2,2}` space. -/
theorem hasWeightedChartH2On_of_source
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (q : M → ℝ) {g : ι → E → ℝ}
    {h : ι → ι → E → ℝ}
    (hweak : ∀ i j, HasWeakSecondLineDerivAt μ (chartRep I x' q) (g i) (h i j) (b i) (b j))
    (hf : MemLp (chartRep I x' q) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hh : ∀ i j, MemLp (h i j) 2 μ)
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t0 t1 t2 : ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    HasWeightedChartH2On I
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t0).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t1).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t2).restrict K) x q K := by
  exact hasWeightedChartH2On_of_basisSecondOn I b
    (hasWeightedChartBasisSecondOn_of_source I μ b x x' q hweak hf hg hh hrho hrhop t0 t1 t2
      hK hKoverlap hKint)

/-- The existing Jacobian-corrected first-order overlap witness can be read with the actual
target `chartRep` rather than only the literal inverse source reading.  The correction is
unchanged, and every statement remains on the interior target overlap with its restricted raw
Haar measure.  This is a first-order local interface only; it neither supplies a transformed
second witness nor identifies chart-local `H²` carriers. -/
theorem hasWeakLineDerivAtOnLocallyL2_jacobian_chartRep_target
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {h : M → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, HasWeakLineDerivAt μ (chartRep I x' h) (g i) (b i))
    (hf : MemLp (chartRep I x' h) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) :
    let R : E → ℝ := fun y ↦ (∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y +
        chartRep I x' h y * fderiv ℝ (fun z ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)))
    HasWeakLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (chartRep I x h)
      (fun z ↦ R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
        |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|)
      w (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)) := by
  dsimp only
  refine (hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target
    (n := (1 : WithTop ℕ∞)) (by norm_num) μ b x x' w hweak hf hg).congr_on ?_ ?_
  · intro z hz
    exact (chartRep_ext_coord_change_symm_eq I x x' h hz).symm
  · intro _ _
    rfl

/-- Every explicit Jacobian-corrected target first witness has the canonical weighted `L²`
first-slot bound on a compact interior overlap piece.  This is the measure-side bridge for an
arbitrary source weak representative `f` with finite basis-indexed first witnesses `g`; it first
uses the raw-Haar compact-local bound contained in the target weak witness, then the proved
compact density comparison.  It neither makes the result global nor supplies a transformed
second derivative. -/
theorem memLp_jacobian_inverse_weak_target_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {f : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    let R : E → ℝ := fun y ↦ (∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y +
        f y * fderiv ℝ (fun z ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)))
    MemLp (fun z ↦ R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) 2
      ((ChartTransport.chartWeightedMeasure I μ b x rho t).restrict K) := by
  dsimp only
  have H := hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target
    (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num) μ b x x' w hweak hf hg
  rcases H.2 K hK (fun z hz ↦ ⟨hKtarget hz, hKint hz⟩) with ⟨_, hraw⟩
  have hKx : K ⊆ (extChartAt I x).target := by
    intro z hz
    have hzT := hKtarget hz
    rw [PartialEquiv.trans_target] at hzT
    exact hzT.1
  rw [Measure.restrict_restrict_of_subset hKtarget] at hraw
  exact ChartTransport.memLp_chartWeightedMeasure_of_memLp_restrict
    I μ b x hrho hrhop t hK hKx hraw

/-- The preceding general measure-side bridge applied to the literal source chart reading.
This is the actual chart-reading form used by the zeroth/first overlap layer; it remains compact
and interior-local, and it does not turn the weak witness into a global chart equivalence. -/
theorem memLp_jacobian_chartRep_target_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {h : M → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, HasWeakLineDerivAt μ (chartRep I x' h) (g i) (b i))
    (hf : MemLp (chartRep I x' h) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    let R : E → ℝ := fun y ↦ (∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y +
        chartRep I x' h y * fderiv ℝ (fun z ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)))
    MemLp (fun z ↦ R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
      |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) 2
      ((ChartTransport.chartWeightedMeasure I μ b x rho t).restrict K) := by
  exact memLp_jacobian_inverse_weak_target_chartWeightedMeasure I μ b x x' w
    hweak hf hg hrho hrhop t hK hKtarget hKint

/-- The named literal transformed first representative has the canonical weighted `L²` first
slot on every compact interior target piece.  Its equality with the Jacobian-corrected witness
is a proved pointwise overlap identity, and the latter's compact weighted bound is supplied by
the general measure-side bridge.  This is an integrability theorem only: it does not differentiate
`fullTransformedFirst` or assert a weak-second chain rule. -/
theorem memLp_fullTransformedFirst_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {f : E → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, HasWeakLineDerivAt μ f (g i) (b i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    MemLp (fullTransformedFirst (I := I) b x x' w f g) 2
      ((ChartTransport.chartWeightedMeasure I μ b x rho t).restrict K) := by
  have hcorr := memLp_jacobian_inverse_weak_target_chartWeightedMeasure
    I μ b x x' w hweak hf hg hrho hrhop t hK hKtarget hKint
  apply hcorr.ae_eq
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  simpa only [fullTransformedFirst] using
    (transformed_first_eq_jacobian_inverse_weak_representative
      (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num) b x x' w (f := f) (g := g)
      (hKtarget hz)).symm

/-- A concrete fixed-chart `H²` witness supplies the ordered source derivatives needed to
transport each of its first-derivative witnesses through an honest overlap.  For a basis vector
`b i`, the source first witness is `derivOne (b i)` and its derivative in `b j` is exactly the
stored `derivTwo (b i) (b j)`.  This is therefore a genuine `HasChartH2`-to-overlap bridge, with
compact-local `L²` control on both displayed target slots.  It deliberately stops before
differentiating the full variable-coefficient Jacobian correction for `chartRep I x h`; that
remaining calculation is the nonlinear second-order transition step. -/
theorem HasChartH2.hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_derivOne_target
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {h : M → ℝ}
    (H : HasChartH2 I μ x' h) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      MemLp (chartRep I x' h) 2 μ ∧
      (∀ v : E, MemLp (derivOne v) 2 μ) ∧
      (∀ v w : E, MemLp (derivTwo v w) 2 μ) ∧
      (∀ v w : E,
        HasWeakSecondLineDerivAt μ (chartRep I x' h) (derivOne v) (derivTwo v w) v w) ∧
      ∀ i : ι,
        let R : E → ℝ := fun y ↦ (∑ j,
          (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
            b.coord j (ContinuousLinearMap.inverse (fderivWithin ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) *
              derivTwo (b i) (b j) y +
            derivOne (b i) y * fderiv ℝ (fun z ↦
              |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
                ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
              b.coord j (ContinuousLinearMap.inverse (fderivWithin ℝ
                (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
                ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b j)))
        HasWeakLineDerivAtOnLocallyL2
          (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
          (fun z ↦ derivOne (b i) (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
          (fun z ↦ R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
            |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|)
          w (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)) := by
  rcases H with ⟨derivOne, derivTwo, h0, hderivOne, hderivTwo, hweak⟩
  refine ⟨derivOne, derivTwo, h0, hderivOne, hderivTwo, hweak, ?_⟩
  intro i
  exact hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target_of_second (I := I)
    (n := (2 : WithTop ℕ∞)) (by norm_num) μ b x x' w
    (f := chartRep I x' h) (g := fun j ↦ derivOne (b j))
    (h := fun k j ↦ derivTwo (b k) (b j))
    (fun k j ↦ hweak (b k) (b j))
    (fun j ↦ hderivOne (b j)) (fun k j ↦ hderivTwo (b k) (b j)) i

/-- Compact smooth tests in the interior target overlap have genuinely integrable pairings with
the actual target `chartRep` and the literal Jacobian-corrected first witness.  This is the
non-vacuous test form of the preceding first-order interface; it does not assert a second-order
chain rule or an unlocalized chart equivalence. -/
theorem integrable_pairings_jacobian_chartRep_target
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) (w : E) {h : M → ℝ} {g : ι → E → ℝ}
    (hweak : ∀ i, HasWeakLineDerivAt μ (chartRep I x' h) (g i) (b i))
    (hf : MemLp (chartRep I x' h) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) :
    let R : E → ℝ := fun y ↦ (∑ i,
      (|(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
        ((extChartAt I x').symm.trans (extChartAt I x)).source y).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source y) w) * g i y +
        chartRep I x' h y * fderiv ℝ (fun z ↦ |(fderivWithin ℝ
          (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
          ((extChartAt I x').symm.trans (extChartAt I x)).source z).det| *
          b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
            ((extChartAt I x').symm.trans (extChartAt I x)).source z) w)) y (b i)))
    ∀ {K : Set E}, IsCompact K →
      K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target →
      K ⊆ interior (range I) →
      ∀ φ : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ K →
        Integrable (fun z ↦ chartRep I x h z * fderiv ℝ φ z w)
          (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) ∧
        Integrable (fun z ↦
          (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
            |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
              ((extChartAt I x').symm.trans (extChartAt I x)).source
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z)
          (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) ∧
        (∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
          chartRep I x h z * fderiv ℝ φ z w ∂μ) =
          - ∫ z in ((extChartAt I x').symm.trans (extChartAt I x)).target,
            (R (((extChartAt I x').symm.trans (extChartAt I x)).symm z) /
              |(fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm)
                ((extChartAt I x').symm.trans (extChartAt I x)).source
                  (((extChartAt I x').symm.trans (extChartAt I x)).symm z)).det|) * φ z ∂μ := by
  dsimp only
  intro K hK hKtarget hKint φ hφ hφc hφK
  exact (hasWeakLineDerivAtOnLocallyL2_jacobian_chartRep_target I μ b x x' w hweak hf hg)
    |>.integrable_pairings_target_restrict μ x x' hK hKtarget
      (fun z hz ↦ ⟨hKtarget hz, hKint hz⟩) hφ hφc hφK

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
/-- The weighted three-slot carrier forgets its slot measures and retains the weak-second
derivatives. -/
theorem HasWeightedChartH2.toWeakSecond {weakMu mu0 mu1 mu2 : Measure E} {x0 : M} {h : M → ℝ}
    (H : HasWeightedChartH2 I weakMu mu0 mu1 mu2 x0 h) :
    ChartWeakSecond.HasWeakSecondDerivativesInChart I weakMu x0 h := by
  rcases H with ⟨derivOne, derivTwo, _, _, _, hweak⟩
  exact ⟨derivOne, derivTwo, hweak⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
/-- A weighted chart-local `H²` witness is stable under the two a.e. identifications that its
definition actually uses: the zeroth `L²` slot is read with `mu0`, while the weak integration-by-
parts identities are read with the independent raw measure `weakMu`.  The first and second
derivative witnesses are retained unchanged, so no a.e. comparison of `mu1` or `mu2` is silently
assumed.  This is still one-chart quotient stability, not an overlap or global gluing theorem. -/
theorem HasWeightedChartH2.congr_chartRep_ae
    {weakMu mu0 mu1 mu2 : Measure E} {x0 : M} {f g : M → ℝ}
    (H : HasWeightedChartH2 I weakMu mu0 mu1 mu2 x0 f)
    (hweak : chartRep I x0 f =ᵐ[weakMu] chartRep I x0 g)
    (hslot0 : chartRep I x0 f =ᵐ[mu0] chartRep I x0 g) :
    HasWeightedChartH2 I weakMu mu0 mu1 mu2 x0 g := by
  rcases H with ⟨derivOne, derivTwo, hf0, hf1, hf2, hderiv⟩
  refine ⟨derivOne, derivTwo, hf0.ae_eq hslot0, hf1, hf2, ?_⟩
  intro v w
  exact HasWeakSecondLineDerivAt.congr (hderiv v w) hweak
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl

/-- A compactly supported smooth `C²` function has the weighted three-slot witness whenever each
slot measure is finite on compact sets.  The weak identities themselves still use the Haar
measure `weakMu`; no weighted weak derivative is being asserted. -/
theorem hasWeightedChartH2_of_contDiff
    (weakMu mu0 mu1 mu2 : Measure E) [weakMu.IsAddHaarMeasure]
    [IsFiniteMeasureOnCompacts mu0] [IsFiniteMeasureOnCompacts mu1]
    [IsFiniteMeasureOnCompacts mu2] (x0 : M) {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0) :
    HasWeightedChartH2 I weakMu mu0 mu1 mu2 x0 h := by
  let f : E → ℝ := chartRep I x0 h
  have hfcompact : HasCompactSupport f := by
    simpa only [f] using hasCompactSupport_chartRep I x0 hK hKsub hsupp
  have hfcont : ContDiff ℝ 2 f := by
    simpa only [f] using contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp
  refine ⟨(fun v y ↦ fderiv ℝ f y v),
    (fun v w y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z v) y w), ?_, ?_, ?_, ?_⟩
  · exact hfcont.continuous.memLp_of_hasCompactSupport hfcompact
  · intro v
    have hfirst : ContDiff ℝ 1 (fderiv ℝ f) :=
      hfcont.fderiv_right (by norm_num)
    simpa only [f] using
      (hfirst.clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
        (hfcompact.fderiv_apply ℝ v)
  · intro v w
    have hfirst : ContDiff ℝ 1 (fderiv ℝ f) :=
      hfcont.fderiv_right (by norm_num)
    have hfirst_v : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y v) := by
      simpa only using hfirst.clm_apply contDiff_const
    have hsecond : Continuous (fderiv ℝ (fun z ↦ fderiv ℝ f z v)) :=
      hfirst_v.continuous_fderiv (by norm_num)
    simpa only [f] using
      (hsecond.clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hfcompact.fderiv_apply ℝ v).fderiv_apply ℝ w)
  · intro v w
    exact ChartSecondBridge.hasWeakSecondLineDerivAt_chartRep I weakMu x0 hK hKsub hh hsupp v w

set_option linter.style.haveILetI false in
set_option linter.unusedSectionVars false in
/-- A compactly supported smooth chart test can use the exact pullback of the paper's weighted
`j = 0,1,2` slots.  Each slot is restricted to the compact chart support, and the preceding
chart-measure theorem supplies finiteness of that restriction.  The weak identities still use the
independent raw Haar measure `weakMu`; this is a local smooth generator theorem, not a weak chart
transport or a global `W^(2,2)` construction. -/
theorem hasWeightedChartH2_of_contDiff_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (weakMu : Measure E) [weakMu.IsAddHaarMeasure]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    HasWeightedChartH2 I weakMu
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h := by
  let ν0 := ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)
  let ν1 := ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)
  let ν2 := ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)
  have hKt : K ⊆ (extChartAt I x0).target := hKsub.trans (chartU_subset_target I x0)
  have hν0 : ν0 K < (⊤ : ℝ≥0∞) := by
    exact ChartTransport.chartWeightedMeasure_lt_top_of_isCompact_of_subset_target
      I μ b x0 hrho hrhop (2 * δ) hK hKt
  have hν1 : ν1 K < (⊤ : ℝ≥0∞) := by
    exact ChartTransport.chartWeightedMeasure_lt_top_of_isCompact_of_subset_target
      I μ b x0 hrho hrhop (2 * δ + 2) hK hKt
  have hν2 : ν2 K < (⊤ : ℝ≥0∞) := by
    exact ChartTransport.chartWeightedMeasure_lt_top_of_isCompact_of_subset_target
      I μ b x0 hrho hrhop (2 * δ + 4) hK hKt
  letI : IsFiniteMeasure (ν0.restrict K) := isFiniteMeasure_restrict.mpr hν0.ne
  letI : IsFiniteMeasure (ν1.restrict K) := isFiniteMeasure_restrict.mpr hν1.ne
  letI : IsFiniteMeasure (ν2.restrict K) := isFiniteMeasure_restrict.mpr hν2.ne
  simpa [ν0, ν1, ν2] using
    (hasWeightedChartH2_of_contDiff I weakMu
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 hK hKsub hh hsupp)

set_option linter.style.haveILetI false in
set_option linter.unusedSectionVars false in
/-- A compactly supported smooth chart reading has explicit classical first and ordered second
derivative representatives in the three weighted slots, together with the corresponding raw-Haar
local weak-second identities.  This exports the witnesses hidden by
`hasWeightedChartH2_of_contDiff_chartWeightedMeasure`; it remains one-chart data and does not
identify the coordinate second derivative with an invariant covariant Hessian. -/
theorem exists_classical_weighted_chart_derivatives_of_contDiff_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (weakMu : Measure E) [weakMu.IsAddHaarMeasure]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      MemLp (chartRep I x0 h) 2
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K) ∧
      (∀ v, MemLp (derivOne v) 2
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)) ∧
      (∀ v w, MemLp (derivTwo v w) 2
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)) ∧
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 weakMu (chartRep I x0 h)
        (derivOne v) (derivTwo v w) v w K) ∧
      (∀ v y, derivOne v y = fderiv ℝ (chartRep I x0 h) y v) ∧
      (∀ v w y, derivTwo v w y =
        fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) := by
  let f : E → ℝ := chartRep I x0 h
  have hfcompact : HasCompactSupport f := by
    simpa only [f] using hasCompactSupport_chartRep I x0 hK hKsub hsupp
  have hfcont : ContDiff ℝ 2 f := by
    simpa only [f] using contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp
  let ν0 := ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)
  let ν1 := ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)
  let ν2 := ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)
  have hKt : K ⊆ (extChartAt I x0).target := hKsub.trans (chartU_subset_target I x0)
  have hν0 : ν0 K < (⊤ : ℝ≥0∞) := by
    exact ChartTransport.chartWeightedMeasure_lt_top_of_isCompact_of_subset_target
      I μ b x0 hrho hrhop (2 * δ) hK hKt
  have hν1 : ν1 K < (⊤ : ℝ≥0∞) := by
    exact ChartTransport.chartWeightedMeasure_lt_top_of_isCompact_of_subset_target
      I μ b x0 hrho hrhop (2 * δ + 2) hK hKt
  have hν2 : ν2 K < (⊤ : ℝ≥0∞) := by
    exact ChartTransport.chartWeightedMeasure_lt_top_of_isCompact_of_subset_target
      I μ b x0 hrho hrhop (2 * δ + 4) hK hKt
  letI : IsFiniteMeasure (ν0.restrict K) := isFiniteMeasure_restrict.mpr hν0.ne
  letI : IsFiniteMeasure (ν1.restrict K) := isFiniteMeasure_restrict.mpr hν1.ne
  letI : IsFiniteMeasure (ν2.restrict K) := isFiniteMeasure_restrict.mpr hν2.ne
  let derivOne : E → E → ℝ := fun v y ↦ fderiv ℝ f y v
  let derivTwo : E → E → E → ℝ :=
    fun v w y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z v) y w
  refine ⟨derivOne, derivTwo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [derivOne, f, ν0] using
      hfcont.continuous.memLp_of_hasCompactSupport hfcompact
  · intro v
    have hfirst : ContDiff ℝ 1 (fderiv ℝ f) :=
      hfcont.fderiv_right (by norm_num)
    simpa [derivOne, f, ν1] using
      (hfirst.clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
        (hfcompact.fderiv_apply ℝ v)
  · intro v w
    have hfirst : ContDiff ℝ 1 (fderiv ℝ f) :=
      hfcont.fderiv_right (by norm_num)
    have hfirst_v : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y v) := by
      simpa only using hfirst.clm_apply contDiff_const
    have hsecond : Continuous (fderiv ℝ (fun z ↦ fderiv ℝ f z v)) :=
      hfirst_v.continuous_fderiv (by norm_num)
    simpa [derivTwo, f, ν2] using
      (hsecond.clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hfcompact.fderiv_apply ℝ v).fderiv_apply ℝ w)
  · have hfraw : MemLp f 2 weakMu :=
      hfcont.continuous.memLp_of_hasCompactSupport hfcompact
    have hfirst : ContDiff ℝ 1 (fderiv ℝ f) :=
      hfcont.fderiv_right (by norm_num)
    have hg : ∀ v : E, MemLp (fun y ↦ fderiv ℝ f y v) 2 weakMu := by
      intro v
      simpa only using
        (hfirst.clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
          (hfcompact.fderiv_apply ℝ v)
    have hsecond : ∀ v w : E,
        MemLp (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z v) y w) 2 weakMu := by
      intro v w
      have hfirst_v : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y v) := by
        simpa only using hfirst.clm_apply contDiff_const
      have hderiv : Continuous (fderiv ℝ (fun z ↦ fderiv ℝ f z v)) :=
        hfirst_v.continuous_fderiv (by norm_num)
      simpa only using
        (hderiv.clm_apply continuous_const).memLp_of_hasCompactSupport
          ((hfcompact.fderiv_apply ℝ v).fderiv_apply ℝ w)
    intro v w
    simpa [derivOne, derivTwo, f] using
      ((hasWeakSecondLineDerivAt_of_contDiff (μ := weakMu) v w hfcont).toOnLocallyL2
        (U := K) hfraw (hg v) (hsecond v w))
  · intro v y
    rfl
  · intro v w y
    rfl

set_option linter.unusedSectionVars false in
/-- A supplied bundled connection agrees with the chart derivative on a scalar gradient at one
point exactly when its invariant Hessian has the chart-gradient derivative representation there.
The agreement is an explicit local connection hypothesis: this theorem does not extend the
chart-local connection globally, identify a Levi--Civita connection, or infer the hypothesis from
a weak chart representative. -/
theorem hessian_apply_eq_chartGradientDerivative_of_connection_agrees_at
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (x0 p : M)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (X : (q : M) → TangentSpace I q)
    (hconnection : cov (ContGrad.grad I f) p =
      ChartConnection.flatOnTrivialization I x0 (ContGrad.grad I f) p)
    (hgrad : MDiffAt (T% (ContGrad.grad I f)) p)
    (hp : p ∈ (chartAt H x0).source) :
    CovariantHessian.hessian I cov f p (X p) =
      Trivialization.symmL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x0) p
        (mfderiv I 𝓘(ℝ, E)
          (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f)) p (X p)) := by
  change cov (ContGrad.grad I f) p (X p) = _
  rw [hconnection]
  rw [ChartConnection.flatOnTrivialization_apply_eq_symmL_mfderiv
    I x0 p (ContGrad.grad I f) X hgrad hp]

set_option linter.unusedSectionVars false in
/-- The preceding chart comparison with an explicit pointwise correction operator.  The supplied
connection is required only to act on this gradient as the fixed chart connection plus `C`; the
formula then separates the chart-gradient derivative from that correction.  No connection law,
metric compatibility, Levi--Civita identification, weak representative, or overlap transport is
inferred from the displayed correction hypothesis. -/
theorem hessian_apply_eq_chartGradientDerivative_add_correction_at
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (x0 p : M)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (C : TangentSpace I p →L[ℝ] TangentSpace I p)
    (f : M → ℝ) (X : (q : M) → TangentSpace I q)
    (hconnection : cov (ContGrad.grad I f) p (X p) =
      ChartConnection.flatOnTrivialization I x0 (ContGrad.grad I f) p (X p) + C (X p))
    (hgrad : MDiffAt (T% (ContGrad.grad I f)) p)
    (hp : p ∈ (chartAt H x0).source) :
    CovariantHessian.hessian I cov f p (X p) =
      Trivialization.symmL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x0) p
        (mfderiv I 𝓘(ℝ, E)
          (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f)) p (X p)) +
      C (X p) := by
  change cov (ContGrad.grad I f) p (X p) = _
  rw [hconnection]
  rw [ChartConnection.flatOnTrivialization_apply_eq_symmL_mfderiv
    I x0 p (ContGrad.grad I f) X hgrad hp]

set_option linter.unusedSectionVars false in
/-- The Gram-system gradient formula, read in the same fixed tangent trivialization used by the
chart connection.  This is a pointwise coordinate identity for the actual metric gradient: the
coefficients are solved from the frame Gram operator and then transported by the trivialization.
It supplies no coefficient derivative, weak representative, connection identification, or
global Sobolev conclusion. -/
theorem trivializationCoords_grad_eq_inverseGramOp_mvfderiv
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x0 p : M) (eb : Module.Basis (Fin 2) ℝ E) (f : M → ℝ)
    (hp : p ∈ (chartAt H x0).source) :
    ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p =
      ∑ i, (Ring.inverse
        (RiemannianGradient.gramOp
          (trivializationAt E (TangentSpace I (M := M)) x0) eb p)
        (fun j ↦ mvfderiv I f p
          (RiemannianGradient.frame
            (trivializationAt E (TangentSpace I (M := M)) x0) eb j p)) i) • eb i := by
  let τ := trivializationAt E (TangentSpace I (M := M)) x0
  have hpτ : p ∈ τ.baseSet := by
    change p ∈ (chartAt H x0).source
    exact hp
  simp only [ChartConnection.trivializationCoords]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ τ hpτ]
  rw [ContGrad.grad_eq_frame_sum_inverse_gramOp_mvfderiv I τ eb hpτ]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  congr 1
  exact Trivialization.continuousLinearMapAt_symmL τ hpτ (eb i)

set_option linter.unusedSectionVars false in
/-- The first differential in an actual local frame is the Gram operator applied to the basis
coefficients of the metric gradient in the same trivialization.  This is the pointwise algebraic
dictionary needed to compare chart first-derivative representatives with the metric gradient;
it uses no second derivative, connection law, weak representative, or global Sobolev assertion. -/
theorem mvfderiv_frame_eq_gramOp_apply_trivializationCoords_grad
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x0 p : M) (eb : Module.Basis (Fin 2) ℝ E) (f : M → ℝ) (i : Fin 2)
    (hp : p ∈ (chartAt H x0).source) :
    mvfderiv I f p
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace I (M := M)) x0) eb i p) =
      (RiemannianGradient.gramOp
        (trivializationAt E (TangentSpace I (M := M)) x0) eb p
        (fun j ↦ eb.repr
          (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) j)) i := by
  let τ := trivializationAt E (TangentSpace I (M := M)) x0
  have hpτ : p ∈ τ.baseSet := by
    change p ∈ (chartAt H x0).source
    exact hp
  have hsymm : τ.symmL ℝ p
      (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) =
      ContGrad.grad I f p := by
    change τ.symmL ℝ p ((τ ⟨p, ContGrad.grad I f p⟩).2) = _
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ τ hpτ]
    exact Trivialization.symmL_continuousLinearMapAt τ hpτ _
  have hgrad : ContGrad.grad I f p =
      ∑ j, (eb.repr
        (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) j) •
        RiemannianGradient.frame τ eb j p := by
    calc
      ContGrad.grad I f p = τ.symmL ℝ p
          (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) := hsymm.symm
      _ = τ.symmL ℝ p
          (∑ j, (eb.repr
            (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) j) • eb j) := by
            rw [eb.sum_repr]
      _ = ∑ j, (eb.repr
          (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) j) •
          RiemannianGradient.frame τ eb j p := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro j hj
            rw [map_smul]
            rfl
  rw [ContGrad.mvfderiv_eq_inner_grad I f p
    (RiemannianGradient.frame τ eb i p), hgrad, sum_inner]
  have hterm : ∀ j, inner ℝ
      ((eb.repr (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) j) •
        RiemannianGradient.frame τ eb j p)
      (RiemannianGradient.frame τ eb i p) =
      RiemannianGradient.gram τ eb i j p *
        eb.repr (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) j := by
    intro j
    rw [real_inner_smul_left, RiemannianGradient.gram, real_inner_comm]
    ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j),
    ← RiemannianGradient.gramOp_apply τ eb p]

set_option linter.unusedSectionVars false in
/-- The same Gram dictionary is linear in the model-space direction: the differential along an
arbitrary chart-frame vector is the coefficient pairing of that direction with the Gram operator
applied to the fixed-trivialization metric-gradient coordinates.  This is pointwise finite-
dimensional algebra only; it adds no weak derivative, connection, or global Sobolev assertion. -/
theorem mvfderiv_chartFrameFib_eq_gramOp_apply_trivializationCoords_grad
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x0 p : M) (eb : Module.Basis (Fin 2) ℝ E) (f : M → ℝ) (v : E)
    (hp : p ∈ (chartAt H x0).source) :
    mvfderiv I f p (chartFrameFib I x0 p v) =
      ∑ k, eb.repr v k *
        (RiemannianGradient.gramOp
          (trivializationAt E (TangentSpace I (M := M)) x0) eb p
          (fun j ↦ eb.repr
            (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) j)) k := by
  let τ := trivializationAt E (TangentSpace I (M := M)) x0
  have hchart : chartFrameFib I x0 p v = τ.symmL ℝ p v := by
    change chartFrame I x0 p v = τ.symmL ℝ p v
    rw [chartFrame_eq_symmL I hp]
    rfl
  have hframe : chartFrameFib I x0 p v =
      ∑ k, (eb.repr v k) • RiemannianGradient.frame τ eb k p := by
    calc
      chartFrameFib I x0 p v = τ.symmL ℝ p v := hchart
      _ = τ.symmL ℝ p
          (∑ k, (eb.repr v k) • eb k) := by rw [eb.sum_repr]
      _ = ∑ k, (eb.repr v k) • RiemannianGradient.frame τ eb k p := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [map_smul]
        rfl
  have hpτ : p ∈ τ.baseSet := by
    change p ∈ (chartAt H x0).source
    exact hp
  have hsymm : τ.symmL ℝ p
      (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) =
      ContGrad.grad I f p := by
    change τ.symmL ℝ p ((τ ⟨p, ContGrad.grad I f p⟩).2) = _
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ τ hpτ]
    exact Trivialization.symmL_continuousLinearMapAt τ hpτ _
  have hgrad : ContGrad.grad I f p =
      ∑ j, (eb.repr
        (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) j) •
        RiemannianGradient.frame τ eb j p := by
    calc
      ContGrad.grad I f p = τ.symmL ℝ p
          (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) := hsymm.symm
      _ = τ.symmL ℝ p
          (∑ j, (eb.repr
            (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) j) • eb j) := by
            rw [eb.sum_repr]
      _ = ∑ j, (eb.repr
          (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f) p) j) •
          RiemannianGradient.frame τ eb j p := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro j hj
            rw [map_smul]
            rfl
  rw [ContGrad.mvfderiv_eq_inner_grad I f p
    (chartFrameFib I x0 p v), hgrad, hframe, sum_inner]
  simp only [inner_sum]
  simp only [real_inner_smul_left, real_inner_smul_right,
    RiemannianGradient.gram, RiemannianGradient.gramOp_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [τ]
  rw [real_inner_comm]
  ring

set_option linter.unusedSectionVars false in
/-- A `C²` scalar has `C¹` coordinates for its metric gradient in every fixed tangent
trivialization.  The proof uses the established metric-gradient regularity and Mathlib's section
coordinate equivalence on the chart source.  This is a smooth-core regularity statement only: it
does not identify the derivative with a Levi--Civita Hessian or produce weak/global Sobolev data. -/
theorem contMDiffAt_trivializationCoords_grad_of_contMDiff_two
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (x0 p : M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hp : p ∈ (chartAt H x0).source) :
    ContMDiffAt I 𝓘(ℝ, E) 1
      (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f)) p := by
  let e := trivializationAt E (TangentSpace I (M := M)) x0
  have hp' : p ∈ e.baseSet := by
    change p ∈ (chartAt H x0).source
    exact hp
  have hgrad : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y ↦ (ContGrad.grad I f y : TangentBundle I M)) p :=
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf) p
  change ContMDiffAt I 𝓘(ℝ, E) 1
    (fun y ↦ (e ⟨y, ContGrad.grad I f y⟩).2) p
  exact (e.contMDiffAt_section_iff hp').mp hgrad

set_option linter.unusedSectionVars false in
/-- Smooth-core specialization of the explicit correction formula.  The `MDiffAt` premise for the
metric gradient is discharged by the proved `C²` gradient regularity theorem, while the
pointwise connection correction remains an explicit hypothesis.  No Levi--Civita law, weak
representative, overlap transport, or global `W^(2,2)` conclusion is inferred. -/
theorem hessian_apply_eq_chartGradientDerivative_add_correction_of_contMDiff_two
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (x0 p : M) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (C : TangentSpace I p →L[ℝ] TangentSpace I p)
    (f : M → ℝ) (X : (q : M) → TangentSpace I q)
    (hconnection : cov (ContGrad.grad I f) p (X p) =
      ChartConnection.flatOnTrivialization I x0 (ContGrad.grad I f) p (X p) + C (X p))
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hp : p ∈ (chartAt H x0).source) :
    CovariantHessian.hessian I cov f p (X p) =
      Trivialization.symmL ℝ
          (trivializationAt E (TangentSpace I (M := M)) x0) p
        (mfderiv I 𝓘(ℝ, E)
          (ChartConnection.trivializationCoords I x0 (ContGrad.grad I f)) p (X p)) +
      C (X p) := by
  exact hessian_apply_eq_chartGradientDerivative_add_correction_at I x0 p cov C f X
    hconnection
    ((ContGrad.contMDiff_grad_of_contMDiff_two I hf p).mdifferentiableAt one_ne_zero) hp

set_option linter.unusedSectionVars false in
/-- The three exact compact weighted chart slots in `HasWeightedChartH2` each give a raw-Haar
`L²` slot on that same compact chart piece.  This is a local measure conversion, not a statement
that the global raw-Haar weak identities can be restricted or transported between charts. -/
theorem HasWeightedChartH2.memLp_restrict_of_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (H : HasWeightedChartH2 I weakMu
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      MemLp (chartRep I x0 h) 2 (μ.restrict K) ∧
      (∀ v : E, MemLp (derivOne v) 2 (μ.restrict K)) ∧
      (∀ v w : E, MemLp (derivTwo v w) 2 (μ.restrict K)) ∧
      (∀ v w : E,
        HasWeakSecondLineDerivAt weakMu (chartRep I x0 h) (derivOne v) (derivTwo v w) v w) := by
  rcases H with ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
  have hKt : K ⊆ (extChartAt I x0).target := hKsub.trans (chartU_subset_target I x0)
  refine ⟨derivOne, derivTwo,
    ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ) hK hKt h0, ?_, ?_, ?_⟩
  · intro v
    exact ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ + 2) hK hKt (h1 v)
  · intro v w
    exact ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ + 4) hK hKt (h2 v w)
  · exact hweak

set_option linter.unusedSectionVars false in
/-- When the raw Haar measure used by the weak identities is the same one that underlies the
canonical chart-weighted slots, those three exact weighted slots yield an honest compact-local
second weak derivative on the compact chart piece.  In particular, both identities are now
restricted to tests supported in `K`, and all three representatives have raw-Haar `L²` bounds on
every smaller compact set.  This is a one-chart localization result; it neither compares overlaps
nor transports a second weak derivative across a nonlinear transition. -/
theorem HasWeightedChartH2.toWeakSecondOnLocallyL2_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (H : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      ∀ v w : E, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x0 h)
        (derivOne v) (derivTwo v w) v w K := by
  rcases HasWeightedChartH2.memLp_restrict_of_chartWeightedMeasure I μ b rho δ x0 hK hKsub
    hrho hrhop H with ⟨derivOne, derivTwo, hfK, hgK, hhK, hweak⟩
  refine ⟨derivOne, derivTwo, fun v w ↦ ⟨(hweak v w).toOn, ?_⟩⟩
  intro L _ hLK
  have hfL := hfK.restrict L
  have hgL := (hgK v).restrict L
  have hhL := (hhK v w).restrict L
  rw [Measure.restrict_restrict_of_subset hLK] at hfL hgL hhL
  exact ⟨hfL, hgL, hhL⟩

set_option linter.unusedSectionVars false in
/-- On a compact smooth chart piece, every weighted weak-second witness has the same first and
second representatives almost everywhere on the interior as the classical chart derivatives.
The result uses the raw Haar measure for weak uniqueness and keeps the conclusion local; it does
not identify weak representatives across charts or construct a global `W^(2,2)` Hessian. -/
theorem HasWeightedChartH2.classical_derivatives_ae_eq_on_interior_of_contMDiff
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (H : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      (∀ v, ∀ᵐ y ∂μ, y ∈ interior K →
        derivOne v y = fderiv ℝ (chartRep I x0 h) y v) ∧
      (∀ v w, ∀ᵐ y ∂μ, y ∈ interior K →
        derivTwo v w y = fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) := by
  rcases HasWeightedChartH2.toWeakSecondOnLocallyL2_chartWeightedMeasure
      I μ b rho δ x0 hK hKsub hrho hrhop H with ⟨derivOne, derivTwo, hweak⟩
  have hfcont : ContDiff ℝ 2 (chartRep I x0 h) :=
    contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp
  have hfcompact : HasCompactSupport (chartRep I x0 h) :=
    hasCompactSupport_chartRep I x0 hK hKsub hsupp
  have hf : MemLp (chartRep I x0 h) 2 μ :=
    hfcont.continuous.memLp_of_hasCompactSupport hfcompact
  have hfirst : ContDiff ℝ 1 (fderiv ℝ (chartRep I x0 h)) :=
    hfcont.fderiv_right (by norm_num)
  have hg : ∀ v : E, MemLp (fun y ↦ fderiv ℝ (chartRep I x0 h) y v) 2 μ := by
    intro v
    simpa only using
      (hfirst.clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
        (hfcompact.fderiv_apply ℝ v)
  have hhfirst : ∀ v : E, ContDiff ℝ 1
      (fun y ↦ fderiv ℝ (chartRep I x0 h) y v) := by
    intro v
    simpa only using hfirst.clm_apply contDiff_const
  have hsecond : ∀ v w : E,
      MemLp (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) 2 μ := by
    intro v w
    have hderiv : Continuous
        (fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v)) :=
      (hhfirst v).continuous_fderiv (by norm_num)
    simpa only using
      (hderiv.clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hfcompact.fderiv_apply ℝ v).fderiv_apply ℝ w)
  have hclass : ∀ v w : E, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x0 h)
      (fun y ↦ fderiv ℝ (chartRep I x0 h) y v)
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) v w K := by
    intro v w
    exact (hasWeakSecondLineDerivAt_of_contDiff (μ := μ) v w hfcont).toOnLocallyL2
      (U := K) hf (hg v) (hsecond v w)
  refine ⟨derivOne, derivTwo, ?_, ?_⟩
  · intro v
    exact ((hweak v 0).unique_on_interior (hclass v 0)).1
  · intro v w
    exact ((hweak v w).unique_on_interior (hclass v w)).2

set_option linter.unusedSectionVars false in
/-- If the compact boundary part is null for the raw Haar measure, the preceding smooth-chart
identification holds on the whole compact piece rather than only its interior.  The null-boundary
condition is retained in the theorem statement, so this remains a local chart fact and not a
global Sobolev or Levi--Civita identification. -/
theorem HasWeightedChartH2.classical_derivatives_ae_eq_on_of_measure_diff_zero
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (H : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      (∀ v, ∀ᵐ y ∂μ, y ∈ K →
        derivOne v y = fderiv ℝ (chartRep I x0 h) y v) ∧
      (∀ v w, ∀ᵐ y ∂μ, y ∈ K →
        derivTwo v w y = fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) := by
  rcases HasWeightedChartH2.classical_derivatives_ae_eq_on_interior_of_contMDiff
      I μ b rho δ x0 hK hKsub hh hsupp hrho hrhop H with
    ⟨derivOne, derivTwo, hfirst, hsecond⟩
  refine ⟨derivOne, derivTwo, ?_, ?_⟩
  · intro v
    exact WeakDeriv.ae_imp_of_ae_imp_interior_of_measure_diff_zero
      (hfirst v) hboundary
  · intro v w
    exact WeakDeriv.ae_imp_of_ae_imp_interior_of_measure_diff_zero
      (hsecond v w) hboundary

set_option linter.unusedSectionVars false in
/-- With a null compact boundary, a weighted chart witness and the canonical smooth chart
witness can be packaged together, with their representatives identified almost everywhere on the
whole compact piece.  The weak witness is retained rather than silently replaced: this is the
precise local quotient datum needed by a later chart-gluing argument.  It remains silent about
chart transitions, invariant Hessians, and the global paper `W^(2,2)` space. -/
theorem HasWeightedChartH2.exists_weakSecond_and_classical_ae_eq_of_measure_diff_zero
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (H : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x0 h)
        (derivOne v) (derivTwo v w) v w K) ∧
      (∀ v, ∀ᵐ y ∂μ, y ∈ K →
        derivOne v y = fderiv ℝ (chartRep I x0 h) y v) ∧
      (∀ v w, ∀ᵐ y ∂μ, y ∈ K →
        derivTwo v w y =
          fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) := by
  rcases HasWeightedChartH2.toWeakSecondOnLocallyL2_chartWeightedMeasure
      I μ b rho δ x0 hK hKsub hrho hrhop H with ⟨derivOne, derivTwo, hweak⟩
  have hfcont : ContDiff ℝ 2 (chartRep I x0 h) :=
    contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp
  have hfcompact : HasCompactSupport (chartRep I x0 h) :=
    hasCompactSupport_chartRep I x0 hK hKsub hsupp
  have hf : MemLp (chartRep I x0 h) 2 μ :=
    hfcont.continuous.memLp_of_hasCompactSupport hfcompact
  have hfirst : ContDiff ℝ 1 (fderiv ℝ (chartRep I x0 h)) :=
    hfcont.fderiv_right (by norm_num)
  have hg : ∀ v : E, MemLp (fun y ↦ fderiv ℝ (chartRep I x0 h) y v) 2 μ := by
    intro v
    simpa only using
      (hfirst.clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
        (hfcompact.fderiv_apply ℝ v)
  have hhfirst : ∀ v : E, ContDiff ℝ 1
      (fun y ↦ fderiv ℝ (chartRep I x0 h) y v) := by
    intro v
    simpa only using hfirst.clm_apply contDiff_const
  have hsecond : ∀ v w : E,
      MemLp (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) 2 μ := by
    intro v w
    have hderiv : Continuous
        (fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v)) :=
      (hhfirst v).continuous_fderiv (by norm_num)
    simpa only using
      (hderiv.clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hfcompact.fderiv_apply ℝ v).fderiv_apply ℝ w)
  have hclass : ∀ v w : E, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x0 h)
      (fun y ↦ fderiv ℝ (chartRep I x0 h) y v)
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) v w K := by
    intro v w
    exact (hasWeakSecondLineDerivAt_of_contDiff (μ := μ) v w hfcont).toOnLocallyL2
      (U := K) hf (hg v) (hsecond v w)
  refine ⟨derivOne, derivTwo, hweak, ?_, ?_⟩
  · intro v
    have heq := (hweak v 0).unique_on_interior (hclass v 0)
    exact WeakDeriv.ae_imp_of_ae_imp_interior_of_measure_diff_zero
      heq.1 hboundary
  · intro v w
    have heq := (hweak v w).unique_on_interior (hclass v w)
    exact WeakDeriv.ae_imp_of_ae_imp_interior_of_measure_diff_zero
      heq.2 hboundary

set_option linter.unusedSectionVars false in
/-- The first-order part of the compact weighted chart witness agrees almost everywhere with the
geometric differential read in the fixed chart frame, when the compact piece lies in the honest
interior chart region.  The result is deliberately only a component identity: it does not identify
the ordered second witness with an invariant Hessian or close a global Sobolev domain. -/
theorem HasWeightedChartH2.classical_first_derivative_ae_eq_mvfderiv_frame_of_measure_diff_zero
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (H : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) (i : Fin 2) :
    ∃ derivOne : E → E → ℝ,
      ∀ᵐ y ∂μ, y ∈ K →
        derivOne (b i) y =
          mvfderiv I h ((extChartAt I x0).symm y)
            (RiemannianGradient.frame
            (trivializationAt E (TangentSpace I (M := M)) x0) b i
              ((extChartAt I x0).symm y)) := by
  rcases HasWeightedChartH2.classical_derivatives_ae_eq_on_of_measure_diff_zero
      I μ b rho δ x0 hK hKsub hh hsupp hrho hrhop hboundary H with
    ⟨derivOne, -, hfirst, -⟩
  refine ⟨derivOne, ?_⟩
  have hmdiff : MDifferentiable I 𝓘(ℝ, ℝ) h := hh.mdifferentiable (by norm_num)
  have hpointwise : ∀ y ∈ K,
      fderiv ℝ (chartRep I x0 h) y (b i) =
        mvfderiv I h ((extChartAt I x0).symm y)
          (RiemannianGradient.frame
            (trivializationAt E (TangentSpace I (M := M)) x0) b i
            ((extChartAt I x0).symm y)) := by
    intro y hy
    calc
      fderiv ℝ (chartRep I x0 h) y (b i) =
          fderiv ℝ (h ∘ (extChartAt I x0).symm) y (b i) := by
            rw [ClosableManifold.fderiv_chartRep I x0 h (hKsub hy)]
      _ = fderivWithin ℝ (h ∘ (extChartAt I x0).symm) (range I) y (b i) := by
            rw [fderivWithin_of_mem_nhds (range_mem_nhds_of_mem_chartU I (hKsub hy))]
      _ = mvfderiv I h ((extChartAt I x0).symm y)
          (RiemannianGradient.frame
            (trivializationAt E (TangentSpace I (M := M)) x0) b i
            ((extChartAt I x0).symm y)) :=
        fderivWithin_chart_eq_component I x0 b i hmdiff
          (chartU_subset_target I x0 (hKsub hy))
  filter_upwards [hfirst (b i)] with y hderiv
  intro hy
  exact (hderiv hy).trans (hpointwise y hy)

set_option linter.unusedSectionVars false in
/-- The preceding component bridge extends to every model-space direction.  The chart frame is
kept explicit because this is still a coordinate differential statement, not an identification of
the weak second witness with an invariant Hessian. -/
theorem HasWeightedChartH2.classical_first_derivative_ae_eq_mvfderiv_chartFrame_of_measure_diff_zero
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (hH : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivOne : E → E → ℝ, ∀ v,
      ∀ᵐ y ∂μ, y ∈ K →
        derivOne v y =
          mvfderiv I h ((extChartAt I x0).symm y)
            (chartFrame I x0 ((extChartAt I x0).symm y) v) := by
  rcases HasWeightedChartH2.classical_derivatives_ae_eq_on_of_measure_diff_zero
      I μ b rho δ x0 hK hKsub hh hsupp hrho hrhop hboundary hH with
    ⟨derivOne, -, hfirst, -⟩
  refine ⟨derivOne, ?_⟩
  have hmdiff : MDifferentiable I 𝓘(ℝ, ℝ) h := hh.mdifferentiable (by norm_num)
  intro v
  have hpointwise : ∀ y ∈ K,
      fderiv ℝ (chartRep I x0 h) y v =
        mvfderiv I h ((extChartAt I x0).symm y)
          (chartFrame I x0 ((extChartAt I x0).symm y) v) := by
    intro y hy
    have hp : (extChartAt I x0).symm y ∈ (chartAt H x0).source := by
      have htarget := (extChartAt I x0).map_target
        (chartU_subset_target I x0 (hKsub hy))
      rwa [extChartAt_source] at htarget
    have hy' : extChartAt I x0 ((extChartAt I x0).symm y) = y :=
      (extChartAt I x0).right_inv (chartU_subset_target I x0 (hKsub hy))
    calc
      fderiv ℝ (chartRep I x0 h) y v =
          fderiv ℝ (h ∘ (extChartAt I x0).symm) y v := by
            rw [ClosableManifold.fderiv_chartRep I x0 h (hKsub hy)]
      _ = fderivWithin ℝ (h ∘ (extChartAt I x0).symm) (range I) y v := by
            rw [fderivWithin_of_mem_nhds (range_mem_nhds_of_mem_chartU I (hKsub hy))]
      _ = mvfderiv I h ((extChartAt I x0).symm y)
          (chartFrame I x0 ((extChartAt I x0).symm y) v) := by
            simpa only [hy'] using
              (ChartDerivComp.fderivWithin_comp_chart_apply I hp (hmdiff _) v)
  filter_upwards [hfirst v] with y hderiv
  intro hy
  exact (hderiv hy).trans (hpointwise y hy)

set_option linter.unusedSectionVars false in
/-- The compact weighted first representative can be read in the same fixed tangent
trivialization as the metric-gradient coordinates: on the compact piece it agrees almost
everywhere with the Gram operator applied to those coordinates.  This combines the local weak
representative identification with the pointwise Gram dictionary, and remains a one-chart
component statement; it does not identify second representatives, a connection, or a global
Sobolev field. -/
theorem HasWeightedChartH2.classical_first_derivative_ae_eq_gramOp_apply_trivializationCoords_grad_of_measure_diff_zero
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (hH : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) (i : Fin 2) :
    ∃ derivOne : E → E → ℝ,
      ∀ᵐ y ∂μ, y ∈ K →
        derivOne (b i) y =
          (RiemannianGradient.gramOp
            (trivializationAt E (TangentSpace I (M := M)) x0) b
            ((extChartAt I x0).symm y)
            (fun j ↦ b.repr
              (ChartConnection.trivializationCoords I x0 (ContGrad.grad I h)
                ((extChartAt I x0).symm y)) j)) i := by
  rcases HasWeightedChartH2.classical_first_derivative_ae_eq_mvfderiv_frame_of_measure_diff_zero
      I μ b rho δ x0 hK hKsub hh hsupp hrho hrhop hboundary hH i with
    ⟨derivOne, hderiv⟩
  refine ⟨derivOne, ?_⟩
  filter_upwards [hderiv] with y hderiv_y
  intro hy
  have hp : (extChartAt I x0).symm y ∈ (chartAt H x0).source := by
    have htarget := (extChartAt I x0).map_target
      (chartU_subset_target I x0 (hKsub hy))
    rwa [extChartAt_source] at htarget
  calc
    derivOne (b i) y =
        mvfderiv I h ((extChartAt I x0).symm y)
          (RiemannianGradient.frame
            (trivializationAt E (TangentSpace I (M := M)) x0) b i
            ((extChartAt I x0).symm y)) := hderiv_y hy
    _ = (RiemannianGradient.gramOp
          (trivializationAt E (TangentSpace I (M := M)) x0) b
          ((extChartAt I x0).symm y)
          (fun j ↦ b.repr
            (ChartConnection.trivializationCoords I x0 (ContGrad.grad I h)
              ((extChartAt I x0).symm y)) j)) i :=
      mvfderiv_frame_eq_gramOp_apply_trivializationCoords_grad
        I x0 ((extChartAt I x0).symm y) b h i hp

set_option linter.unusedSectionVars false in
/-- The compact weighted first representative has the same Gram-coordinate form in every
chart-frame direction.  This is obtained by composing the compact a.e. differential identification
with the pointwise linear chart-frame Gram dictionary; it remains a one-chart coordinate statement
and does not identify a weak second tensor with an invariant Hessian. -/
theorem HasWeightedChartH2.classical_first_derivative_ae_eq_gramOp_apply_trivializationCoords_grad_chartFrame_of_measure_diff_zero
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (hH : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivOne : E → E → ℝ, ∀ v,
      ∀ᵐ y ∂μ, y ∈ K →
        derivOne v y =
          ∑ k, b.repr v k *
            (RiemannianGradient.gramOp
              (trivializationAt E (TangentSpace I (M := M)) x0) b
              ((extChartAt I x0).symm y)
              (fun j ↦ b.repr
                (ChartConnection.trivializationCoords I x0 (ContGrad.grad I h)
                  ((extChartAt I x0).symm y)) j)) k := by
  rcases HasWeightedChartH2.classical_first_derivative_ae_eq_mvfderiv_chartFrame_of_measure_diff_zero
      I μ b rho δ x0 hK hKsub hh hsupp hrho hrhop hboundary hH with
    ⟨derivOne, hderiv⟩
  refine ⟨derivOne, ?_⟩
  intro v
  filter_upwards [hderiv v] with y hderiv_y
  intro hy
  have hp : (extChartAt I x0).symm y ∈ (chartAt H x0).source := by
    have htarget := (extChartAt I x0).map_target
      (chartU_subset_target I x0 (hKsub hy))
    rwa [extChartAt_source] at htarget
  calc
    derivOne v y =
        mvfderiv I h ((extChartAt I x0).symm y)
          (chartFrame I x0 ((extChartAt I x0).symm y) v) := hderiv_y hy
    _ = ∑ k, b.repr v k *
          (RiemannianGradient.gramOp
            (trivializationAt E (TangentSpace I (M := M)) x0) b
            ((extChartAt I x0).symm y)
            (fun j ↦ b.repr
              (ChartConnection.trivializationCoords I x0 (ContGrad.grad I h)
                ((extChartAt I x0).symm y)) j)) k :=
      mvfderiv_chartFrameFib_eq_gramOp_apply_trivializationCoords_grad
        I x0 ((extChartAt I x0).symm y) b h v hp

/-- The canonical ordered second derivative of a chart reading, represented as a bilinear
continuous linear map on the model space.  Its first argument is the direction in which the
first derivative varies; the `flip` makes that order explicit when the value is applied to two
directions. -/
def chartSecondDerivative (I : ModelWithCorners ℝ E H) (x0 : M) (h : M → ℝ) (y : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ (chartRep I x0 h)) y).flip

set_option linter.unusedSectionVars false in
/-- The classical second derivative of a scalar composition has the explicit chain-rule form
needed on an interior chart overlap.  The first term differentiates the variable first
derivative of the inner map; the second is the Hessian term for the outer map.  This is a
model-space theorem only: it does not transport weak representatives, cross an extended-chart
boundary, or identify the result with a connection-dependent Hessian. -/
theorem fderiv_comp_second_apply {φ : E → ℝ} {T : E → E}
    (hφ : ContDiff ℝ 2 φ) (hT : ContDiff ℝ 2 T) (y v w : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ T) z v) y w =
      fderiv ℝ φ (T y) (fderiv ℝ (fun z ↦ fderiv ℝ T z v) y w) +
        fderiv ℝ (fderiv ℝ φ) (T y) (fderiv ℝ T y w) (fderiv ℝ T y v) := by
  have hTd : DifferentiableAt ℝ T y :=
    (hT.differentiable (by norm_num)) y
  have hcomp : ∀ z, fderiv ℝ (φ ∘ T) z =
      (fderiv ℝ φ (T z)).comp (fderiv ℝ T z) := by
    intro z
    exact fderiv_comp (f := T) (x := z) (g := φ)
      ((hφ.differentiable (by norm_num)) (T z))
      ((hT.differentiable (by norm_num)) z)
  have hφone : ContDiff ℝ 1 (fderiv ℝ φ) :=
    hφ.fderiv_right (by norm_num)
  have hTone : ContDiff ℝ 1 (fderiv ℝ T) :=
    hT.fderiv_right (by norm_num)
  have hc : DifferentiableAt ℝ (fun z ↦ fderiv ℝ φ (T z)) y :=
    ((hφone.differentiable (by norm_num)) (T y)).comp y hTd
  have hu : DifferentiableAt ℝ (fun z ↦ fderiv ℝ T z v) y :=
    ((hTone.clm_apply contDiff_const).differentiable (by norm_num)) y
  have hinner : fderiv ℝ (fun z ↦ fderiv ℝ T z v) y w =
      (fderiv ℝ (fderiv ℝ T) y w) v := by
    rw [fderiv_clm_apply]
    · simp
    · exact (hTone.differentiable (by norm_num)) y
    · exact differentiableAt_const v
  have houter : fderiv ℝ (fun z ↦ fderiv ℝ φ (T z)) y =
      (fderiv ℝ (fderiv ℝ φ) (T y)).comp (fderiv ℝ T y) := by
    exact fderiv_comp (f := T) (x := y) (g := fderiv ℝ φ)
      ((hφone.differentiable (by norm_num)) (T y)) hTd
  rw [show (fun z ↦ fderiv ℝ (φ ∘ T) z v) =
      (fun z ↦ (fderiv ℝ φ (T z)) (fderiv ℝ T z v)) by
        funext z
        rw [hcomp z]
        rfl]
  rw [fderiv_clm_apply hc hu, houter]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]

set_option linter.unusedSectionVars false in
/-- On an interior overlap, a pair of smooth extension-by-zero chart readings has the literal
second-order transition formula.  The pointwise chart identity is first upgraded to a germ
identity, then Mathlib's germ derivative congruence is applied twice.  This is a classical
coordinate-overlap consumer only: it does not transport weak representatives, cross the
extended-chart boundary, or identify the result with an invariant Hessian. -/
theorem fderiv_chartRep_ext_coord_change_comp_second_apply_of_mem_interior_source
    (x x' : M) {h : M → ℝ}
    (hchart : ContDiff ℝ 2 (chartRep I x h)) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I))
    (v w : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x' h) z v) y w =
      fderiv ℝ (chartRep I x h)
          (((extChartAt I x').symm.trans (extChartAt I x)) y)
          (fderiv ℝ (fun z ↦ fderiv ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z v) y w) +
        fderiv ℝ (fderiv ℝ (chartRep I x h))
          (((extChartAt I x').symm.trans (extChartAt I x)) y)
          (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y w)
          (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y v) := by
  let T : E → E := ↑(extChartAt I x) ∘ ↑(extChartAt I x').symm
  have hEq : chartRep I x' h =ᶠ[𝓝 y] (chartRep I x h) ∘ T := by
    filter_upwards [isOpen_interior.mem_nhds hy, isOpen_interior.mem_nhds hyint] with z hz hzint
    have hzsource : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source :=
      interior_subset hz
    exact chartRep_ext_coord_change_eq I x x' h hzsource hzint
  have hfirst :
      (fun z ↦ fderiv ℝ (chartRep I x' h) z v) =ᶠ[𝓝 y]
        (fun z ↦ fderiv ℝ ((chartRep I x h) ∘ T) z v) := by
    filter_upwards [Filter.EventuallyEq.fderiv (𝕜 := ℝ) hEq] with z hz
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hz
  calc
    fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x' h) z v) y w =
        fderiv ℝ (fun z ↦ fderiv ℝ ((chartRep I x h) ∘ T) z v) y w :=
      congrArg (fun L : E →L[ℝ] ℝ ↦ L w)
        (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hfirst)
    _ = fderiv ℝ (chartRep I x h)
          (((extChartAt I x').symm.trans (extChartAt I x)) y)
          (fderiv ℝ (fun z ↦ fderiv ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z v) y w) +
        fderiv ℝ (fderiv ℝ (chartRep I x h))
          (((extChartAt I x').symm.trans (extChartAt I x)) y)
          (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y w)
          (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y v) := by
      simpa [T] using
        (SteklovLean.fderiv_ext_coord_change_comp_second_apply_of_mem_interior_source
          (I := I) x x' hchart hy v w)

set_option linter.unusedSectionVars false in
/-- The preceding overlap formula in the named canonical bilinear coordinate second derivative.
The conversion from the nested Fréchet derivative to `chartSecondDerivative` is proved explicitly
using differentiability of the `C²` source reading.  This remains a chart-dependent classical
formula; no weak overlap transport, connection correction, or invariant Hessian is asserted. -/
theorem chartSecondDerivative_ext_coord_change_of_mem_interior_source
    (x x' : M) {h : M → ℝ}
    (hchart : ContDiff ℝ 2 (chartRep I x h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h)) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I))
    (v w : E) :
    chartSecondDerivative I x' h y v w =
      fderiv ℝ (chartRep I x h)
          (((extChartAt I x').symm.trans (extChartAt I x)) y)
          (fderiv ℝ (fun z ↦ fderiv ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z w) y v) +
        fderiv ℝ (fderiv ℝ (chartRep I x h))
          (((extChartAt I x').symm.trans (extChartAt I x)) y)
          (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y v)
          (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y w) := by
  have hsecond :=
    fderiv_chartRep_ext_coord_change_comp_second_apply_of_mem_interior_source
      (I := I) x x' hchart hy hyint w v
  have hfirst : ContDiff ℝ 1 (fderiv ℝ (chartRep I x' h)) :=
    hchart'.fderiv_right (m := 1) (by norm_num)
  calc
    chartSecondDerivative I x' h y v w =
        fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x' h) z w) y v := by
      dsimp [chartSecondDerivative]
      calc
        (fderiv ℝ (fderiv ℝ (chartRep I x' h)) y w) v =
            (fderiv ℝ (fderiv ℝ (chartRep I x' h)) y v) w :=
          (contDiff_iff_contDiffAt.mp hchart' y).isSymmSndFDerivAt (by norm_num) w v
        _ = fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x' h) z w) y v := by
          rw [fderiv_clm_apply]
          · simp
          · exact (hfirst.differentiable (by norm_num)) y
          · exact differentiableAt_const w
    _ = fderiv ℝ (chartRep I x h)
          (((extChartAt I x').symm.trans (extChartAt I x)) y)
          (fderiv ℝ (fun z ↦ fderiv ℝ
            (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z w) y v) +
        fderiv ℝ (fderiv ℝ (chartRep I x h))
          (((extChartAt I x').symm.trans (extChartAt I x)) y)
          (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y v)
          (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y w) := hsecond

set_option linter.unusedSectionVars false in
/-- A fixed-chart `HasChartH2` witness supplies the ordered source data for the compiled
nonlinear second-order overlap transport.  The conclusion is a compact-local target family for
the literal `fullTransformedFirst` expressions; it does not identify those expressions with a
target chart representative outside the overlap, and it does not globalize or weight the local
second witness. -/
theorem HasChartH2.exists_fullTransformedFirst_second_family_of_second
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (x x' : M) {u : M → ℝ}
    (H : HasChartH2 I μ x' u) {K : Set E} (hK : IsCompact K)
    (hKtarget : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      MemLp (chartRep I x' u) 2 μ ∧
      (∀ v : E, MemLp (derivOne v) 2 μ) ∧
      (∀ v w : E, MemLp (derivTwo v w) 2 μ) ∧
      (∀ v w : E, HasWeakSecondLineDerivAt μ (chartRep I x' u)
        (derivOne v) (derivTwo v w) v w) ∧
      ∃ D : ι → ι → E → ℝ, ∀ i j,
      WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        (fun z ↦ chartRep I x' u
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (fullTransformedFirst (I := I) b x x' (b i) (chartRep I x' u)
          (fun k ↦ derivOne (b k))) (D i j) (b i) (b j) K := by
  rcases H with ⟨derivOne, derivTwo, h0, hderivOne, hderivTwo, hweak⟩
  refine ⟨derivOne, derivTwo, h0, hderivOne, hderivTwo, hweak, ?_⟩
  exact SteklovLean.exists_fullTransformedFirst_second_family_of_second
    (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num) μ b x x'
    (f := chartRep I x' u) (g := fun i ↦ derivOne (b i))
    (h := fun i j ↦ derivTwo (b i) (b j))
    (fun i j ↦ hweak (b i) (b j)) h0
    (fun i ↦ hderivOne (b i)) (fun i j ↦ hderivTwo (b i) (b j)) hK hKtarget hKint

set_option linter.unusedSectionVars false in
/-- A `C²` chart reading has symmetric canonical second derivative in every pair of directions.
This is a coordinate theorem and is independent of the weak witness and of any connection. -/
theorem chartSecondDerivative_eq_swap_of_contDiff
    (x0 : M) {h : M → ℝ} {y v w : E}
    (hf : ContDiff ℝ 2 (chartRep I x0 h)) :
    chartSecondDerivative I x0 h y v w = chartSecondDerivative I x0 h y w v := by
  exact (contDiff_iff_contDiffAt.mp hf y).isSymmSndFDerivAt (by norm_num) w v

set_option linter.unusedSectionVars false in
/-- A `C²` chart reading makes the canonical coordinate second derivative continuous as a
bilinear-map-valued field. -/
theorem continuous_chartSecondDerivative_of_contDiff
    (x0 : M) {h : M → ℝ}
    (hf : ContDiff ℝ 2 (chartRep I x0 h)) :
    Continuous (chartSecondDerivative I x0 h) := by
  change Continuous (fun y : E ↦ (fderiv ℝ (fderiv ℝ (chartRep I x0 h)) y).flip)
  exact (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))

set_option linter.unusedSectionVars false in
/-- A compactly supported smooth chart reading has its named canonical coordinate second
derivative in the exact paper `j = 2` weighted slot on every compact chart piece.  This is a
smooth-core integrability statement for the chart-dependent bilinear map; it does not identify it
with a Levi--Civita Hessian or assert any weak overlap compatibility. -/
theorem memLp_chartSecondDerivative_apply_of_contMDiff_two_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (v w : E) :
    MemLp (fun y ↦ chartSecondDerivative I x0 h y v w) 2
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K) := by
  have hKt : K ⊆ (extChartAt I x0).target := hKsub.trans (chartU_subset_target I x0)
  have hν : ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4) K <
      (⊤ : ℝ≥0∞) :=
    ChartTransport.chartWeightedMeasure_lt_top_of_isCompact_of_subset_target
      I μ b x0 hrho hrhop (2 * δ + 4) hK hKt
  let ν := ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)
  letI : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr hν.ne
  have hfcompact : HasCompactSupport (chartRep I x0 h) :=
    hasCompactSupport_chartRep I x0 hK hKsub hsupp
  have hfcont : ContDiff ℝ 2 (chartRep I x0 h) :=
    contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp
  have hcont : Continuous (fun y ↦ chartSecondDerivative I x0 h y v w) := by
    have hfield : Continuous (chartSecondDerivative I x0 h) :=
      continuous_chartSecondDerivative_of_contDiff I x0 hfcont
    simpa only using (hfield.clm_apply continuous_const).clm_apply continuous_const
  have hcompact : HasCompactSupport
      (fun y ↦ chartSecondDerivative I x0 h y v w) := by
    have hfirst : HasCompactSupport
        (fun y ↦ fderiv ℝ (chartRep I x0 h) y v) :=
      hfcompact.fderiv_apply ℝ v
    have hsecond : HasCompactSupport
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) :=
      hfirst.fderiv_apply ℝ w
    have heq : (fun y ↦ chartSecondDerivative I x0 h y v w) =
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w) := by
      funext y
      dsimp [chartSecondDerivative]
      rw [fderiv_clm_apply]
      · simp
      · apply ContDiffAt.differentiableAt _ one_ne_zero
        exact (contDiff_iff_contDiffAt.mp hfcont y).fderiv_right (by norm_num)
      · exact differentiableAt_const v
    rw [heq]
    exact hsecond
  simpa only [ν] using hcont.memLp_of_hasCompactSupport hcompact

/-- The square of the canonical chart second derivative read in a fixed model basis.  This is a
coordinate-dependent Hilbert--Schmidt-style density: the basis is part of the data, so this
definition is not the Riemannian Hessian norm and carries no frame-independence claim. -/
def chartSecondDerivativeFrameSq (b : Module.Basis (Fin 2) ℝ E) (I : ModelWithCorners ℝ E H)
    (x0 : M) (h : M → ℝ) (y : E) : ℝ :=
  ∑ i, ∑ j, (chartSecondDerivative I x0 h y (b i) (b j)) ^ 2

/-- The nonnegative square-root density associated with `chartSecondDerivativeFrameSq`.  It is
still a fixed-chart/model-basis quantity; it is intentionally not identified with an invariant
covariant Hessian norm. -/
def chartSecondDerivativeFrameNorm (b : Module.Basis (Fin 2) ℝ E) (I : ModelWithCorners ℝ E H)
    (x0 : M) (h : M → ℝ) (y : E) : ℝ :=
  Real.sqrt (chartSecondDerivativeFrameSq b I x0 h y)

set_option linter.unusedSectionVars false in
/-- A `C²` chart reading has continuous coordinate second-derivative square density in a fixed
model basis. -/
theorem continuous_chartSecondDerivativeFrameSq_of_contDiff
    (b : Module.Basis (Fin 2) ℝ E) (x0 : M) {h : M → ℝ}
    (hf : ContDiff ℝ 2 (chartRep I x0 h)) :
    Continuous (chartSecondDerivativeFrameSq b I x0 h) := by
  have hfield : Continuous (chartSecondDerivative I x0 h) :=
    continuous_chartSecondDerivative_of_contDiff I x0 hf
  unfold chartSecondDerivativeFrameSq
  fun_prop

set_option linter.unusedSectionVars false in
/-- The associated fixed-basis coordinate density is continuous. -/
theorem continuous_chartSecondDerivativeFrameNorm_of_contDiff
    (b : Module.Basis (Fin 2) ℝ E) (x0 : M) {h : M → ℝ}
    (hf : ContDiff ℝ 2 (chartRep I x0 h)) :
    Continuous (chartSecondDerivativeFrameNorm b I x0 h) := by
  unfold chartSecondDerivativeFrameNorm
  exact Real.continuous_sqrt.comp
    (continuous_chartSecondDerivativeFrameSq_of_contDiff I b x0 hf)

set_option linter.unusedSectionVars false in
/-- A compactly supported `C²` chart reading has compactly supported coordinate second-derivative
square density.  The support calculation uses only the elementary fact that derivatives vanish
outside the topological support of the original chart reading. -/
theorem hasCompactSupport_chartSecondDerivativeFrameSq_of_contMDiff_two
    (b : Module.Basis (Fin 2) ℝ E) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0) :
    HasCompactSupport (chartSecondDerivativeFrameSq b I x0 h) := by
  have hfcompact : HasCompactSupport (chartRep I x0 h) :=
    hasCompactSupport_chartRep I x0 hK hKsub hsupp
  apply HasCompactSupport.intro (K := tsupport (chartRep I x0 h)) hfcompact
  intro y hy
  unfold chartSecondDerivativeFrameSq
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hfirst_support : y ∉ tsupport
      (fun z ↦ fderiv ℝ (chartRep I x0 h) z (b i)) := by
    intro hy'
    exact hy ((tsupport_fderiv_apply_subset ℝ (b i)) hy')
  have hsecond : fderiv ℝ
      (fun z ↦ fderiv ℝ (chartRep I x0 h) z (b i)) y = 0 :=
    fderiv_of_notMem_tsupport ℝ hfirst_support
  have hfirst : ContDiff ℝ 1 (fderiv ℝ (chartRep I x0 h)) :=
    (contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp).fderiv_right
      (by norm_num)
  have heq : ((fderiv ℝ (fderiv ℝ (chartRep I x0 h)) y) (b j)) (b i) =
      fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z (b i)) y (b j) := by
    rw [fderiv_clm_apply]
    · simp
    · exact (hfirst.differentiable (by norm_num)) y
    · exact differentiableAt_const (b i)
  dsimp [chartSecondDerivative]
  rw [heq, hsecond]
  simp

set_option linter.unusedSectionVars false in
/-- The fixed-basis coordinate second-derivative density is compactly supported as well. -/
theorem hasCompactSupport_chartSecondDerivativeFrameNorm_of_contMDiff_two
    (b : Module.Basis (Fin 2) ℝ E) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0) :
    HasCompactSupport (chartSecondDerivativeFrameNorm b I x0 h) := by
  have hsq : HasCompactSupport (chartSecondDerivativeFrameSq b I x0 h) :=
    hasCompactSupport_chartSecondDerivativeFrameSq_of_contMDiff_two
      I b x0 hK hKsub hh hsupp
  change HasCompactSupport (fun y ↦ Real.sqrt (chartSecondDerivativeFrameSq b I x0 h y))
  simpa only [Function.comp_def] using
    hsq.comp_left Real.sqrt_zero

set_option linter.unusedSectionVars false in
/-- On a compact chart piece, the fixed-basis coordinate second-derivative density occupies the
paper `j = 2` weighted slot.  This is the strongest conclusion here: it is a smooth-core,
chart-dependent integrability result and does not close `W^{2,2}_δ` or the Laplace bridge. -/
theorem memLp_chartSecondDerivativeFrameNorm_of_contMDiff_two_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    MemLp (chartSecondDerivativeFrameNorm b I x0 h) 2
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K) := by
  have hKt : K ⊆ (extChartAt I x0).target := hKsub.trans (chartU_subset_target I x0)
  have hν : ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4) K <
      (⊤ : ℝ≥0∞) :=
    ChartTransport.chartWeightedMeasure_lt_top_of_isCompact_of_subset_target
      I μ b x0 hrho hrhop (2 * δ + 4) hK hKt
  let ν := ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)
  letI : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr hν.ne
  have hfcont : ContDiff ℝ 2 (chartRep I x0 h) :=
    contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp
  have hcont : Continuous (chartSecondDerivativeFrameNorm b I x0 h) :=
    continuous_chartSecondDerivativeFrameNorm_of_contDiff I b x0 hfcont
  have hcompact : HasCompactSupport (chartSecondDerivativeFrameNorm b I x0 h) :=
    hasCompactSupport_chartSecondDerivativeFrameNorm_of_contMDiff_two
      I b x0 hK hKsub hh hsupp
  simpa only [ν] using hcont.memLp_of_hasCompactSupport hcompact

set_option linter.unusedSectionVars false in
/-- A weighted weak chart witness controls the fixed-basis coordinate density on the same compact
piece once its stored second representative has the separately proved a.e. canonical coordinate
identification.  The proof transports that equality from raw Haar a.e. to the weighted restricted
measure, assembles the four scalar `MemLp` components into a finite product, and uses the elementary
four-component bound for the square-root density.  This remains a one-chart coordinate consumer:
it does not create an invariant Hessian, a chart cocycle, or a global `W^(2,2)_delta` field. -/
theorem HasWeightedChartH2.memLp_chartSecondDerivativeFrameNorm_of_ae_identification
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hboundary : μ (K \ interior K) = 0)
    (hH : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    MemLp (chartSecondDerivativeFrameNorm b I x0 h) 2
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K) := by
  let ν := (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K
  have hac : ν ≪ μ.restrict K := by
    dsimp [ν, ChartTransport.chartWeightedMeasure]
    exact (withDensity_absolutelyContinuous _ _).restrict K
  rcases hH with ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
  have hKt : K ⊆ (extChartAt I x0).target := hKsub.trans (chartU_subset_target I x0)
  have h0K : MemLp (chartRep I x0 h) 2 (μ.restrict K) :=
    ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ) hK hKt h0
  have h1K : ∀ v, MemLp (derivOne v) 2 (μ.restrict K) := by
    intro v
    exact ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ + 2) hK hKt (h1 v)
  have h2K : ∀ v w, MemLp (derivTwo v w) 2 (μ.restrict K) := by
    intro v w
    exact ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ + 4) hK hKt (h2 v w)
  have hweakLocal : ∀ v w,
      HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x0 h)
        (derivOne v) (derivTwo v w) v w K := by
    intro v w
    refine ⟨(hweak v w).toOn, ?_⟩
    intro L hL hLK
    have h0L : MemLp (chartRep I x0 h) 2 (μ.restrict L) := by
      have hL' := h0K.restrict L
      rwa [Measure.restrict_restrict_of_subset hLK] at hL'
    have h1L : MemLp (derivOne v) 2 (μ.restrict L) := by
      have hL' := (h1K v).restrict L
      rwa [Measure.restrict_restrict_of_subset hLK] at hL'
    have h2L : MemLp (derivTwo v w) 2 (μ.restrict L) := by
      have hL' := (h2K v w).restrict L
      rwa [Measure.restrict_restrict_of_subset hLK] at hL'
    exact ⟨h0L, h1L, h2L⟩
  rcases exists_classical_weighted_chart_derivatives_of_contDiff_chartWeightedMeasure
      I μ μ b rho δ x0 hK hKsub hh hsupp hrho hrhop with
    ⟨classicalOne, classicalTwo, -, -, -, classicalWeak, hclassOne, hclassTwo⟩
  have hEq : ∀ v w, ∀ᵐ y ∂μ, y ∈ K →
      derivTwo v w y = fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w := by
    intro v w
    have hEqInterior := (hweakLocal v w).unique_on_interior (classicalWeak v w)
    have hEqTwo : ∀ᵐ y ∂μ, y ∈ interior K →
        derivTwo v w y = classicalTwo v w y := hEqInterior.2
    have hEqTwoK := WeakDeriv.ae_imp_of_ae_imp_interior_of_measure_diff_zero
      hEqTwo hboundary
    filter_upwards [hEqTwoK] with y hy
    intro hyK
    exact (hy hyK).trans (hclassTwo v w y)
  have hfcont : ContDiff ℝ 2 (chartRep I x0 h) :=
    contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp
  have hEqChart : ∀ v w, ∀ᵐ y ∂μ, y ∈ K →
      derivTwo v w y = chartSecondDerivative I x0 h y v w := by
    intro v w
    filter_upwards [hEq v w] with y hy
    intro hyK
    calc
      derivTwo v w y =
          fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w := hy hyK
      _ = ((fderiv ℝ (fderiv ℝ (chartRep I x0 h)) y).flip v) w := by
        rw [fderiv_clm_apply]
        · simp
        · apply ContDiffAt.differentiableAt _ one_ne_zero
          exact (contDiff_iff_contDiffAt.mp hfcont y).fderiv_right (by norm_num)
        · exact differentiableAt_const v
      _ = chartSecondDerivative I x0 h y v w := rfl
  let F : E → Fin 2 → Fin 2 → ℝ :=
    fun y i j ↦ chartSecondDerivative I x0 h y (b i) (b j)
  have hcomponent : ∀ i j, MemLp (fun y ↦ F y i j) 2 ν := by
    intro i j
    have h2' : MemLp (derivTwo (b i) (b j)) 2 ν := by
      simpa [ν] using h2 (b i) (b j)
    have hEqRestr : ∀ᵐ y ∂μ.restrict K,
        derivTwo (b i) (b j) y = chartSecondDerivative I x0 h y (b i) (b j) :=
      (ae_restrict_iff' hK.measurableSet).2 (hEqChart (b i) (b j))
    have hEqWeighted : ∀ᵐ y ∂ν,
        derivTwo (b i) (b j) y = chartSecondDerivative I x0 h y (b i) (b j) :=
      hac.ae_eq hEqRestr
    simpa [F] using h2'.ae_eq hEqWeighted
  have hF : MemLp F 2 ν := by
    rw [memLp_pi_iff]
    intro i
    rw [memLp_pi_iff]
    intro j
    exact hcomponent i j
  have hFnorm : MemLp (fun y ↦ ‖F y‖) 2 ν := hF.norm
  have hmajorant : MemLp (fun y ↦ 2 * ‖F y‖) 2 ν := by
    have heq : (2 : ℝ) • (fun y ↦ ‖F y‖) = (fun y ↦ 2 * ‖F y‖) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [← heq]
    exact hFnorm.const_smul (2 : ℝ)
  have hFmeas : AEStronglyMeasurable F ν := hF.aestronglyMeasurable
  have hframe_meas : AEStronglyMeasurable
      (chartSecondDerivativeFrameNorm b I x0 h) ν := by
    have hG : Continuous (fun z : Fin 2 → Fin 2 → ℝ ↦
        Real.sqrt (∑ i, ∑ j, (z i j) ^ 2)) := by
      fun_prop
    have hG' := hG.comp_aestronglyMeasurable hFmeas
    change AEStronglyMeasurable
      (fun y ↦ Real.sqrt (∑ i, ∑ j, (F y i j) ^ 2)) ν
    exact hG'
  have hbound : ∀ y, chartSecondDerivativeFrameNorm b I x0 h y ≤ 2 * ‖F y‖ := by
    intro y
    have hterm : ∀ i j, (F y i j) ^ 2 ≤ ‖F y‖ ^ 2 := by
      intro i j
      have hij : ‖F y i j‖ ≤ ‖F y‖ :=
        (norm_le_pi_norm (F y i) j).trans (norm_le_pi_norm (F y) i)
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg (F y i j)) (norm_nonneg (F y))).2 hij
    have hsq : chartSecondDerivativeFrameSq b I x0 h y ≤ (2 * ‖F y‖) ^ 2 := by
      unfold chartSecondDerivativeFrameSq
      calc
        ∑ i, ∑ j, (chartSecondDerivative I x0 h y (b i) (b j)) ^ 2 ≤
            ∑ i, ∑ j, ‖F y‖ ^ 2 := by
          refine Finset.sum_le_sum (fun i hi ↦ Finset.sum_le_sum (fun j hj ↦ ?_))
          exact hterm i j
        _ = (2 * ‖F y‖) ^ 2 := by
          simp only [Fin.sum_univ_two]
          ring
    unfold chartSecondDerivativeFrameNorm
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hsq⟩
  refine hmajorant.mono' hframe_meas ?_
  apply ae_of_all ν
  intro y
  have hnonneg : 0 ≤ chartSecondDerivativeFrameNorm b I x0 h y := by
    unfold chartSecondDerivativeFrameNorm
    positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbound y

set_option linter.unusedSectionVars false in
/-- A compact smooth chart reading has symmetric ordered second weak witnesses almost everywhere.
The theorem consumes the explicit boundary-null classical identification and Mathlib's symmetry of
the second Fréchet derivative; it does not identify that symmetric coordinate tensor with an
invariant Hessian. -/
theorem HasWeightedChartH2.classical_second_derivative_ae_symmetric_of_measure_diff_zero
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (hH : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivTwo : E → E → E → ℝ, ∀ v w,
      ∀ᵐ y ∂μ, y ∈ K → derivTwo v w y = derivTwo w v y := by
  rcases HasWeightedChartH2.classical_derivatives_ae_eq_on_of_measure_diff_zero
      I μ b rho δ x0 hK hKsub hh hsupp hrho hrhop hboundary hH with
    ⟨-, derivTwo, -, hsecond⟩
  refine ⟨derivTwo, ?_⟩
  have hfcont : ContDiff ℝ 2 (chartRep I x0 h) :=
    contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp
  intro v w
  filter_upwards [hsecond v w, hsecond w v] with y hv hw
  intro hy
  calc
    derivTwo v w y =
        fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w := hv hy
    _ = ((fderiv ℝ (fderiv ℝ (chartRep I x0 h)) y).flip v) w := by
      rw [fderiv_clm_apply]
      · simp
      · apply ContDiffAt.differentiableAt _ one_ne_zero
        exact (contDiff_iff_contDiffAt.mp hfcont y).fderiv_right (by norm_num)
      · exact differentiableAt_const v
    _ = ((fderiv ℝ (fderiv ℝ (chartRep I x0 h)) y).flip w) v := by
      exact (contDiff_iff_contDiffAt.mp hfcont y).isSymmSndFDerivAt (by norm_num) w v
    _ = fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z w) y v := by
      rw [fderiv_clm_apply]
      · simp
      · apply ContDiffAt.differentiableAt _ one_ne_zero
        exact (contDiff_iff_contDiffAt.mp hfcont y).fderiv_right (by norm_num)
      · exact differentiableAt_const w
    _ = derivTwo w v y := (hw hy).symm

set_option linter.unusedSectionVars false in
/-- The ordered second weak witness can be read as the canonical second Fréchet derivative in
the fixed chart, with the order made explicit by `ContinuousLinearMap.flip`.  This is still only
an a.e. coordinate identification on one compact chart piece; no connection correction or
invariant Hessian is introduced here. -/
theorem HasWeightedChartH2.classical_second_derivative_ae_eq_fderiv_fderiv_flip_of_measure_diff_zero
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (hH : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivTwo : E → E → E → ℝ, ∀ v w,
      ∀ᵐ y ∂μ, y ∈ K →
        derivTwo v w y = ((fderiv ℝ (fderiv ℝ (chartRep I x0 h)) y).flip v) w := by
  rcases HasWeightedChartH2.classical_derivatives_ae_eq_on_of_measure_diff_zero
      I μ b rho δ x0 hK hKsub hh hsupp hrho hrhop hboundary hH with
    ⟨-, derivTwo, -, hsecond⟩
  refine ⟨derivTwo, ?_⟩
  have hfcont : ContDiff ℝ 2 (chartRep I x0 h) :=
    contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp
  intro v w
  filter_upwards [hsecond v w] with y hderiv
  intro hy
  calc
    derivTwo v w y =
        fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x0 h) z v) y w := hderiv hy
    _ = ((fderiv ℝ (fderiv ℝ (chartRep I x0 h)) y).flip v) w := by
      rw [fderiv_clm_apply]
      · simp
      · apply ContDiffAt.differentiableAt _ one_ne_zero
        exact (contDiff_iff_contDiffAt.mp hfcont y).fderiv_right (by norm_num)
      · exact differentiableAt_const v

set_option linter.unusedSectionVars false in
/-- The compact weighted ordered second representative can be expressed through the named
canonical coordinate bilinear map.  This is only a repackaging of the preceding a.e. equality;
the map is still chart-dependent and no connection or invariant Hessian is introduced. -/
theorem HasWeightedChartH2.classical_second_derivative_ae_eq_chartSecondDerivative_of_measure_diff_zero
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E}
    (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (hH : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivTwo : E → E → E → ℝ, ∀ v w,
      ∀ᵐ y ∂μ, y ∈ K → derivTwo v w y = chartSecondDerivative I x0 h y v w := by
  rcases HasWeightedChartH2.classical_second_derivative_ae_eq_fderiv_fderiv_flip_of_measure_diff_zero
      I μ b rho δ x0 hK hKsub hh hsupp hrho hrhop hboundary hH with
    ⟨derivTwo, hsecond⟩
  refine ⟨derivTwo, ?_⟩
  intro v w
  filter_upwards [hsecond v w] with y hderiv
  intro hy
  simpa [chartSecondDerivative] using (hderiv hy)

set_option linter.unusedSectionVars false in
/-- On a compact interior chart overlap, the weighted weak second representative in the target
chart has the exact classical coordinate-change expression almost everywhere.  The overlap
formula is obtained by composing the proved a.e. identification with the proved `C²` chain rule;
this is still a compact-local, chart-dependent statement and does not construct an invariant
Hessian, a global weighted `W^(2,2)` space, or an atlas gluing theorem. -/
theorem HasWeightedChartH2.classical_second_derivative_ae_eq_ext_coord_change_of_measure_diff_zero
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hKint : K ⊆ interior (range I)) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x').symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (hH : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K)
      x' h)
    (hchart : ContDiff ℝ 2 (chartRep I x h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h)) :
    ∃ derivTwo : E → E → E → ℝ, ∀ v w,
      ∀ᵐ y ∂μ, y ∈ K →
        derivTwo v w y =
          fderiv ℝ (chartRep I x h)
              (((extChartAt I x').symm.trans (extChartAt I x)) y)
              (fderiv ℝ (fun z ↦ fderiv ℝ
                (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z w) y v) +
            fderiv ℝ (fderiv ℝ (chartRep I x h))
              (((extChartAt I x').symm.trans (extChartAt I x)) y)
              (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y v)
              (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y w) := by
  have hKtarget : K ⊆ (extChartAt I x').target := by
    intro y hy
    have hy' : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source :=
      interior_subset (hKsource hy)
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy'
    exact hy'.1
  have hKsub : K ⊆ chartU I x' := by
    intro y hy
    exact ⟨hKtarget hy, hKint hy⟩
  rcases HasWeightedChartH2.classical_derivatives_ae_eq_on_of_measure_diff_zero
      I μ b rho δ x' hK hKsub hh hsupp hrho hrhop hboundary hH with
    ⟨-, derivTwo, -, hsecond⟩
  refine ⟨derivTwo, ?_⟩
  have hfcont : ContDiff ℝ 2 (chartRep I x' h) :=
    contDiff_chartRep_of_compactSupport I x' hK hKsub hh hsupp
  intro v w
  filter_upwards [hsecond v w] with y hderiv
  intro hy
  calc
    derivTwo v w y = chartSecondDerivative I x' h y v w := by
      calc
        derivTwo v w y =
            fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I x' h) z v) y w := hderiv hy
        _ = ((fderiv ℝ (fderiv ℝ (chartRep I x' h)) y).flip v) w := by
          rw [fderiv_clm_apply]
          · simp
          · apply ContDiffAt.differentiableAt _ one_ne_zero
            exact (contDiff_iff_contDiffAt.mp hfcont y).fderiv_right (by norm_num)
          · exact differentiableAt_const v
        _ = chartSecondDerivative I x' h y v w := rfl
    _ = _ := chartSecondDerivative_ext_coord_change_of_mem_interior_source
      (I := I) x x' hchart hchart' (hKsource hy) (hKint hy) v w

set_option linter.unusedSectionVars false in
/-- The explicit second-derivative coordinate-change expression on a compact interior overlap has
the target chart's exact weighted `L²` slot.  The target chart's smooth compact-support slot is
transported by the pointwise overlap formula on the compact set; this is a weighted compact-local
integrability consumer, not an invariant Hessian or a global Sobolev/gluing theorem. -/
theorem memLp_ext_coord_change_second_of_contMDiff_two_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hKint : K ⊆ interior (range I)) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x').symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hchart : ContDiff ℝ 2 (chartRep I x h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h)) (v w : E) :
    MemLp
      (fun y ↦
        fderiv ℝ (chartRep I x h)
            (((extChartAt I x').symm.trans (extChartAt I x)) y)
            (fderiv ℝ (fun z ↦ fderiv ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z w) y v) +
          fderiv ℝ (fderiv ℝ (chartRep I x h))
            (((extChartAt I x').symm.trans (extChartAt I x)) y)
            (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y v)
            (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y w))
      2 ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K) := by
  let ν := (ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K
  have hKtarget : K ⊆ (extChartAt I x').target := by
    intro y hy
    have hy' : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source :=
      interior_subset (hKsource hy)
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy'
    exact hy'.1
  have hKsub : K ⊆ chartU I x' := by
    intro y hy
    exact ⟨hKtarget hy, hKint hy⟩
  have hmem : MemLp (fun y ↦ chartSecondDerivative I x' h y v w) 2 ν := by
    simpa [ν] using memLp_chartSecondDerivative_apply_of_contMDiff_two_chartWeightedMeasure
      I μ b rho δ x' hK hKsub hh hsupp hrho hrhop v w
  have hEq : ∀ᵐ y ∂ν, chartSecondDerivative I x' h y v w =
      (fun z ↦
        fderiv ℝ (chartRep I x h)
            (((extChartAt I x').symm.trans (extChartAt I x)) z)
            (fderiv ℝ (fun q ↦ fderiv ℝ
              (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) q w) z v) +
          fderiv ℝ (fderiv ℝ (chartRep I x h))
            (((extChartAt I x').symm.trans (extChartAt I x)) z)
            (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z v)
            (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z w)) y := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact chartSecondDerivative_ext_coord_change_of_mem_interior_source
      (I := I) x x' hchart hchart' (hKsource hy) (hKint hy) v w
  simpa [ν] using hmem.ae_eq hEq

/-- The explicit scalar second-derivative expression used by the compact overlap integrability
consumer.  It is a coordinate formula only; naming it does not identify it with an invariant
Hessian or with a geometric end chart. -/
def extCoordChangeSecond (I : ModelWithCorners ℝ E H) (x x' : M) (h : M → ℝ)
    (y v w : E) : ℝ :=
  fderiv ℝ (chartRep I x h)
      (((extChartAt I x').symm.trans (extChartAt I x)) y)
      (fderiv ℝ (fun z ↦ fderiv ℝ
        (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) z w) y v) +
    fderiv ℝ (fderiv ℝ (chartRep I x h))
      (((extChartAt I x').symm.trans (extChartAt I x)) y)
      (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y v)
      (fderiv ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) y w)

set_option linter.unusedSectionVars false in
/-- The named second-order coordinate-change expression is exactly the source chart's canonical
second derivative on an interior overlap.  This is the direct classical normalization of the
expression; it does not transport weak representatives or assert an invariant Hessian. -/
theorem extCoordChangeSecond_eq_chartSecondDerivative_of_mem_interior_source
    (x x' : M) {h : M → ℝ}
    (hchart : ContDiff ℝ 2 (chartRep I x h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h)) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I)) (v w : E) :
    extCoordChangeSecond I x x' h y v w = chartSecondDerivative I x' h y v w := by
  unfold extCoordChangeSecond
  exact (chartSecondDerivative_ext_coord_change_of_mem_interior_source
    (I := I) x x' hchart hchart' hy hyint v w).symm

set_option linter.unusedSectionVars false in
/-- On a common interior source piece, the classical second-order transition expression does not
depend on which target chart is used.  Both expressions reduce to the same source-chart
`chartSecondDerivative`; this is a pointwise compact-overlap consistency result only, with no
weak cocycle, atlas gluing, invariant Hessian, or global `W^(2,2)` conclusion. -/
theorem extCoordChangeSecond_target_independent_of_mem_interior_source
    (x₁ x₂ x' : M) {h : M → ℝ}
    (hchart₁ : ContDiff ℝ 2 (chartRep I x₁ h))
    (hchart₂ : ContDiff ℝ 2 (chartRep I x₂ h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h)) {y : E}
    (hy₁ : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x₁)).source)
    (hy₂ : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x₂)).source)
    (hyint : y ∈ interior (range I)) (v w : E) :
    extCoordChangeSecond I x₁ x' h y v w = extCoordChangeSecond I x₂ x' h y v w := by
  rw [extCoordChangeSecond_eq_chartSecondDerivative_of_mem_interior_source
      (I := I) x₁ x' hchart₁ hchart' hy₁ hyint,
    extCoordChangeSecond_eq_chartSecondDerivative_of_mem_interior_source
      (I := I) x₂ x' hchart₂ hchart' hy₂ hyint]

set_option linter.unusedSectionVars false in
/-- On an interior overlap, the fixed-frame square-root density of the explicit second-order
coordinate-change expression is exactly the source chart's canonical second-derivative density.
This is a pointwise classical normalization; it does not identify a weak representative, a
Riemannian Hessian, or a global weighted Sobolev field. -/
theorem extCoordChangeSecond_frameNorm_eq_chartSecondDerivativeFrameNorm_of_mem_interior_source
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) {h : M → ℝ}
    (hchart : ContDiff ℝ 2 (chartRep I x h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h)) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I)) :
    Real.sqrt (∑ i, ∑ j, (extCoordChangeSecond I x x' h y (b i) (b j)) ^ 2) =
      chartSecondDerivativeFrameNorm b I x' h y := by
  unfold chartSecondDerivativeFrameNorm chartSecondDerivativeFrameSq
  congr 1
  refine Finset.sum_congr rfl (fun i hi ↦ Finset.sum_congr rfl (fun j hj ↦ ?_))
  rw [extCoordChangeSecond_eq_chartSecondDerivative_of_mem_interior_source
    (I := I) x x' hchart hchart' hy hyint (b i) (b j)]

set_option linter.unusedSectionVars false in
/-- A compact-local weighted `MemLp` bound for the explicit second-order frame density transfers
between target charts when the source chart and restricted measure are fixed.  The transfer uses
only the proved pointwise overlap normalization; it is not an atlas gluing or global weighted
`W^(2,2)` theorem. -/
theorem memLp_extCoordChangeSecond_frameNorm_target_independent_of_mem_interior_source
    (ν : Measure E) (b : Module.Basis (Fin 2) ℝ E) (x₁ x₂ x' : M) {K : Set E}
    (hK : IsCompact K) {h : M → ℝ}
    (hKsource₁ : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x₁)).source)
    (hKsource₂ : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x₂)).source)
    (hKint : K ⊆ interior (range I))
    (hchart₁ : ContDiff ℝ 2 (chartRep I x₁ h))
    (hchart₂ : ContDiff ℝ 2 (chartRep I x₂ h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h))
    (hmem : MemLp
      (fun y ↦ Real.sqrt (∑ i, ∑ j,
        (extCoordChangeSecond I x₁ x' h y (b i) (b j)) ^ 2)) 2 (ν.restrict K)) :
    MemLp
      (fun y ↦ Real.sqrt (∑ i, ∑ j,
        (extCoordChangeSecond I x₂ x' h y (b i) (b j)) ^ 2)) 2 (ν.restrict K) := by
  have hEq : ∀ᵐ y ∂(ν.restrict K),
      Real.sqrt (∑ i, ∑ j,
        (extCoordChangeSecond I x₁ x' h y (b i) (b j)) ^ 2) =
        Real.sqrt (∑ i, ∑ j,
          (extCoordChangeSecond I x₂ x' h y (b i) (b j)) ^ 2) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [extCoordChangeSecond_frameNorm_eq_chartSecondDerivativeFrameNorm_of_mem_interior_source
      (I := I) b x₁ x' hchart₁ hchart' (hKsource₁ hy) (hKint hy),
      extCoordChangeSecond_frameNorm_eq_chartSecondDerivativeFrameNorm_of_mem_interior_source
        (I := I) b x₂ x' hchart₂ hchart' (hKsource₂ hy) (hKint hy)]
  exact (memLp_congr_ae hEq).1 hmem

set_option linter.unusedSectionVars false in
/-- On a compact interior overlap, the explicit second-order frame-density `MemLp` statements
are equivalent for any two target charts sharing the same source chart and restricted measure.
This is the symmetric API form of the preceding one-way transfer; it remains a compact-local
coordinate result and does not assert atlas gluing, an invariant Hessian, or global weighted
`W^(2,2)`. -/
theorem memLp_extCoordChangeSecond_frameNorm_iff_target_independent_of_mem_interior_source
    (ν : Measure E) (b : Module.Basis (Fin 2) ℝ E) (x₁ x₂ x' : M) {K : Set E}
    (hK : IsCompact K) {h : M → ℝ}
    (hKsource₁ : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x₁)).source)
    (hKsource₂ : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x₂)).source)
    (hKint : K ⊆ interior (range I))
    (hchart₁ : ContDiff ℝ 2 (chartRep I x₁ h))
    (hchart₂ : ContDiff ℝ 2 (chartRep I x₂ h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h)) :
    MemLp
        (fun y ↦ Real.sqrt (∑ i, ∑ j,
          (extCoordChangeSecond I x₁ x' h y (b i) (b j)) ^ 2)) 2 (ν.restrict K) ↔
      MemLp
        (fun y ↦ Real.sqrt (∑ i, ∑ j,
          (extCoordChangeSecond I x₂ x' h y (b i) (b j)) ^ 2)) 2 (ν.restrict K) := by
  constructor
  · intro hmem
    exact memLp_extCoordChangeSecond_frameNorm_target_independent_of_mem_interior_source
      (I := I) ν b x₁ x₂ x' hK hKsource₁ hKsource₂ hKint hchart₁ hchart₂ hchart' hmem
  · intro hmem
    exact memLp_extCoordChangeSecond_frameNorm_target_independent_of_mem_interior_source
      (I := I) ν b x₂ x₁ x' hK hKsource₂ hKsource₁ hKint hchart₂ hchart₁ hchart' hmem

set_option linter.unusedSectionVars false in
/-- The explicit coordinate-transition second derivative has a finite fixed-basis square-root
weighted `L²` density on a compact interior overlap.  The proof assembles the four scalar
transition estimates into a finite product, then uses the elementary square-root bound.  This is
still smooth-core, chart-dependent compact data and does not assert frame invariance, an invariant
Hessian, atlas gluing, or global `W^(2,2)`. -/
theorem memLp_ext_coord_change_second_frameNorm_of_contMDiff_two_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hKint : K ⊆ interior (range I)) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x').symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hchart : ContDiff ℝ 2 (chartRep I x h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h)) :
    MemLp
      (fun y ↦ Real.sqrt (∑ i, ∑ j, (extCoordChangeSecond I x x' h y (b i) (b j)) ^ 2)) 2
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K) := by
  let ν := (ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K
  have hcomponent : ∀ i j, MemLp (fun y ↦ extCoordChangeSecond I x x' h y (b i) (b j)) 2 ν := by
    intro i j
    simpa [ν, extCoordChangeSecond] using
      memLp_ext_coord_change_second_of_contMDiff_two_chartWeightedMeasure
        I μ b rho δ x x' hK hKsource hKint hh hsupp hrho hrhop hchart hchart' (b i) (b j)
  let F : E → Fin 2 → Fin 2 → ℝ :=
    fun y i j ↦ extCoordChangeSecond I x x' h y (b i) (b j)
  have hF : MemLp F 2 ν := by
    rw [memLp_pi_iff]
    intro i
    rw [memLp_pi_iff]
    intro j
    simpa [F] using hcomponent i j
  have hFnorm : MemLp (fun y ↦ ‖F y‖) 2 ν := hF.norm
  have hmajorant : MemLp (fun y ↦ 2 * ‖F y‖) 2 ν := by
    have heq : (2 : ℝ) • (fun y ↦ ‖F y‖) = (fun y ↦ 2 * ‖F y‖) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [← heq]
    exact hFnorm.const_smul (2 : ℝ)
  have hFmeas : AEStronglyMeasurable F ν := hF.aestronglyMeasurable
  have hframe_meas : AEStronglyMeasurable
      (fun y ↦ Real.sqrt (∑ i, ∑ j, (F y i j) ^ 2)) ν := by
    have hG : Continuous (fun z : Fin 2 → Fin 2 → ℝ ↦
        Real.sqrt (∑ i, ∑ j, (z i j) ^ 2)) := by
      fun_prop
    exact hG.comp_aestronglyMeasurable hFmeas
  have hbound : ∀ y, Real.sqrt (∑ i, ∑ j, (F y i j) ^ 2) ≤ 2 * ‖F y‖ := by
    intro y
    have hterm : ∀ i j, (F y i j) ^ 2 ≤ ‖F y‖ ^ 2 := by
      intro i j
      have hij : ‖F y i j‖ ≤ ‖F y‖ :=
        (norm_le_pi_norm (F y i) j).trans (norm_le_pi_norm (F y) i)
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg (F y i j)) (norm_nonneg (F y))).2 hij
    have hsq : (∑ i, ∑ j, (F y i j) ^ 2) ≤ (2 * ‖F y‖) ^ 2 := by
      calc
        ∑ i, ∑ j, (F y i j) ^ 2 ≤ ∑ i, ∑ j, ‖F y‖ ^ 2 := by
          refine Finset.sum_le_sum (fun i hi ↦ Finset.sum_le_sum (fun j hj ↦ ?_))
          exact hterm i j
        _ = (2 * ‖F y‖) ^ 2 := by
          simp only [Fin.sum_univ_two]
          ring
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hsq⟩
  refine hmajorant.mono' hframe_meas ?_
  apply ae_of_all ν
  intro y
  have hnonneg : 0 ≤ Real.sqrt (∑ i, ∑ j, (F y i j) ^ 2) := Real.sqrt_nonneg _
  simpa only [F, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbound y

set_option linter.unusedSectionVars false in
/-- A weighted weak target-chart witness transfers through the proved compact overlap formula to
the explicit source-to-target coordinate-transition frame density.  The transfer uses the
boundary-null a.e. identification already available for the target chart and the pointwise
`C²` chain rule on the overlap.  It remains a chart-dependent compact-local result: it does not
identify the density with an invariant Hessian, prove a chart cocycle, or construct global
`W^(2,2)`. -/
theorem HasWeightedChartH2.memLp_ext_coord_change_second_frameNorm_of_ae_identification
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) (x x' : M) {K : Set E}
    (hK : IsCompact K)
    (hKsource : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hKint : K ⊆ interior (range I)) {h : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x').symm '' K → h p = 0)
    (hboundary : μ (K \ interior K) = 0)
    (hH : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K)
      x' h)
    (hchart : ContDiff ℝ 2 (chartRep I x h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h)) :
    MemLp
      (fun y ↦ Real.sqrt (∑ i, ∑ j, (extCoordChangeSecond I x x' h y (b i) (b j)) ^ 2)) 2
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K) := by
  have hKtarget : K ⊆ (extChartAt I x').target := by
    intro y hy
    have hy' : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source :=
      interior_subset (hKsource hy)
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy'
    exact hy'.1
  have hKsub : K ⊆ chartU I x' := by
    intro y hy
    exact ⟨hKtarget hy, hKint hy⟩
  have hchartFrame := HasWeightedChartH2.memLp_chartSecondDerivativeFrameNorm_of_ae_identification
    I μ b rho δ x' hK hKsub hrho hrhop hh hsupp hboundary hH
  let ν := (ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K
  have hEq : ∀ᵐ y ∂ν,
      chartSecondDerivativeFrameNorm b I x' h y =
        Real.sqrt (∑ i, ∑ j, (extCoordChangeSecond I x x' h y (b i) (b j)) ^ 2) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    have hpoint : ∀ i j,
        chartSecondDerivative I x' h y (b i) (b j) =
          extCoordChangeSecond I x x' h y (b i) (b j) := by
      intro i j
      exact chartSecondDerivative_ext_coord_change_of_mem_interior_source
        (I := I) x x' hchart hchart' (hKsource hy) (hKint hy) (b i) (b j)
    have hsum : ∑ i, ∑ j, (chartSecondDerivative I x' h y (b i) (b j)) ^ 2 =
        ∑ i, ∑ j, (extCoordChangeSecond I x x' h y (b i) (b j)) ^ 2 := by
      refine Finset.sum_congr rfl (fun i hi ↦ Finset.sum_congr rfl (fun j hj ↦ ?_))
      rw [hpoint i j]
    unfold chartSecondDerivativeFrameNorm chartSecondDerivativeFrameSq
    rw [hsum]
  simpa [ν] using hchartFrame.ae_eq hEq

set_option linter.unusedSectionVars false in
/-- A canonical source-chart weighted `H²` witness supplies the explicit second-order frame
density in every target chart on the same compact overlap, and the resulting `MemLp` statements
are equivalent.  The equivalence is only compact-local and keeps the source chart and its
restricted weighted measure fixed; it does not identify weak representatives globally or glue an
atlas. -/
theorem HasWeightedChartH2.memLp_extCoordChangeSecond_frameNorm_target_independent_of_source
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ)
    (x₁ x₂ x' : M) {K : Set E} (hK : IsCompact K)
    (hKsource₁ : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x₁)).source)
    (hKsource₂ : K ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x₂)).source)
    (hKint : K ⊆ interior (range I)) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x').symm '' K → h p = 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hboundary : μ (K \ interior K) = 0)
    (hH : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K)
      x' h)
    (hchart₁ : ContDiff ℝ 2 (chartRep I x₁ h))
    (hchart₂ : ContDiff ℝ 2 (chartRep I x₂ h))
    (hchart' : ContDiff ℝ 2 (chartRep I x' h)) :
    MemLp
        (fun y ↦ Real.sqrt (∑ i, ∑ j,
          (extCoordChangeSecond I x₁ x' h y (b i) (b j)) ^ 2)) 2
        ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K) ↔
      MemLp
        (fun y ↦ Real.sqrt (∑ i, ∑ j,
          (extCoordChangeSecond I x₂ x' h y (b i) (b j)) ^ 2)) 2
        ((ChartTransport.chartWeightedMeasure I μ b x' rho (2 * δ + 4)).restrict K) := by
  have h₁ := HasWeightedChartH2.memLp_ext_coord_change_second_frameNorm_of_ae_identification
    I μ b rho δ x₁ x' hK hKsource₁ hKint hrho hrhop hh hsupp hboundary hH hchart₁ hchart'
  have h₂ := HasWeightedChartH2.memLp_ext_coord_change_second_frameNorm_of_ae_identification
    I μ b rho δ x₂ x' hK hKsource₂ hKint hrho hrhop hh hsupp hboundary hH hchart₂ hchart'
  exact ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩

set_option linter.unusedSectionVars false in
/-- A canonical three-slot weighted chart witness on a compact piece gives the corresponding
weighted compact-local witness on every smaller displayed set.  The original derivative
witnesses are retained: their raw-Haar `L²` bounds are first obtained on the larger compact
piece and then restricted to each compact test support.  Thus the weak identities are genuinely
local on `L`, while the three weighted slots are exactly the restrictions to `L`.  This is
one-chart compact localization only; it does not construct a global norm or glue an atlas. -/
theorem HasWeightedChartH2.toWeightedChartH2On_of_subset_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K L : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) (hLK : L ⊆ K) {h : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (H : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    HasWeightedChartH2On I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict L)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict L)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict L)
      x0 h L := by
  rcases H with ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
  have hKt : K ⊆ (extChartAt I x0).target := hKsub.trans (chartU_subset_target I x0)
  have h0raw : MemLp (chartRep I x0 h) 2 (μ.restrict K) :=
    ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ) hK hKt h0
  have h1raw : ∀ v, MemLp (derivOne v) 2 (μ.restrict K) := fun v ↦
    ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ + 2) hK hKt (h1 v)
  have h2raw : ∀ v w, MemLp (derivTwo v w) 2 (μ.restrict K) := fun v w ↦
    ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ + 4) hK hKt (h2 v w)
  refine ⟨derivOne, derivTwo, ?_, ?_, ?_, ?_⟩
  · simpa only [Measure.restrict_restrict_of_subset hLK] using h0.restrict L
  · intro v
    simpa only [Measure.restrict_restrict_of_subset hLK] using (h1 v).restrict L
  · intro v w
    simpa only [Measure.restrict_restrict_of_subset hLK] using (h2 v w).restrict L
  · intro v w
    refine ⟨(hweak v w).toOn, ?_⟩
    intro S _ hSL
    have h0S := h0raw.restrict S
    have h1S := (h1raw v).restrict S
    have h2S := (h2raw v w).restrict S
    rw [Measure.restrict_restrict_of_subset (hSL.trans hLK)] at h0S h1S h2S
    exact ⟨h0S, h1S, h2S⟩

set_option linter.unusedSectionVars false in
/-- A smooth Euclidean cutoff that is one on a displayed subset of an honest chart gives a
nontrivial local weighted chart `H²` representative there.  Its global three-slot witness is
first built on the compact topological support of the cutoff, and the preceding localization
theorem then restricts it to `K`.  The displayed equality says only that this *one-chart*
representative reads as `1` on `K`; it does not identify a global weighted Sobolev space or
perform any overlap gluing. -/
theorem hasWeightedChartH2On_chartPush_cutoff_one_chartWeightedMeasure
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hKsub : K ⊆ chartU I x0)
    {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (hpsiK : ∀ y ∈ K, psi y = 1) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) ∧
      HasCompactSupport (ChartPush.chartPush I x0 psi) ∧
      (∀ y ∈ K, chartRep I x0 (ChartPush.chartPush I x0 psi) y = 1) ∧
      HasWeightedChartH2On I μ
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
        x0 (ChartPush.chartPush I x0 psi) K := by
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) :=
    ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub
  have hsupp : HasCompactSupport (ChartPush.chartPush I x0 psi) :=
    ChartPush.hasCompactSupport_chartPush_of_chartU I hpsic hpsisub
  have hzero : ∀ p, p ∉ (extChartAt I x0).symm '' tsupport psi →
      ChartPush.chartPush I x0 psi p = 0 := by
    intro p hp
    apply ChartPush.chartPush_eq_zero_of_notMem_chartSupp I x0
    simpa only [ChartPush.chartSupp] using hp
  have Hglobal := hasWeightedChartH2_of_contDiff_chartWeightedMeasure I μ μ b rho δ x0
    hpsic hpsisub hsmooth hzero hrho hrhop
  have hKsupp : K ⊆ tsupport psi := by
    intro y hy
    apply subset_tsupport psi
    change psi y ≠ 0
    rw [hpsiK y hy]
    norm_num
  refine ⟨hsmooth, hsupp, ?_, ?_⟩
  · intro y hy
    rw [ChartPush.chartRep_chartPush I x0 psi (hKsub hy), hpsiK y hy]
  · exact HasWeightedChartH2.toWeightedChartH2On_of_subset_chartWeightedMeasure
      I μ b rho δ x0 hpsic hpsisub hKsupp hrho hrhop Hglobal

set_option linter.unusedSectionVars false in
/-- Every compact piece inside an honest chart has a smooth, compactly chart-supported generator
whose chart reading is `1` on that piece and which belongs to the canonical three-slot local
weighted carrier there.  The cutoff is supplied by the Euclidean smooth Urysohn construction;
the preceding theorem supplies the weighted weak-second witness.  This proves non-vacuous
one-chart local sections, not a global `W^(2,2)` completion, a trace statement, or atlas gluing. -/
theorem exists_chartPush_cutoff_one_hasWeightedChartH2On_chartWeightedMeasure
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    ∃ psi : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi ∧
      HasCompactSupport psi ∧ tsupport psi ⊆ chartU I x0 ∧ (∀ y ∈ K, psi y = 1) ∧
      ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) ∧
      HasCompactSupport (ChartPush.chartPush I x0 psi) ∧
      (∀ y ∈ K, chartRep I x0 (ChartPush.chartPush I x0 psi) y = 1) ∧
      HasWeightedChartH2On I μ
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
        x0 (ChartPush.chartPush I x0 psi) K := by
  rcases exists_contDiff_cutoff_one_on_compact_subset_open hK (isOpen_chartU' I x0) hKsub with
    ⟨psi, hpsi, hpsic, hpsisub, -, hpsiK⟩
  rcases hasWeightedChartH2On_chartPush_cutoff_one_chartWeightedMeasure
      I μ b rho δ x0 hKsub hpsi hpsic hpsisub hpsiK hrho hrhop with
    ⟨hsmooth, hsupp, hread, Hlocal⟩
  exact ⟨psi, hpsi, hpsic, hpsisub, hpsiK, hsmooth, hsupp, hread, Hlocal⟩

set_option linter.unusedSectionVars false in
/-- On a nonempty compact subset of one honest chart, the canonical weighted local carrier has a
genuine nonzero representative.  Nonzeroness is witnessed by its chart reading, which is exactly
`1` at every point of `K`; it is not inferred from an abstract submodule or an empty-domain
argument.  This remains a one-chart compact fact and does not create a global Sobolev space. -/
theorem exists_nonzero_hasWeightedChartH2On_chartWeightedMeasure
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKne : K.Nonempty) (hKsub : K ⊆ chartU I x0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    ∃ f : M → ℝ, f ≠ 0 ∧ HasWeightedChartH2On I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 f K := by
  rcases exists_chartPush_cutoff_one_hasWeightedChartH2On_chartWeightedMeasure
      I μ b rho δ x0 hK hKsub hrho hrhop with
    ⟨psi, -, -, -, -, -, -, hread, Hlocal⟩
  refine ⟨ChartPush.chartPush I x0 psi, ?_, Hlocal⟩
  obtain ⟨y, hy⟩ := hKne
  intro hzero
  have hone := hread y hy
  rw [hzero, ChartBridge.chartRep_zero] at hone
  norm_num at hone

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A smooth compact chart push whose model support lands in one tangent-trivialization base set
inhabits the invariant supplied-connection Hilbert--Schmidt pre-carrier.  The image inclusion is
an explicit geometric localization hypothesis: it is used only to extend the local orthonormal
frame across the zero Hessian region.  This is a genuine smooth-core bridge, not an identification
of the weak chart witnesses with a global or Levi--Civita `W^(2,2)_δ` space. -/
theorem chartPush_memHilbertSchmidtData_of_image_tsupport_subset_trivialization
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b eb : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x0 xT : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (himage : (extChartAt I x0).symm '' tsupport psi ⊆
      (trivializationAt E (TangentSpace I (M := M)) xT).baseSet)
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    SecondOrderPre.HilbertSchmidtData I μ b rho δ cov (ChartPush.chartPush I x0 psi) := by
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) :=
    ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub
  have hsupp : HasCompactSupport (ChartPush.chartPush I x0 psi) :=
    ChartPush.hasCompactSupport_chartPush_of_chartU I hpsic hpsisub
  have hcompact : IsCompact ((extChartAt I x0).symm '' tsupport psi) :=
    hpsic.image_of_continuousOn ((continuousOn_extChartAt_symm x0).mono
      (hpsisub.trans (ChartPush.chartU_subset_target' I x0)))
  have hsupport : Function.support (ChartPush.chartPush I x0 psi) ⊆
      (extChartAt I x0).symm '' tsupport psi := by
    simpa only [ChartPush.chartSupp] using ChartPush.support_chartPush_subset I x0 psi
  have hbase : tsupport (ChartPush.chartPush I x0 psi) ⊆
      (trivializationAt E (TangentSpace I (M := M)) xT).baseSet :=
    (closure_minimal hsupport hcompact.isClosed).trans himage
  let : IsFiniteMeasureOnCompacts (MS.mu0 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu0 I μ b rho δ hrho hrhop
  let : IsFiniteMeasureOnCompacts (MS.mu1 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu1 I μ b rho δ hrho hrhop
  refine ⟨ContGrad.hasDiffGrad_of_contMDiff_two I hsmooth,
    (ContGrad.mem_C1d_of_contMDiff I μ b rho δ
      (hsmooth.of_le (by norm_num)) hsupp).2, ?_⟩
  refine ⟨SecondOrderPre.gramSchmidtOrthonormalExtension I xT eb hE, ?_⟩
  exact SecondOrderPre.memHessianFrameLp_of_contMDiff_two_hasCompactSupport_of_gramSchmidtTrivialization
    I μ b rho δ cov xT eb hE hsupp hbase hcov hsmooth hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- The automatic compact-support cover removes the separate tangent-base-set image hypothesis
for a smooth compact chart push.  This is the supplied-connection smooth-core Hessian package
only; it does not identify chart-local weak witnesses, form a completed `W^(2,2)_δ`, or construct
the Levi--Civita connection. -/
theorem chartPush_memHilbertSchmidtData_of_chartU
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x0 : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    SecondOrderPre.HilbertSchmidtData I μ b rho δ cov (ChartPush.chartPush I x0 psi) := by
  exact SecondOrderPre.hilbertSchmidtData_of_contMDiff_two_hasCompactSupport I μ b rho δ cov hE
    hcov
    (ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub)
    (ChartPush.hasCompactSupport_chartPush_of_chartU I hpsic hpsisub) hrho hrhop

/-- The smooth compact chart generator can simultaneously inhabit the existing first-order
weighted `C1d` carrier and the exact compact chart-local three-slot weak `H²` carrier.  These are
two separately proved memberships: this theorem does not equate their measures, complete the
local carrier, or turn either one into the paper's global `W^(2,2)_δ`. -/
theorem exists_chartPush_cutoff_one_mem_C1d_and_hasWeightedChartH2On
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    ∃ f : M → ℝ, f ∈ MS.C1d I μ b rho δ ∧
      HasWeightedChartH2On I μ
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
        x0 f K := by
  rcases exists_chartPush_cutoff_one_hasWeightedChartH2On_chartWeightedMeasure
      I μ b rho δ x0 hK hKsub hrho hrhop with
    ⟨psi, -, -, -, -, hsmooth, hsupp, -, Hlocal⟩
  let : IsFiniteMeasureOnCompacts (MS.mu0 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu0 I μ b rho δ hrho hrhop
  let : IsFiniteMeasureOnCompacts (MS.mu1 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu1 I μ b rho δ hrho hrhop
  refine ⟨ChartPush.chartPush I x0 psi, ?_, Hlocal⟩
  exact ContGrad.mem_C1d_of_contMDiff I μ b rho δ
    (hsmooth.of_le (by norm_num)) hsupp

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A smooth compact chart generator simultaneously has the existing first-order carrier, the
exact one-chart weighted weak `H²` witness, and a finite trace-Laplace slot on its full compact
support for the concrete chart-assembled candidate.  The last component remains conditional on
the two explicit correction-action hypotheses and uses a measure restricted to that support; this
does not create an unrestricted global `W^{2,2}` norm, identify Levi--Civita, or glue charts. -/
theorem exists_chartPush_cutoff_one_mem_C1d_hasWeightedChartH2On_and_laplacianOnSupport
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (chi : M → M → ℝ) (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))) :
    ∃ f : M → ℝ, f ∈ MS.C1d I μ b rho δ ∧
      HasWeightedChartH2On I μ
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
        x0 f K ∧
      MemLp (GlobalHessian.laplacianOfPartition I chi hsub hlf hsum f) 2
        ((MS.mu0 I μ b rho (δ + 2)).restrict (tsupport f)) := by
  rcases exists_chartPush_cutoff_one_hasWeightedChartH2On_chartWeightedMeasure
      I μ b rho δ x0 hK hKsub hrho hrhop with
    ⟨psi, -, -, -, -, hsmooth, hsupp, -, Hlocal⟩
  letI : IsFiniteMeasureOnCompacts (MS.mu0 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu0 I μ b rho δ hrho hrhop
  letI : IsFiniteMeasureOnCompacts (MS.mu1 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu1 I μ b rho δ hrho hrhop
  refine ⟨ChartPush.chartPush I x0 psi,
    ContGrad.mem_C1d_of_contMDiff I μ b rho δ (hsmooth.of_le (by norm_num)) hsupp,
    Hlocal, ?_⟩
  exact GlobalHessian.memLp_laplacianOfPartition_restrict_tsupport_of_action_of_contMDiff_two
    I μ b rho δ chi hcont hsub hlf hsum hmetric hcontorsion hsmooth hsupp hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A smooth compact chart generator has the local weighted weak `H²` witness and an
unrestricted finite trace-Laplace slot for the concrete chart-assembled candidate.  The global
`MemLp` conclusion comes only from compact support and supplied-connection locality; it neither
constructs the paper's `W^{2,2}` carrier nor identifies this conditional candidate as
Levi--Civita. -/
theorem exists_chartPush_cutoff_one_mem_C1d_hasWeightedChartH2On_and_laplacian
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (chi : M → M → ℝ) (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))) :
    ∃ f : M → ℝ, f ∈ MS.C1d I μ b rho δ ∧
      HasWeightedChartH2On I μ
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
        x0 f K ∧
      MemLp (GlobalHessian.laplacianOfPartition I chi hsub hlf hsum f) 2
        (MS.mu0 I μ b rho (δ + 2)) := by
  rcases exists_chartPush_cutoff_one_hasWeightedChartH2On_chartWeightedMeasure
      I μ b rho δ x0 hK hKsub hrho hrhop with
    ⟨psi, -, -, -, -, hsmooth, hsupp, -, Hlocal⟩
  letI : IsFiniteMeasureOnCompacts (MS.mu0 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu0 I μ b rho δ hrho hrhop
  letI : IsFiniteMeasureOnCompacts (MS.mu1 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu1 I μ b rho δ hrho hrhop
  refine ⟨ChartPush.chartPush I x0 psi,
    ContGrad.mem_C1d_of_contMDiff I μ b rho δ (hsmooth.of_le (by norm_num)) hsupp,
    Hlocal, ?_⟩
  exact GlobalHessian.memLp_laplacianOfPartition_of_action_of_contMDiff_two_hasCompactSupport
    I μ b rho δ chi hcont hsub hlf hsum hmetric hcontorsion hsmooth hsupp hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A compact smooth chart-push has a finite unrestricted local-frame Hessian slot in the
frame of that chart.  The frame is continuous only where the compact support lies, so this does
not assert a global frame or the paper's invariant `W^{2,2}` norm. -/
theorem memLp_hessianFrameNorm_chartPush_of_chartU
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b eb : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (chi : M → M → ℝ) (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))) :
    MemLp (CovariantHessian.hessianFrameNorm I
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) (ChartPush.chartPush I x0 psi)
      (fun x i ↦ RiemannianGradient.frame
        (trivializationAt E (TangentSpace I (M := M)) x0) eb i x)) 2
      (MS.mu2 I μ b rho δ) := by
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) :=
    ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub
  have hsupp : HasCompactSupport (ChartPush.chartPush I x0 psi) :=
    ChartPush.hasCompactSupport_chartPush_of_chartU I hpsic hpsisub
  have hframe : ∀ i, ContinuousOn (fun x ↦ TotalSpace.mk' E x
      (RiemannianGradient.frame (trivializationAt E (TangentSpace I (M := M)) x0) eb i x))
      (tsupport (ChartPush.chartPush I x0 psi)) := by
    intro i
    apply (RiemannianGradient.continuousOn_frame
      (trivializationAt E (TangentSpace I (M := M)) x0) eb i).mono
    change tsupport (ChartPush.chartPush I x0 psi) ⊆ (chartAt H x0).source
    exact ChartPush.tsupport_chartPush_subset_source I hpsic
      (hpsisub.trans (ChartPush.chartU_subset_target' I x0))
  exact SecondOrderPre.memLp_hessianFrameNorm_of_contMDiff_two_hasCompactSupport I μ b rho δ
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum)
    (fun x i ↦ RiemannianGradient.frame
      (trivializationAt E (TangentSpace I (M := M)) x0) eb i x)
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_action
      I chi hcont hsub hlf hsum hmetric hcontorsion)
    hsmooth hsupp hframe hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A compact smooth chart-push has a finite unrestricted Hessian `L²` slot in the continuous
Gram--Schmidt orthonormal frame of its chart.  On the support this is the genuine local
Hilbert--Schmidt density.  The conclusion is still a local smooth-core statement, not global
`W^{2,2}` or an atlas-gluing theorem. -/
theorem memLp_hessianFrameNorm_gramSchmidt_chartPush_of_chartU
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b eb : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (chi : M → M → ℝ) (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))) :
    MemLp (CovariantHessian.hessianFrameNorm I
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) (ChartPush.chartPush I x0 psi)
      (fun x i ↦ RiemannianGradient.gramSchmidtFrameFin2
        (trivializationAt E (TangentSpace I (M := M)) x0) eb i x)) 2
      (MS.mu2 I μ b rho δ) := by
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) :=
    ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub
  have hsupp : HasCompactSupport (ChartPush.chartPush I x0 psi) :=
    ChartPush.hasCompactSupport_chartPush_of_chartU I hpsic hpsisub
  have hframe : ∀ i, ContinuousOn (fun x ↦ TotalSpace.mk' E x
      (RiemannianGradient.gramSchmidtFrameFin2
        (trivializationAt E (TangentSpace I (M := M)) x0) eb i x))
      (tsupport (ChartPush.chartPush I x0 psi)) := by
    intro i
    apply (RiemannianGradient.continuousOn_gramSchmidtFrameFin2
      (trivializationAt E (TangentSpace I (M := M)) x0) eb i).mono
    change tsupport (ChartPush.chartPush I x0 psi) ⊆ (chartAt H x0).source
    exact ChartPush.tsupport_chartPush_subset_source I hpsic
      (hpsisub.trans (ChartPush.chartU_subset_target' I x0))
  exact SecondOrderPre.memLp_hessianFrameNorm_of_contMDiff_two_hasCompactSupport I μ b rho δ
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum)
    (fun x i ↦ RiemannianGradient.gramSchmidtFrameFin2
      (trivializationAt E (TangentSpace I (M := M)) x0) eb i x)
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_action
      I chi hcont hsub hlf hsum hmetric hcontorsion)
    hsmooth hsupp hframe hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- If the compact model support of a smooth chart push is explicitly carried into one tangent
trivialization base set, its supplied-connection Laplacian has the exact globally shifted
weighted `L²` slot.  The image inclusion is a real overlap hypothesis: neither the manifold
chart source nor the model chart target is identified with that tangent-trivialization base set.
This is a compact smooth-core bridge, not atlas gluing, a global `W^(2,2)` norm, or a
Levi--Civita identification. -/
theorem memLaplacianLp_chartPush_of_chartU_of_image_tsupport_subset_trivialization
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b eb : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x0 xT : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (himage : (extChartAt I x0).symm '' tsupport psi ⊆
      (trivializationAt E (TangentSpace I (M := M)) xT).baseSet)
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    MemLp (CovariantHessian.laplacian I cov (ChartPush.chartPush I x0 psi)) 2
      (MS.mu0 I μ b rho (δ + 2)) := by
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) :=
    ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub
  have hsupp : HasCompactSupport (ChartPush.chartPush I x0 psi) :=
    ChartPush.hasCompactSupport_chartPush_of_chartU I hpsic hpsisub
  have hcompact : IsCompact ((extChartAt I x0).symm '' tsupport psi) :=
    hpsic.image_of_continuousOn ((continuousOn_extChartAt_symm x0).mono
      (hpsisub.trans (ChartPush.chartU_subset_target' I x0)))
  have hsupport : Function.support (ChartPush.chartPush I x0 psi) ⊆
      (extChartAt I x0).symm '' tsupport psi := by
    simpa only [ChartPush.chartSupp] using ChartPush.support_chartPush_subset I x0 psi
  have hbase : tsupport (ChartPush.chartPush I x0 psi) ⊆
      (trivializationAt E (TangentSpace I (M := M)) xT).baseSet :=
    (closure_minimal hsupport hcompact.isClosed).trans himage
  exact SecondOrderPre.memLaplacianLp_of_contMDiff_two_hasCompactSupport_of_gramSchmidtTrivialization
    I μ b rho δ cov xT eb hE hsupp hbase hcov hsmooth hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- Every smooth compact chart push in `chartU` has the exact shifted weighted `L²` slot for the
supplied trace-Laplacian.  Compact support supplies the required finite tangent cover; this does
not turn the expression into the paper's Levi--Civita Laplace map or a map on a completed weak
`W^(2,2)_δ` domain. -/
theorem memLaplacianLp_chartPush_of_chartU
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x0 : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    MemLp (CovariantHessian.laplacian I cov (ChartPush.chartPush I x0 psi)) 2
      (MS.mu0 I μ b rho (δ + 2)) := by
  exact SecondOrderPre.memLaplacianLp_of_contMDiff_two_hasCompactSupport I μ b rho δ cov hE
    hcov
    (ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub)
    (ChartPush.hasCompactSupport_chartPush_of_chartU I hpsic hpsisub) hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- Under the explicit regularity premises for the chart-assembled metric/torsion-free candidate,
a smooth compact chart push has a global invariant Hilbert--Schmidt Hessian package for that
candidate.  The connection is metric-compatible and torsion-free by construction, but this is
not yet an unconditional Levi--Civita identification or a weak `W^(2,2)_δ` completion. -/
theorem chartPush_memHilbertSchmidtData_of_globalLeviCandidate_action
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (hE : Module.finrank ℝ E = 2)
    (chi : M → M → ℝ) (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)))
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    SecondOrderPre.HilbertSchmidtData I μ b rho δ
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) (ChartPush.chartPush I x0 psi) := by
  exact chartPush_memHilbertSchmidtData_of_chartU I μ b rho δ
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) x0 hpsi hpsic hpsisub hE
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_action
      I chi hcont hsub hlf hsum hmetric hcontorsion) hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- The same explicit candidate-regularity premises give the exact shifted weighted `L²` slot
for its trace-Hessian Laplace expression on every smooth compact chart push.  This is a concrete
candidate result, still conditional on those premises and not a bounded Laplace map on Paper 1's
completed Levi--Civita `W^(2,2)_δ` space. -/
theorem memLaplacianLp_chartPush_of_globalLeviCandidate_action
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (hE : Module.finrank ℝ E = 2)
    (chi : M → M → ℝ) (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)))
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    MemLp (CovariantHessian.laplacian I
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) (ChartPush.chartPush I x0 psi)) 2
      (MS.mu0 I μ b rho (δ + 2)) := by
  exact memLaplacianLp_chartPush_of_chartU I μ b rho δ
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) x0 hpsi hpsic hpsisub hE
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_action
      I chi hcont hsub hlf hsum hmetric hcontorsion) hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A non-vacuous compact chart cutoff simultaneously inhabits the existing first-order carrier,
the exact chart-local weak `H²` interface, and the supplied candidate's finite Laplace and
chart-frame Hessian slots.  This records a smooth core only: its Hessian frame is local and the
connection regularity is conditional, so it is not identified with the paper's `W^{2,2}` space. -/
theorem exists_chartPush_cutoff_one_conditional_smoothSecondCore
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b eb : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (chi : M → M → ℝ) (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))) :
    ∃ f : M → ℝ, f ∈ MS.C1d I μ b rho δ ∧
      HasWeightedChartH2On I μ
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
        x0 f K ∧
      MemLp (CovariantHessian.hessianFrameNorm I
        (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f
        (fun x i ↦ RiemannianGradient.frame
          (trivializationAt E (TangentSpace I (M := M)) x0) eb i x)) 2
        (MS.mu2 I μ b rho δ) ∧
      MemLp (GlobalHessian.laplacianOfPartition I chi hsub hlf hsum f) 2
        (MS.mu0 I μ b rho (δ + 2)) := by
  rcases exists_chartPush_cutoff_one_hasWeightedChartH2On_chartWeightedMeasure
      I μ b rho δ x0 hK hKsub hrho hrhop with
    ⟨psi, hpsi, hpsic, hpsisub, -, hsmooth, hsupp, -, Hlocal⟩
  letI : IsFiniteMeasureOnCompacts (MS.mu0 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu0 I μ b rho δ hrho hrhop
  letI : IsFiniteMeasureOnCompacts (MS.mu1 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu1 I μ b rho δ hrho hrhop
  refine ⟨ChartPush.chartPush I x0 psi,
    ContGrad.mem_C1d_of_contMDiff I μ b rho δ (hsmooth.of_le (by norm_num)) hsupp,
    Hlocal, ?_, ?_⟩
  · exact memLp_hessianFrameNorm_chartPush_of_chartU I μ b eb rho δ x0
      hpsi hpsic hpsisub hrho hrhop chi hcont hsub hlf hsum hmetric hcontorsion
  · exact GlobalHessian.memLp_laplacianOfPartition_of_action_of_contMDiff_two_hasCompactSupport
      I μ b rho δ chi hcont hsub hlf hsum hmetric hcontorsion hsmooth hsupp hrho hrhop

set_option linter.unusedSectionVars false in
/-- On a compact chart piece, the exact three weighted slots make all four pairings in the two
weak directional identities genuinely integrable for tests supported in that piece.  The original
weak identities are returned unchanged and still use `weakMu`; this theorem does not restrict
them to `μ.restrict K` and does not compare charts. -/
theorem HasWeightedChartH2.compact_test_pairings_integrable
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (H : HasWeightedChartH2 I weakMu
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      (∀ v φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        Integrable (fun y ↦ chartRep I x0 h y * fderiv ℝ φ y v) μ) ∧
      (∀ v φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        Integrable (fun y ↦ derivOne v y * φ y) μ) ∧
      (∀ v w φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        Integrable (fun y ↦ derivOne v y * fderiv ℝ φ y w) μ) ∧
      (∀ v w φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        Integrable (fun y ↦ derivTwo v w y * φ y) μ) ∧
      (∀ v w, HasWeakSecondLineDerivAt weakMu (chartRep I x0 h)
        (derivOne v) (derivTwo v w) v w) := by
  rcases H with ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
  have hKt : K ⊆ (extChartAt I x0).target := hKsub.trans (chartU_subset_target I x0)
  have h0raw := ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
    I μ b x0 hrho hrhop (2 * δ) hK hKt h0
  have h1raw : ∀ v, MemLp (derivOne v) 2 (μ.restrict K) := fun v ↦
    ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ + 2) hK hKt (h1 v)
  have h2raw : ∀ v w, MemLp (derivTwo v w) 2 (μ.restrict K) := fun v w ↦
    ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure
      I μ b x0 hrho hrhop (2 * δ + 4) hK hKt (h2 v w)
  refine ⟨derivOne, derivTwo, ?_, ?_, ?_, ?_, hweak⟩
  · intro v φ hφ hφc hφK
    exact integrable_mul_fderiv_test_of_memLp_restrict v h0raw hφ hφc hφK
  · intro v φ hφ hφc hφK
    exact integrable_mul_test_of_memLp_restrict (h1raw v) hφ.continuous hφc hφK
  · intro v w φ hφ hφc hφK
    exact integrable_mul_fderiv_test_of_memLp_restrict w (h1raw v) hφ hφc hφK
  · intro v w φ hφ hφc hφK
    exact integrable_mul_test_of_memLp_restrict (h2raw v w) hφ.continuous hφc hφK

set_option linter.unusedSectionVars false in
/-- The two weak directional identities from a weighted chart witness are meaningful on every
smooth compact test whose support stays in the chart compact piece: all four integrands are
genuinely integrable there.  This is a test-level localization of already supplied global
identities, not a weak derivative for the restricted measure and not overlap transport. -/
theorem HasWeightedChartH2.compact_weak_identities_with_integrable_pairings
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (H : HasWeightedChartH2 I weakMu
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      ∀ v w φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        Integrable (fun y ↦ chartRep I x0 h y * fderiv ℝ φ y v) μ ∧
        Integrable (fun y ↦ derivOne v y * φ y) μ ∧
        Integrable (fun y ↦ derivOne v y * fderiv ℝ φ y w) μ ∧
        Integrable (fun y ↦ derivTwo v w y * φ y) μ ∧
        (∫ y, chartRep I x0 h y * fderiv ℝ φ y v ∂weakMu =
          -∫ y, derivOne v y * φ y ∂weakMu) ∧
        (∫ y, derivOne v y * fderiv ℝ φ y w ∂weakMu =
          -∫ y, derivTwo v w y * φ y ∂weakMu) := by
  rcases HasWeightedChartH2.compact_test_pairings_integrable I μ b rho δ x0 hK hKsub
    hrho hrhop H with ⟨derivOne, derivTwo, hfd, hd1, hd1fd, hd2, hweak⟩
  refine ⟨derivOne, derivTwo, fun v w φ hφ hφc hφK ↦ ?_⟩
  exact ⟨hfd v φ hφ hφc hφK, hd1 v φ hφ hφc hφK,
    hd1fd v w φ hφ hφc hφK, hd2 v w φ hφ hφc hφK,
    hweak v w |>.1 φ hφ hφc, hweak v w |>.2 φ hφ hφc⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
/-- Forgetting the `L²` slots yields the chart-local weak-second predicate. -/
theorem HasChartH2.toWeakSecond {mu : Measure E} {x0 : M} {h : M → ℝ}
    (H : HasChartH2 I mu x0 h) :
    ChartWeakSecond.HasWeakSecondDerivativesInChart I mu x0 h :=
  by
    rcases H with ⟨derivOne, derivTwo, _, _, _, hweak⟩
    exact ⟨derivOne, derivTwo, hweak⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
/-- A fixed-chart `H²` witness supplies the compact-local second weak interface on every chosen
test domain: its three global raw-Haar `L²` slots restrict to every compact subset, and both weak
identities are tested only inside that domain.  This is localization in one chart, not chart
transition invariance or a global manifold Sobolev construction. -/
theorem HasChartH2.toWeakSecondOnLocallyL2 {mu : Measure E} {x0 : M} {h : M → ℝ}
    (H : HasChartH2 I mu x0 h) (U : Set E) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      ∀ v w : E, HasWeakSecondLineDerivAtOnLocallyL2 mu (chartRep I x0 h)
        (derivOne v) (derivTwo v w) v w U := by
  rcases H with ⟨derivOne, derivTwo, hf, hg, hh, hweak⟩
  refine ⟨derivOne, derivTwo, fun v w ↦ ⟨(hweak v w).toOn, ?_⟩⟩
  intro K _ _
  exact ⟨hf.restrict K, (hg v).restrict K, (hh v w).restrict K⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
/-- A fixed-chart `H²` witness depends only on the almost-everywhere class of its chart reading.
The derivative witnesses are unchanged.  This is quotient stability within one raw-Haar chart;
it does not compare different charts or measures. -/
theorem HasChartH2.congr_chartRep_ae {mu : Measure E} {x0 : M} {f g : M → ℝ}
    (H : HasChartH2 I mu x0 f)
    (hfg : chartRep I x0 f =ᵐ[mu] chartRep I x0 g) :
    HasChartH2 I mu x0 g := by
  rcases H with ⟨derivOne, derivTwo, hf0, hf1, hf2, hweak⟩
  refine ⟨derivOne, derivTwo, hf0.ae_eq hfg, hf1, hf2, ?_⟩
  intro v w
  exact HasWeakSecondLineDerivAt.congr (hweak v w) hfg
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_mul_continuous_compact {mu : Measure E} [mu.IsAddHaarMeasure]
    {f psi : E → ℝ} (hf : MemLp f 2 mu) (hpsi : Continuous psi)
    (hpsic : HasCompactSupport psi) : Integrable (fun x ↦ f x * psi x) mu := by
  exact MemLp.integrable_mul (p := 2) (q := 2) hf
    (hpsi.memLp_of_hasCompactSupport hpsic)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Multiplying an `L²` function by a continuous compactly supported scalar function preserves
`L²`. This is the norm-side companion to the integrability lemma above and is used by cutoff
localization. -/
theorem memLp_mul_continuous_compact {mu : Measure E} [mu.IsAddHaarMeasure]
    {f psi : E → ℝ} (hf : MemLp f 2 mu) (hpsi : Continuous psi)
    (hpsic : HasCompactSupport psi) : MemLp (fun x ↦ psi x * f x) 2 mu := by
  have htop : MemLp psi (⊤ : ℝ≥0∞) mu := hpsi.memLp_top_of_hasCompactSupport hpsic mu
  exact htop.fun_mul (r := 2) hf

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A compactly localized raw-Haar `L²` witness globalizes after multiplication by a continuous
cutoff whose topological support stays inside the displayed compact set.  The conclusion is
global only because the product vanishes outside that set; it does not turn the original `f`
into a global `L²` function or extend any weak derivative identity. -/
theorem memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset
    {mu : Measure E} [mu.IsAddHaarMeasure] {f psi : E → ℝ} {K : Set E}
    (hf : MemLp f 2 (mu.restrict K)) (hK : IsCompact K) (hpsi : Continuous psi)
    (hpsisub : tsupport psi ⊆ K) : MemLp (fun x ↦ psi x * f x) 2 mu := by
  have hlocal : MemLp (fun x ↦ psi x * f x) 2 (mu.restrict K) :=
    WeakDeriv.memLp_mul_continuous_restrict_compact hf hK hpsi
  have hindicator : MemLp (K.indicator fun x ↦ psi x * f x) 2 mu :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hlocal
  convert hindicator using 1
  ext x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hpsi0 : psi x = 0 := by
      by_contra hne
      exact hx (hpsisub (subset_tsupport psi (Function.mem_support.mpr hne)))
    simp [hpsi0]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The same compact-cutoff `L²` estimate for an arbitrary Borel measure that is finite on
compact sets.  This is the measure-theoretic form needed for the weighted `mu0`, `mu1`, and
`mu2` slots; Haar structure is not required, but compact finiteness is explicit. -/
theorem memLp_mul_continuous_compact_of_finite
    {mu : Measure E} [IsFiniteMeasureOnCompacts mu]
    {f psi : E → ℝ} (hf : MemLp f 2 mu) (hpsi : Continuous psi)
    (hpsic : HasCompactSupport psi) : MemLp (fun x ↦ psi x * f x) 2 mu := by
  have htop : MemLp psi (⊤ : ℝ≥0∞) mu := hpsi.memLp_top_of_hasCompactSupport hpsic mu
  exact htop.fun_mul (r := 2) hf

omit [FiniteDimensional ℝ E] in
/-- The finite-on-compacts version for a compactly supported derivative of a smooth multiplier.
It is the weighted-slot companion of `memLp_mul_fderiv_of_contDiff_compact`; no Haar structure or
raw-measure comparison is used. -/
theorem memLp_mul_fderiv_of_contDiff_compact_of_finite
    {mu : Measure E} [IsFiniteMeasureOnCompacts mu]
    {f psi : E → ℝ} (hf : MemLp f 2 mu) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (v : E) :
    MemLp (fun x ↦ f x * fderiv ℝ psi x v) 2 mu := by
  let dpsi : E → ℝ := fun x ↦ fderiv ℝ psi x v
  have hdpsi : Continuous dpsi := by
    simpa only [dpsi] using
      ((hpsi.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdpsic : HasCompactSupport dpsi := by
    simpa only [dpsi] using hpsic.fderiv_apply ℝ v
  have hmem := memLp_mul_continuous_compact_of_finite hf hdpsi hdpsic
  simpa only [dpsi, mul_comm] using hmem

omit [FiniteDimensional ℝ E] in
/-- The product of an `L²` function with a directional derivative of a smooth compact cutoff is
again `L²`. This is one of the cross terms in the second weak product rule. -/
theorem memLp_mul_fderiv_of_contDiff_compact {mu : Measure E} [mu.IsAddHaarMeasure]
    {f psi : E → ℝ} (hf : MemLp f 2 mu) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (v : E) :
    MemLp (fun x ↦ f x * fderiv ℝ psi x v) 2 mu := by
  let dpsi : E → ℝ := fun x ↦ fderiv ℝ psi x v
  have hdpsi : Continuous dpsi := by
    simpa only [dpsi] using
      ((hpsi.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdpsic : HasCompactSupport dpsi := by
    simpa only [dpsi] using hpsic.fderiv_apply ℝ v
  have hmem := memLp_mul_continuous_compact hf hdpsi hdpsic
  simpa only [dpsi, mul_comm] using hmem

omit [FiniteDimensional ℝ E] in
private theorem integrable_mul_test_deriv {mu : Measure E} [mu.IsAddHaarMeasure]
    {f phi : E → ℝ} (hf : MemLp f 2 mu) (v : E)
    (hphi : ContDiff ℝ ∞ phi) (hphic : HasCompactSupport phi) :
    Integrable (fun x ↦ f x * fderiv ℝ phi x v) mu := by
  apply integrable_mul_continuous_compact hf
  · exact (hphi.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact hphic.fderiv_apply ℝ v

omit [FiniteDimensional ℝ E] in
/-- The weak Leibniz rule with a smooth multiplier, specialized so that all three integrability
premises follow from `L²` witnesses and compact support of the test function. This is the
first-order localization ingredient for the chart-local weak `H²` predicate; the corresponding
second-order product rule is still separate work. -/
theorem hasWeakLineDerivAt_mul_smooth_of_memLp
    {mu : Measure E} [mu.IsAddHaarMeasure] {f g psi : E → ℝ} {v : E}
    (h : HasWeakLineDerivAt mu f g v)
    (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) (hpsi : ContDiff ℝ ∞ psi) :
    HasWeakLineDerivAt mu (fun x ↦ psi x * f x)
      (fun x ↦ psi x * g x + f x * fderiv ℝ psi x v) v := by
  apply h.mul_smooth hpsi
  · intro phi hphi hphic
    have hI := integrable_mul_continuous_compact hf
      (hpsi.continuous.mul ((hphi.continuous_fderiv (by simp)).clm_apply continuous_const))
      ((hphic.fderiv_apply ℝ v).mul_left)
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro phi hphi hphic
    let dpsi : E → ℝ := fun x ↦ fderiv ℝ psi x v
    have hdpsi : Continuous dpsi := by
      simpa only [dpsi] using
        ((hpsi.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hI := integrable_mul_continuous_compact hf
      (hdpsi.mul hphi.continuous) hphic.mul_left
    simpa only [dpsi, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro phi hphi hphic
    have hI := integrable_mul_continuous_compact hg
      (hpsi.continuous.mul hphi.continuous) hphic.mul_left
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- The finite smooth variable-vector weak formula with its three integrability obligations
discharged from global raw-Haar `L²` witnesses. Compact support of the test and of its directional
derivative supplies the necessary `L²` factors; no chart change, density comparison, or
transformed weak witness is asserted. -/
theorem integral_fderiv_apply_smooth_vectorField_of_memLp
    {mu : Measure E} [mu.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    {f phi : E → ℝ} {v : ι → E} {g a : ι → E → ℝ}
    (hweak : ∀ i, HasWeakLineDerivAt mu f (g i) (v i))
    (hf : MemLp f 2 mu) (hg : ∀ i, MemLp (g i) 2 mu)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hphi : ContDiff ℝ ∞ phi)
    (hphic : HasCompactSupport phi) :
    ∫ x, f x * fderiv ℝ phi x (∑ i, a i x • v i) ∂mu =
      -∫ x, (∑ i, (a i x * g i x + f x * fderiv ℝ (a i) x (v i))) * phi x ∂mu := by
  apply WeakDeriv.integral_fderiv_apply_smooth_vectorField hweak ha hphi hphic
  · intro i
    have hI := integrable_mul_continuous_compact hf
      ((ha i).continuous.mul ((hphi.continuous_fderiv (by simp)).clm_apply continuous_const))
      (hphic.fderiv_apply ℝ (v i)).mul_left
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro i
    let da : E → ℝ := fun x ↦ fderiv ℝ (a i) x (v i)
    have hda : Continuous da := by
      simpa only [da] using
        (((ha i).continuous_fderiv (by simp)).clm_apply continuous_const)
    have hI := integrable_mul_continuous_compact hf (hda.mul hphi.continuous) hphic.mul_left
    simpa only [da, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro i
    have hI := integrable_mul_continuous_compact (hg i)
      ((ha i).continuous.mul hphi.continuous) hphic.mul_left
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI

omit [FiniteDimensional ℝ E] in
/-- Addition of weak derivatives when the two functions and their derivative witnesses are in
`L²`. This packages the test-integrability bookkeeping needed to assemble product-rule terms. -/
theorem hasWeakLineDerivAt_add_of_memLp
    {mu : Measure E} [mu.IsAddHaarMeasure] {f₁ f₂ g₁ g₂ : E → ℝ} {v : E}
    (h₁ : HasWeakLineDerivAt mu f₁ g₁ v) (h₂ : HasWeakLineDerivAt mu f₂ g₂ v)
    (hf₁ : MemLp f₁ 2 mu) (hf₂ : MemLp f₂ 2 mu)
    (hg₁ : MemLp g₁ 2 mu) (hg₂ : MemLp g₂ 2 mu) :
    HasWeakLineDerivAt mu (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) v :=
  h₁.add h₂
    (fun _phi hphi hphic ↦ integrable_mul_test_deriv hf₁ v hphi hphic)
    (fun _phi hphi hphic ↦ integrable_mul_test_deriv hf₂ v hphi hphic)
    (fun _phi hphi hphic ↦ integrable_mul_continuous_compact hg₁ hphi.continuous hphic)
    (fun _phi hphi hphic ↦ integrable_mul_continuous_compact hg₂ hphi.continuous hphic)

omit [FiniteDimensional ℝ E] in
/-- The ordered second weak derivative of a product with a smooth multiplier.  The four
explicit `L²` premises for the intermediate product-rule terms are deliberately retained: this
lemma is the algebraic weak-derivative step, while compact-cutoff estimates that discharge them
belong to the subsequent localization theorem. -/
theorem hasWeakSecondLineDerivAt_mul_smooth_of_memLp
    {mu : Measure E} [mu.IsAddHaarMeasure]
    {f dfv dfw d2vw psi : E → ℝ} {v w : E}
    (hfv : HasWeakLineDerivAt mu f dfv v)
    (hdfv : HasWeakLineDerivAt mu dfv d2vw w)
    (hfw : HasWeakLineDerivAt mu f dfw w)
    (hf : MemLp f 2 mu) (hdfvLp : MemLp dfv 2 mu) (hdfwLp : MemLp dfw 2 mu)
    (hd2Lp : MemLp d2vw 2 mu) (hpsi : ContDiff ℝ ∞ psi)
    (hA0 : MemLp (fun x ↦ psi x * dfv x) 2 mu)
    (hB0 : MemLp (fun x ↦ fderiv ℝ psi x v * f x) 2 mu)
    (hA1 : MemLp (fun x ↦ psi x * d2vw x + dfv x * fderiv ℝ psi x w) 2 mu)
    (hB1 : MemLp (fun x ↦ fderiv ℝ psi x v * dfw x +
      f x * fderiv ℝ (fun y ↦ fderiv ℝ psi y v) x w) 2 mu) :
    HasWeakSecondLineDerivAt mu (fun x ↦ psi x * f x)
      (fun x ↦ psi x * dfv x + f x * fderiv ℝ psi x v)
      (fun x ↦ psi x * d2vw x + dfv x * fderiv ℝ psi x w +
        dfw x * fderiv ℝ psi x v + f x * fderiv ℝ (fun y ↦ fderiv ℝ psi y v) x w) v w := by
  have hfirst := hasWeakLineDerivAt_mul_smooth_of_memLp hfv hf hdfvLp hpsi
  have hdpsi : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ psi x v) := by
    simpa using (hpsi.fderiv_right (by simp)).clm_apply contDiff_const
  have hA := hasWeakLineDerivAt_mul_smooth_of_memLp hdfv hdfvLp hd2Lp hpsi
  have hB := hasWeakLineDerivAt_mul_smooth_of_memLp hfw hf hdfwLp hdpsi
  refine ⟨hfirst, ?_⟩
  have hadd := hasWeakLineDerivAt_add_of_memLp hA hB hA0 hB0 hA1 hB1
  convert hadd using 1 <;> ext x <;> ring

omit [FiniteDimensional ℝ E] in
/-- Compact support of a smooth multiplier supplies all intermediate `L²` product bounds in the
ordered second weak product rule.  This is the Euclidean weak-derivative core of second-order
cutoff localization; it still makes no claim about chart transitions, weights, or a global
manifold `W^(2,2)` space. -/
theorem hasWeakSecondLineDerivAt_mul_smooth_of_compact
    {mu : Measure E} [mu.IsAddHaarMeasure]
    {f dfv dfw d2vw psi : E → ℝ} {v w : E}
    (hfv : HasWeakLineDerivAt mu f dfv v)
    (hdfv : HasWeakLineDerivAt mu dfv d2vw w)
    (hfw : HasWeakLineDerivAt mu f dfw w)
    (hf : MemLp f 2 mu) (hdfvLp : MemLp dfv 2 mu) (hdfwLp : MemLp dfw 2 mu)
    (hd2Lp : MemLp d2vw 2 mu) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) :
    HasWeakSecondLineDerivAt mu (fun x ↦ psi x * f x)
      (fun x ↦ psi x * dfv x + f x * fderiv ℝ psi x v)
      (fun x ↦ psi x * d2vw x + dfv x * fderiv ℝ psi x w +
        dfw x * fderiv ℝ psi x v + f x * fderiv ℝ (fun y ↦ fderiv ℝ psi y v) x w) v w := by
  apply hasWeakSecondLineDerivAt_mul_smooth_of_memLp hfv hdfv hfw hf hdfvLp hdfwLp hd2Lp hpsi
  · exact memLp_mul_continuous_compact hdfvLp hpsi.continuous hpsic
  · simpa only [mul_comm] using memLp_mul_fderiv_of_contDiff_compact hf hpsi hpsic v
  · exact (memLp_mul_continuous_compact hd2Lp hpsi.continuous hpsic).add
      (memLp_mul_fderiv_of_contDiff_compact hdfvLp hpsi hpsic w)
  · have hdpsi : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ psi x v) := by
      simpa using (hpsi.fderiv_right (by simp)).clm_apply contDiff_const
    have hdpsic : HasCompactSupport (fun x ↦ fderiv ℝ psi x v) := by
      simpa using hpsic.fderiv_apply ℝ v
    have hterm1 : MemLp (fun x ↦ fderiv ℝ psi x v * dfw x) 2 mu := by
      simpa only [mul_comm] using
        memLp_mul_fderiv_of_contDiff_compact hdfwLp hpsi hpsic v
    have hterm2 := memLp_mul_fderiv_of_contDiff_compact hf hdpsi hdpsic w
    exact hterm1.add hterm2

omit [FiniteDimensional ℝ E] in
/-- The ordered second weak derivative of a smooth cutoff product needs only compact-restricted
raw-Haar `L²` bounds when the cutoff support lies in that compact set.  The first and second
weak identities themselves remain global, while every product witness is globalized separately
by its vanishing outside the cutoff support.  This is a cutoff-localization result, not a
chart-overlap or weighted-Sobolev theorem. -/
theorem hasWeakSecondLineDerivAt_mul_smooth_of_memLp_restrict_of_tsupport_subset
    {mu : Measure E} [mu.IsAddHaarMeasure]
    {f dfv dfw d2vw psi : E → ℝ} {v w : E} {K : Set E}
    (hfv : HasWeakLineDerivAt mu f dfv v)
    (hdfv : HasWeakLineDerivAt mu dfv d2vw w)
    (hfw : HasWeakLineDerivAt mu f dfw w)
    (hf : MemLp f 2 (mu.restrict K)) (hdfvLp : MemLp dfv 2 (mu.restrict K))
    (hdfwLp : MemLp dfw 2 (mu.restrict K)) (hd2Lp : MemLp d2vw 2 (mu.restrict K))
    (hK : IsCompact K) (hpsi : ContDiff ℝ ∞ psi) (hpsisub : tsupport psi ⊆ K) :
    HasWeakSecondLineDerivAt mu (fun x ↦ psi x * f x)
      (fun x ↦ psi x * dfv x + f x * fderiv ℝ psi x v)
      (fun x ↦ psi x * d2vw x + dfv x * fderiv ℝ psi x w +
        dfw x * fderiv ℝ psi x v + f x * fderiv ℝ (fun y ↦ fderiv ℝ psi y v) x w) v w := by
  have hfirst := hfv.mul_smooth_of_memLp_restrict_of_tsupport_subset hf hdfvLp hpsi hpsisub
  have hleft := hdfv.mul_smooth_of_memLp_restrict_of_tsupport_subset
    hdfvLp hd2Lp hpsi hpsisub
  let dpsiV : E → ℝ := fun x ↦ fderiv ℝ psi x v
  have hdpsiV : ContDiff ℝ ∞ dpsiV := by
    simpa only [dpsiV] using (hpsi.fderiv_right (by simp)).clm_apply contDiff_const
  have hdpsiVsub : tsupport dpsiV ⊆ K := by
    exact (EuclideanClosable.tsupport_fderiv_apply_subset v).trans hpsisub
  have hright := hfw.mul_smooth_of_memLp_restrict_of_tsupport_subset
    hf hdfwLp hdpsiV hdpsiVsub
  have hA0 : MemLp (fun x ↦ psi x * dfv x) 2 mu :=
    memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset hdfvLp hK hpsi.continuous hpsisub
  have hB0 : MemLp (fun x ↦ dpsiV x * f x) 2 mu :=
    memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset hf hK hdpsiV.continuous hdpsiVsub
  have hpsiW : Continuous (fun x ↦ fderiv ℝ psi x w) :=
    (hpsi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpsiWsub : tsupport (fun x ↦ fderiv ℝ psi x w) ⊆ K :=
    (EuclideanClosable.tsupport_fderiv_apply_subset w).trans hpsisub
  have hA1 : MemLp (fun x ↦ psi x * d2vw x + dfv x * fderiv ℝ psi x w) 2 mu := by
    refine (memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset hd2Lp hK
      hpsi.continuous hpsisub).add ?_
    simpa only [mul_comm] using
      (memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset hdfvLp hK hpsiW hpsiWsub)
  let ddpsiV : E → ℝ := fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ psi y v) x w
  have hddpsiV : Continuous ddpsiV := by
    simpa only [ddpsiV] using (hdpsiV.continuous_fderiv (by simp)).clm_apply continuous_const
  have hddpsiVsub : tsupport ddpsiV ⊆ K := by
    exact (EuclideanClosable.tsupport_fderiv_apply_subset (φ := dpsiV) w).trans hdpsiVsub
  have hB1 : MemLp (fun x ↦ fderiv ℝ psi x v * dfw x + f x *
      fderiv ℝ (fun y ↦ fderiv ℝ psi y v) x w) 2 mu := by
    refine (memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset hdfwLp hK
      hdpsiV.continuous hdpsiVsub).add ?_
    simpa only [ddpsiV, mul_comm] using
      (memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset hf hK hddpsiV hddpsiVsub)
  have hsecond := hasWeakLineDerivAt_add_of_memLp hleft hright hA0 hB0 hA1 hB1
  refine ⟨hfirst, ?_⟩
  simpa only [dpsiV, ddpsiV, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm,
    mul_comm] using hsecond

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- The chart-local weak `H²` predicate is closed under addition. The only analytic input is
Hölder integrability of an `L²` witness times a compactly supported smooth test function. -/
theorem HasChartH2.add {mu : Measure E} [mu.IsAddHaarMeasure] {x0 : M} {f g : M → ℝ}
    (hf : HasChartH2 I mu x0 f) (hg : HasChartH2 I mu x0 g) :
    HasChartH2 I mu x0 (f + g) := by
  rcases hf with ⟨df1, d2f, hf0, hf1, hf2, hfweak⟩
  rcases hg with ⟨dg1, d2g, hg0, hg1, hg2, hgweak⟩
  refine ⟨df1 + dg1, d2f + d2g, ?_, ?_, ?_, ?_⟩
  · rw [ChartBridge.chartRep_add I x0 f g]
    exact hf0.add hg0
  · intro v
    exact (hf1 v).add (hg1 v)
  · intro v w
    exact (hf2 v w).add (hg2 v w)
  · intro v w
    constructor
    · rw [ChartBridge.chartRep_add I x0 f g]
      exact HasWeakLineDerivAt.add (hfweak v w).1 (hgweak v w).1
        (fun phi hphi hphic ↦ integrable_mul_test_deriv hf0 v hphi hphic)
        (fun phi hphi hphic ↦ integrable_mul_test_deriv hg0 v hphi hphic)
        (fun phi hphi hphic ↦ integrable_mul_continuous_compact (hf1 v) hphi.continuous hphic)
        (fun phi hphi hphic ↦ integrable_mul_continuous_compact (hg1 v) hphi.continuous hphic)
    · exact HasWeakLineDerivAt.add (hfweak v w).2 (hgweak v w).2
        (fun phi hphi hphic ↦ integrable_mul_test_deriv (hf1 v) w hphi hphic)
        (fun phi hphi hphic ↦ integrable_mul_test_deriv (hg1 v) w hphi hphic)
        (fun phi hphi hphic ↦ integrable_mul_continuous_compact (hf2 v w) hphi.continuous hphic)
        (fun phi hphi hphic ↦ integrable_mul_continuous_compact (hg2 v w) hphi.continuous hphic)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
/-- The chart-local weak `H²` predicate is closed under scalar multiplication. -/
theorem HasChartH2.smul {mu : Measure E} [mu.IsAddHaarMeasure] {x0 : M} {f : M → ℝ}
    (c : ℝ) (hf : HasChartH2 I mu x0 f) :
    HasChartH2 I mu x0 (c • f) := by
  rcases hf with ⟨df1, d2f, hf0, hf1, hf2, hfweak⟩
  refine ⟨(fun v y ↦ c * df1 v y), (fun v w y ↦ c * d2f v w y), ?_, ?_, ?_, ?_⟩
  · rw [ChartBridge.chartRep_smul I x0 c f]
    exact hf0.const_smul c
  · intro v
    exact (hf1 v).const_mul c
  · intro v w
    exact (hf2 v w).const_mul c
  · intro v w
    constructor
    · rw [ChartBridge.chartRep_smul I x0 c f]
      exact (hfweak v w).1.const_mul c
    · simpa only using (hfweak v w).2.const_mul c

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsManifold I 2 M] in
set_option linter.unusedSectionVars false in
/-- Reading multiplication by an extension-by-zero chart function gives the corresponding
Euclidean product everywhere.  Both sides vanish off `chartU`; on `chartU`, the chart inverse
lands in the chart source and `chartPush` reads back as `psi`.

This identity is deliberately tied to `ChartPush.chartPush`: it does not assert that an arbitrary
manifold multiplier has a prescribed chart reading. -/
theorem chartRep_chartPush_mul (x0 : M) (psi : E → ℝ) (f : M → ℝ) :
    chartRep I x0 (fun p ↦ ChartPush.chartPush I x0 psi p * f p) =
      fun y ↦ psi y * chartRep I x0 f y := by
  funext y
  by_cases hy : y ∈ chartU I x0
  · rw [ChartBridge.chartRep_eq_of_mem' I x0 _ hy,
      ChartBridge.chartRep_eq_of_mem' I x0 f hy]
    have hyt : y ∈ (extChartAt I x0).target := hy.1
    have hys : (extChartAt I x0).symm y ∈ (chartAt H x0).source := by
      have := (extChartAt I x0).map_target hyt
      rwa [extChartAt_source] at this
    rw [ChartPush.chartPush_eq_of_mem I x0 psi hys, (extChartAt I x0).right_inv hyt]
  · rw [ChartBridge.chartRep_eq_zero_of_notMem I x0 _ hy,
      ChartBridge.chartRep_eq_zero_of_notMem I x0 f hy, mul_zero]

set_option linter.unusedSectionVars false in
/-- A weighted chart-local `H²` cutoff theorem with every cross-slot and raw-Haar premise made
explicit.  The three-slot paper norm alone gives only the `mu0`, `mu1`, and `mu2` memberships;
the product rule additionally needs the zeroth function in `mu1` and `mu2`, the first witnesses
in `mu2`, and all witnesses in the raw weak measure.  Those transfers are not inferred here.

Under these displayed premises, multiplication by a compactly supported smooth Euclidean cutoff
and extension by zero through `chartPush` preserves the weighted chart predicate.  This is a
localization lemma, not a global weighted `W^(2,2)` construction or a chart-overlap theorem. -/
theorem hasWeightedChartH2_mul_chartPush_cutoff_of_explicit_memLp [T2Space M]
    {weakMu mu0 mu1 mu2 : Measure E} [weakMu.IsAddHaarMeasure]
    [IsFiniteMeasureOnCompacts mu0] [IsFiniteMeasureOnCompacts mu1]
    [IsFiniteMeasureOnCompacts mu2] {x0 : M} {f : M → ℝ} {psi : E → ℝ}
    {derivOne : E → E → ℝ} {derivTwo : E → E → E → ℝ}
    (hf0 : MemLp (chartRep I x0 f) 2 mu0)
    (hf1 : ∀ v : E, MemLp (derivOne v) 2 mu1)
    (hf2 : ∀ v w : E, MemLp (derivTwo v w) 2 mu2)
    (hweak : ∀ v w : E,
      HasWeakSecondLineDerivAt weakMu (chartRep I x0 f)
        (derivOne v) (derivTwo v w) v w)
    (hf0_mu1 : MemLp (chartRep I x0 f) 2 mu1)
    (hf0_mu2 : MemLp (chartRep I x0 f) 2 mu2)
    (hf1_mu2 : ∀ v : E, MemLp (derivOne v) 2 mu2)
    (hraw0 : MemLp (chartRep I x0 f) 2 weakMu)
    (hraw1 : ∀ v : E, MemLp (derivOne v) 2 weakMu)
    (hraw2 : ∀ v w : E, MemLp (derivTwo v w) 2 weakMu)
    (hpsi : ContDiff ℝ ∞ psi) (hpsic : HasCompactSupport psi)
    (hpsisub : tsupport psi ⊆ chartU I x0) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) ∧
      HasCompactSupport (ChartPush.chartPush I x0 psi) ∧
      HasWeightedChartH2 I weakMu mu0 mu1 mu2 x0
        (fun p ↦ ChartPush.chartPush I x0 psi p * f p) := by
  refine ⟨ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub,
    ChartPush.hasCompactSupport_chartPush_of_chartU I hpsic hpsisub, ?_⟩
  let dg : E → E → ℝ := fun v y ↦
    psi y * derivOne v y + chartRep I x0 f y * fderiv ℝ psi y v
  let d2g : E → E → E → ℝ := fun v w y ↦
    psi y * derivTwo v w y + derivOne v y * fderiv ℝ psi y w +
      derivOne w y * fderiv ℝ psi y v +
        chartRep I x0 f y * fderiv ℝ (fun z ↦ fderiv ℝ psi z v) y w
  refine ⟨dg, d2g, ?_, ?_, ?_, ?_⟩
  · rw [chartRep_chartPush_mul I x0 psi f]
    exact memLp_mul_continuous_compact_of_finite hf0 hpsi.continuous hpsic
  · intro v
    exact (memLp_mul_continuous_compact_of_finite (hf1 v) hpsi.continuous hpsic).add
      (memLp_mul_fderiv_of_contDiff_compact_of_finite hf0_mu1 hpsi hpsic v)
  · intro v w
    have hdpsi : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ psi y v) := by
      simpa using (hpsi.fderiv_right (by simp)).clm_apply contDiff_const
    have hdpsic : HasCompactSupport (fun y ↦ fderiv ℝ psi y v) := by
      simpa using hpsic.fderiv_apply ℝ v
    exact (((memLp_mul_continuous_compact_of_finite (hf2 v w) hpsi.continuous hpsic).add
      (memLp_mul_fderiv_of_contDiff_compact_of_finite (hf1_mu2 v) hpsi hpsic w)).add
      (memLp_mul_fderiv_of_contDiff_compact_of_finite (hf1_mu2 w) hpsi hpsic v)).add
      (memLp_mul_fderiv_of_contDiff_compact_of_finite hf0_mu2 hdpsi hdpsic w)
  · intro v w
    rw [chartRep_chartPush_mul I x0 psi f]
    simpa only [dg, d2g] using hasWeakSecondLineDerivAt_mul_smooth_of_compact
      (hweak v w).1 (hweak v w).2 (hweak w v).1 hraw0 (hraw1 v) (hraw1 w) (hraw2 v w)
        hpsi hpsic

set_option linter.unusedSectionVars false in
/-- A fixed-chart weak `H²` reading is stable under a smooth compactly supported cutoff that is
extended by zero from that same chart.  The support inclusion is explicit because it guarantees
that `chartPush psi` is a globally smooth, compactly supported manifold function; the analytic
conclusion itself remains only the unweighted Haar-measure predicate in the one chart `x0`.

No chart transition, Riemannian-volume comparison, weight, or global manifold `W^(2,2)` statement
is part of this theorem. -/
theorem HasChartH2.mul_chartPush_cutoff [T2Space M]
    {mu : Measure E} [mu.IsAddHaarMeasure] {x0 : M} {f : M → ℝ} {psi : E → ℝ}
    (hf : HasChartH2 I mu x0 f) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) ∧
      HasCompactSupport (ChartPush.chartPush I x0 psi) ∧
      HasChartH2 I mu x0 (fun p ↦ ChartPush.chartPush I x0 psi p * f p) := by
  refine ⟨ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub,
    ChartPush.hasCompactSupport_chartPush_of_chartU I hpsic hpsisub, ?_⟩
  rcases hf with ⟨df1, d2f, hf0, hf1, hf2, hfweak⟩
  let dg : E → E → ℝ := fun v y ↦
    psi y * df1 v y + chartRep I x0 f y * fderiv ℝ psi y v
  let d2g : E → E → E → ℝ := fun v w y ↦
    psi y * d2f v w y + df1 v y * fderiv ℝ psi y w +
      df1 w y * fderiv ℝ psi y v +
        chartRep I x0 f y * fderiv ℝ (fun z ↦ fderiv ℝ psi z v) y w
  refine ⟨dg, d2g, ?_, ?_, ?_, ?_⟩
  · rw [chartRep_chartPush_mul I x0 psi f]
    exact memLp_mul_continuous_compact hf0 hpsi.continuous hpsic
  · intro v
    exact (memLp_mul_continuous_compact (hf1 v) hpsi.continuous hpsic).add
      (memLp_mul_fderiv_of_contDiff_compact hf0 hpsi hpsic v)
  · intro v w
    have hdpsi : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ psi y v) := by
      simpa using (hpsi.fderiv_right (by simp)).clm_apply contDiff_const
    have hdpsic : HasCompactSupport (fun y ↦ fderiv ℝ psi y v) := by
      simpa using hpsic.fderiv_apply ℝ v
    exact (((memLp_mul_continuous_compact (hf2 v w) hpsi.continuous hpsic).add
      (memLp_mul_fderiv_of_contDiff_compact (hf1 v) hpsi hpsic w)).add
      (memLp_mul_fderiv_of_contDiff_compact (hf1 w) hpsi hpsic v)).add
      (memLp_mul_fderiv_of_contDiff_compact hf0 hdpsi hdpsic w)
  · intro v w
    rw [chartRep_chartPush_mul I x0 psi f]
    simpa only [dg, d2g] using hasWeakSecondLineDerivAt_mul_smooth_of_compact
      (hfweak v w).1 (hfweak v w).2 (hfweak w v).1 hf0 (hf1 v) (hf1 w) (hf2 v w)
        hpsi hpsic

set_option linter.unusedSectionVars false in
/-- A canonical weighted chart witness can be cut off to a global raw-Haar chart `H²` witness
when the cutoff is supported in the same compact chart piece.  The three weighted slots are
first converted only on that support; the cutoff product then globalizes the raw `L²` products
by their vanishing off the support.  Thus this is a one-chart source-localization bridge, not a
global weighted `W^(2,2)` result or an overlap-transport theorem. -/
theorem HasWeightedChartH2.mul_chartPush_cutoff_toHasChartH2_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (delta : ℝ) (x0 : M) {f : M → ℝ} {psi : E → ℝ}
    (H : HasWeightedChartH2 I mu
      (ChartTransport.chartWeightedMeasure I mu b x0 rho (2 * delta))
      (ChartTransport.chartWeightedMeasure I mu b x0 rho (2 * delta + 2))
      (ChartTransport.chartWeightedMeasure I mu b x0 rho (2 * delta + 4)) x0 f)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (hpsi : ContDiff ℝ ∞ psi) (hpsic : HasCompactSupport psi)
    (hpsisub : tsupport psi ⊆ chartU I x0) :
    HasChartH2 I mu x0 (fun p ↦ ChartPush.chartPush I x0 psi p * f p) := by
  let K : Set E := tsupport psi
  have hpsiK : tsupport psi ⊆ K := by rfl
  rcases H with ⟨df1, d2f, hf0, hf1, hf2, hweak⟩
  have HK : IsCompact K := hpsic
  have Hrestrict : HasWeightedChartH2 I mu
      ((ChartTransport.chartWeightedMeasure I mu b x0 rho (2 * delta)).restrict K)
      ((ChartTransport.chartWeightedMeasure I mu b x0 rho (2 * delta + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I mu b x0 rho (2 * delta + 4)).restrict K) x0 f :=
    ⟨df1, d2f, hf0.restrict K, fun v ↦ (hf1 v).restrict K,
      fun v w ↦ (hf2 v w).restrict K, hweak⟩
  rcases HasWeightedChartH2.memLp_restrict_of_chartWeightedMeasure I mu b rho delta x0 HK
      hpsisub hrho hrhop Hrestrict with ⟨df1, d2f, hfK, hf1K, hf2K, hweak⟩
  let dg : E → E → ℝ := fun v y ↦
    psi y * df1 v y + chartRep I x0 f y * fderiv ℝ psi y v
  let d2g : E → E → E → ℝ := fun v w y ↦
    psi y * d2f v w y + df1 v y * fderiv ℝ psi y w +
      df1 w y * fderiv ℝ psi y v +
        chartRep I x0 f y * fderiv ℝ (fun z ↦ fderiv ℝ psi z v) y w
  refine ⟨dg, d2g, ?_, ?_, ?_, ?_⟩
  · rw [chartRep_chartPush_mul I x0 psi f]
    exact memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset hfK HK
      hpsi.continuous hpsiK
  · intro v
    have hdpsiV : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ psi y v) := by
      simpa using (hpsi.fderiv_right (by simp)).clm_apply contDiff_const
    have hdpsiVsub : tsupport (fun y ↦ fderiv ℝ psi y v) ⊆ K :=
      (EuclideanClosable.tsupport_fderiv_apply_subset v).trans hpsiK
    change MemLp ((fun y ↦ psi y * df1 v y) +
      fun y ↦ chartRep I x0 f y * fderiv ℝ psi y v) 2 mu
    simpa only [mul_comm] using
      (memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset (hf1K v) HK
        hpsi.continuous hpsiK).add
        (memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset hfK HK
          hdpsiV.continuous hdpsiVsub)
  · intro v w
    have hdpsiV : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ psi y v) := by
      simpa using (hpsi.fderiv_right (by simp)).clm_apply contDiff_const
    have hdpsiVsub : tsupport (fun y ↦ fderiv ℝ psi y v) ⊆ K :=
      (EuclideanClosable.tsupport_fderiv_apply_subset v).trans hpsiK
    have hpsiW : Continuous (fun y ↦ fderiv ℝ psi y w) :=
      (hpsi.continuous_fderiv (by simp)).clm_apply continuous_const
    have hpsiWsub : tsupport (fun y ↦ fderiv ℝ psi y w) ⊆ K :=
      (EuclideanClosable.tsupport_fderiv_apply_subset w).trans hpsiK
    have hddpsiV : Continuous (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ psi z v) y w) := by
      simpa using (hdpsiV.continuous_fderiv (by simp)).clm_apply continuous_const
    have hddpsiVsub : tsupport (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ psi z v) y w) ⊆ K :=
      ((EuclideanClosable.tsupport_fderiv_apply_subset (φ := fun z ↦ fderiv ℝ psi z v) w).trans
        hdpsiVsub)
    change MemLp ((((fun y ↦ psi y * d2f v w y) +
      fun y ↦ df1 v y * fderiv ℝ psi y w) +
      fun y ↦ df1 w y * fderiv ℝ psi y v) +
        (fun y ↦ chartRep I x0 f y * fderiv ℝ (fun z ↦ fderiv ℝ psi z v) y w)) 2 mu
    simpa only [mul_comm] using
      (((memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset (hf2K v w) HK
        hpsi.continuous hpsiK).add
        (memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset (hf1K v) HK hpsiW hpsiWsub)).add
        (memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset (hf1K w) HK
          hdpsiV.continuous hdpsiVsub)).add
        (memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset hfK HK hddpsiV hddpsiVsub)
  · intro v w
    rw [chartRep_chartPush_mul I x0 psi f]
    simpa only [dg, d2g] using
      hasWeakSecondLineDerivAt_mul_smooth_of_memLp_restrict_of_tsupport_subset
        (hweak v w).1 (hweak v w).2 (hweak w v).1 hfK (hf1K v) (hf1K w) (hf2K v w)
        HK hpsi hpsiK

/-- A compactly supported smooth chart cutoff can be prepared directly for any subsequent local
weak calculation: its product has a global one-chart `H²` witness, hence explicit compact-local
second weak identities and all three raw-Haar `L²` slots on every compact test piece in `U`.
This is a composition of the proved same-chart cutoff rule with restriction; it does not compare
the source and target charts of an overlap. -/
theorem HasChartH2.mul_chartPush_cutoff_toWeakSecondOnLocallyL2 [T2Space M]
    {mu : Measure E} [mu.IsAddHaarMeasure] {x0 : M} {f : M → ℝ} {psi : E → ℝ}
    (hf : HasChartH2 I mu x0 f) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0) (U : Set E) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) ∧
      HasCompactSupport (ChartPush.chartPush I x0 psi) ∧
      ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
        ∀ v w : E, HasWeakSecondLineDerivAtOnLocallyL2 mu
          (chartRep I x0 (fun p ↦ ChartPush.chartPush I x0 psi p * f p))
          (derivOne v) (derivTwo v w) v w U := by
  rcases HasChartH2.mul_chartPush_cutoff I hf hpsi hpsic hpsisub with
    ⟨hsmooth, hsupp, Hprod⟩
  rcases HasChartH2.toWeakSecondOnLocallyL2 I Hprod U with ⟨derivOne, derivTwo, hlocal⟩
  exact ⟨hsmooth, hsupp, derivOne, derivTwo, hlocal⟩

/-- A compactly supported smooth cutoff of a source-chart `H²` reading can be transported to an
actual compact target-chart weighted `H²` witness on an honest interior overlap.  The cutoff
first makes all source witnesses globally raw-Haar `L²`, which is exactly what the proved
source-to-target construction needs; the target witnesses are then assembled from the finite
basis by the existing `Basis.repr` argument.  Thus this is a usable compact-piece transport
bridge, but it neither identifies two uncut chart readings nor glues the resulting witnesses
across a cover. -/
theorem HasChartH2.mul_chartPush_cutoff_toWeightedChartH2On_of_source
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Module.Basis ι ℝ E) (x x' : M) {f : M → ℝ} {psi : E → ℝ}
    (H : HasChartH2 I μ x' f) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x')
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t0 t1 t2 : ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x' psi) ∧
      HasCompactSupport (ChartPush.chartPush I x' psi) ∧
      HasWeightedChartH2On I
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t0).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t1).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t2).restrict K)
        x (fun p ↦ ChartPush.chartPush I x' psi p * f p) K := by
  rcases HasChartH2.mul_chartPush_cutoff I H hpsi hpsic hpsisub with
    ⟨hsmooth, hsupp, Hprod⟩
  rcases Hprod with ⟨derivOne, derivTwo, hf, hg, hh, hweak⟩
  refine ⟨hsmooth, hsupp, ?_⟩
  exact hasWeightedChartH2On_of_source I μ b x x'
    (fun p ↦ ChartPush.chartPush I x' psi p * f p)
    (fun i j ↦ hweak (b i) (b j)) hf (fun i ↦ hg (b i))
    (fun i j ↦ hh (b i) (b j)) hrho hrhop t0 t1 t2 hK hKoverlap hKint

/-- Every compact interior target-overlap piece admits a source-chart cutoff that is one on its
inverse image and whose localized source `H²` witness transports to a target compact weighted
`H²` witness.  The returned target chart readings agree pointwise on the displayed piece, but
this is deliberately not an equality of first or second weak representatives and gives no
cover-gluing theorem. -/
theorem HasChartH2.exists_chartPush_cutoff_toWeightedChartH2On_of_source
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Module.Basis ι ℝ E) (x x' : M) {f : M → ℝ}
    (H : HasChartH2 I μ x' f) {rho : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t0 t1 t2 : ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ psi : E → ℝ, ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi ∧
      HasCompactSupport psi ∧
      tsupport psi ⊆ interior ((extChartAt I x').symm.trans (extChartAt I x)).source ∩
        interior (range I) ∧
      (∀ z ∈ K, psi (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 1 ∧
        fderiv ℝ psi (((extChartAt I x').symm.trans (extChartAt I x)).symm z) = 0) ∧
      (∀ z ∈ K, chartRep I x (fun p ↦ ChartPush.chartPush I x' psi p * f p) z =
        chartRep I x f z) ∧
      HasWeightedChartH2On I
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t0).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t1).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x rho t2).restrict K)
        x (fun p ↦ ChartPush.chartPush I x' psi p * f p) K := by
  rcases exists_contDiff_cutoff_one_on_compact_inverse_image_ext_coord_change_interiorRange
      x x' hK hKoverlap hKint with ⟨psi, hpsi, hpsic, hpsisupp, -, hpsiK⟩
  have hpsisub : tsupport psi ⊆ chartU I x' := by
    intro y hy
    have hysource : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source :=
      interior_subset (hpsisupp hy).1
    have hytarget : y ∈ (extChartAt I x').target := by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hysource
      exact hysource.1
    exact ⟨hytarget, (hpsisupp hy).2⟩
  have Htarget := HasChartH2.mul_chartPush_cutoff_toWeightedChartH2On_of_source
    I μ b x x' H hpsi hpsic hpsisub hrho hrhop t0 t1 t2 hK hKoverlap hKint
  refine ⟨psi, hpsi, hpsic, hpsisupp, hpsiK, ?_, Htarget.2.2⟩
  intro z hz
  calc
    chartRep I x (fun p ↦ ChartPush.chartPush I x' psi p * f p) z =
        chartRep I x' (fun p ↦ ChartPush.chartPush I x' psi p * f p)
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z) :=
      chartRep_ext_coord_change_symm_eq I x x' _ ⟨hKoverlap hz, hKint hz⟩
    _ = psi (((extChartAt I x').symm.trans (extChartAt I x)).symm z) *
        chartRep I x' f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) := by
      rw [chartRep_chartPush_mul I x' psi f]
    _ = chartRep I x' f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) := by
      rw [(hpsiK z hz).1, one_mul]
    _ = chartRep I x f z := (chartRep_ext_coord_change_symm_eq I x x' f
      ⟨hKoverlap hz, hKint hz⟩).symm

/-- A global raw-Haar source-chart `H²` witness yields an actual compact target-chart weighted
`H²` witness for the original manifold function on every honest interior overlap piece.  The
proof first localizes the source reading, transports that compact witness, and then replaces only
the zeroth target representative using its proved pointwise equality on `K`; the first and
second weak representatives remain exactly the localized transported ones.  Consequently this
is compact-local chart invariance under the displayed global source hypothesis, not a converse,
an arbitrary-local-witness theorem, or a cover-gluing result. -/
theorem HasChartH2.hasWeightedChartH2On_of_source
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Module.Basis ι ℝ E) (x x' : M) {f : M → ℝ}
    (H : HasChartH2 I μ x' f) {rho : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t0 t1 t2 : ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    HasWeightedChartH2On I
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t0).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t1).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t2).restrict K) x f K := by
  rcases HasChartH2.exists_chartPush_cutoff_toWeightedChartH2On_of_source
      I μ b x x' H hrho hrhop t0 t1 t2 hK hKoverlap hKint with
    ⟨psi, -, -, -, -, hEq, Htarget⟩
  exact HasWeightedChartH2On.congr_chartRep_on_restrict I Htarget hK.measurableSet hEq

set_option linter.unusedSectionVars false in
/-- A global canonical three-slot weighted witness in a source chart gives an exact weighted
compact-local target witness on every honest interior overlap.  The source is first multiplied
by a cutoff that is one on the inverse compact piece; only that product is converted to global
raw-Haar `HasChartH2`, and the established raw-source overlap theorem is then used.  This is a
one-way compact localization theorem, not a global weighted Sobolev construction, atlas gluing,
or a claim about the Levi-Civita Hessian. -/
theorem HasWeightedChartH2.hasWeightedChartH2On_of_source_chartWeightedMeasure
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (delta : ℝ) (x x' : M) {f : M → ℝ}
    (H : HasWeightedChartH2 I mu
      (ChartTransport.chartWeightedMeasure I mu b x' rho (2 * delta))
      (ChartTransport.chartWeightedMeasure I mu b x' rho (2 * delta + 2))
      (ChartTransport.chartWeightedMeasure I mu b x' rho (2 * delta + 4)) x' f)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    HasWeightedChartH2On I
      (mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      ((ChartTransport.chartWeightedMeasure I mu b x rho (2 * delta)).restrict K)
      ((ChartTransport.chartWeightedMeasure I mu b x rho (2 * delta + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I mu b x rho (2 * delta + 4)).restrict K) x f K := by
  rcases exists_contDiff_cutoff_one_on_compact_inverse_image_ext_coord_change_interiorRange
      x x' hK hKoverlap hKint with ⟨psi, hpsi, hpsic, hpsisupp, -, hpsiK⟩
  have hpsisub : tsupport psi ⊆ chartU I x' := by
    intro y hy
    have hysource : y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source :=
      interior_subset (hpsisupp hy).1
    have hytarget : y ∈ (extChartAt I x').target := by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hysource
      exact hysource.1
    exact ⟨hytarget, (hpsisupp hy).2⟩
  have Hraw := HasWeightedChartH2.mul_chartPush_cutoff_toHasChartH2_chartWeightedMeasure
    I mu b rho delta x' H hrho hrhop hpsi hpsic hpsisub
  have Htarget := HasChartH2.hasWeightedChartH2On_of_source I mu b x x' Hraw hrho hrhop
    (2 * delta) (2 * delta + 2) (2 * delta + 4) hK hKoverlap hKint
  apply HasWeightedChartH2On.congr_chartRep_on_restrict I Htarget hK.measurableSet
  intro z hz
  calc
    chartRep I x (fun p ↦ ChartPush.chartPush I x' psi p * f p) z =
        chartRep I x' (fun p ↦ ChartPush.chartPush I x' psi p * f p)
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z) :=
      chartRep_ext_coord_change_symm_eq I x x' _ ⟨hKoverlap hz, hKint hz⟩
    _ = psi (((extChartAt I x').symm.trans (extChartAt I x)).symm z) *
        chartRep I x' f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) := by
      rw [chartRep_chartPush_mul I x' psi f]
    _ = chartRep I x' f (((extChartAt I x').symm.trans (extChartAt I x)).symm z) := by
      rw [(hpsiK z hz).1, one_mul]
    _ = chartRep I x f z := (chartRep_ext_coord_change_symm_eq I x x' f
      ⟨hKoverlap hz, hKint hz⟩).symm

set_option linter.unusedSectionVars false in
/-- The canonical weighted source-to-target compact bridge is uniform over all compact pieces of
the honest interior overlap domain.  This packages those individually verified local witnesses;
it does not supply compatible representatives on distinct charts, a global finite norm, or a
completed weighted `W^(2,2)` space. -/
theorem HasWeightedChartH2.hasWeightedChartH2OnDomain_of_source_chartWeightedMeasure
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (delta : ℝ) (x x' : M) {f : M → ℝ}
    (H : HasWeightedChartH2 I mu
      (ChartTransport.chartWeightedMeasure I mu b x' rho (2 * delta))
      (ChartTransport.chartWeightedMeasure I mu b x' rho (2 * delta + 2))
      (ChartTransport.chartWeightedMeasure I mu b x' rho (2 * delta + 4)) x' f)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    HasWeightedChartH2OnDomain I
      (mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (ChartTransport.chartWeightedMeasure I mu b x rho (2 * delta))
      (ChartTransport.chartWeightedMeasure I mu b x rho (2 * delta + 2))
      (ChartTransport.chartWeightedMeasure I mu b x rho (2 * delta + 4)) x f
      (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)) := by
  intro K hK hKU
  exact HasWeightedChartH2.hasWeightedChartH2On_of_source_chartWeightedMeasure
    I mu b rho delta x x' H hrho hrhop hK (fun z hz ↦ (hKU hz).1) (fun z hz ↦ (hKU hz).2)

/-- A global raw-Haar source-chart `H²` witness gives the domain-level exact weighted local
carrier on the whole honest interior target overlap.  This merely packages the already proved
compact-piece transport uniformly over compact subsets of that domain.  It supplies neither a
global norm, an atlas-wide gluing theorem, nor a paper `W^(2,2)` space. -/
theorem HasChartH2.hasWeightedChartH2OnDomain_of_source
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Module.Basis ι ℝ E) (x x' : M) {f : M → ℝ}
    (H : HasChartH2 I μ x' f) {rho : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (t0 t1 t2 : ℝ) :
    HasWeightedChartH2OnDomain I
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (ChartTransport.chartWeightedMeasure I μ b x rho t0)
      (ChartTransport.chartWeightedMeasure I μ b x rho t1)
      (ChartTransport.chartWeightedMeasure I μ b x rho t2) x f
      (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)) := by
  intro K hK hKU
  exact HasChartH2.hasWeightedChartH2On_of_source I μ b x x' H hrho hrhop t0 t1 t2 hK
    (fun z hz ↦ (hKU hz).1) (fun z hz ↦ (hKU hz).2)

/-- A global canonical three-slot witness in one chart determines its honest domain-local
counterpart.  On each compact test piece the three global weighted `L²` bounds are first
restricted, and the raw-Haar weak identities are then localized by the already proved
compact-chart theorem.  This does not compare two chart centers, choose compatible derivative
representatives, or construct a global weighted norm. -/
theorem HasWeightedChartH2.hasWeightedChartH2OnDomain_chartWeightedMeasure
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {h : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (H : HasWeightedChartH2 I μ
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)) x0 h) :
    HasWeightedChartH2OnDomain I μ
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)) x0 h (chartU I x0) := by
  intro K hK hKU
  rcases H with ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
  let HK : HasWeightedChartH2 I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K) x0 h :=
    ⟨derivOne, derivTwo, h0.restrict K, fun v ↦ (h1 v).restrict K,
      fun v w ↦ (h2 v w).restrict K, hweak⟩
  simpa only [Measure.restrict_restrict_of_subset (subset_rfl : K ⊆ K)] using
    (HasWeightedChartH2.toWeightedChartH2On_of_subset_chartWeightedMeasure
      I μ b rho δ x0 hK hKU (subset_rfl : K ⊆ K) hrho hrhop HK)

set_option linter.unusedSectionVars false in
/-- A source and an independently supplied target global canonical weighted witness determine
compact overlap representatives that agree almost everywhere on `interior K`.  The source
witness is transported through the honest nonlinear overlap, while the target witness is only
localized and then read over the same restricted raw measure.  This compares actual extracted
representatives of the two records, but does not identify their formulas pointwise, construct a
cocycle for three charts, or glue an atlas-wide `W^(2,2)` carrier. -/
theorem HasWeightedChartH2.exists_overlap_representatives_agree_on_interior_of_source
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (delta : ℝ) (x x' : M) {f : M → ℝ}
    (Hsource : HasWeightedChartH2 I μ
      (ChartTransport.chartWeightedMeasure I μ b x' rho (2 * delta))
      (ChartTransport.chartWeightedMeasure I μ b x' rho (2 * delta + 2))
      (ChartTransport.chartWeightedMeasure I μ b x' rho (2 * delta + 4)) x' f)
    (Htarget : HasWeightedChartH2 I μ
      (ChartTransport.chartWeightedMeasure I μ b x rho (2 * delta))
      (ChartTransport.chartWeightedMeasure I μ b x rho (2 * delta + 2))
      (ChartTransport.chartWeightedMeasure I μ b x rho (2 * delta + 4)) x f)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ (derivOneTarget : E → E → ℝ) (derivTwoTarget : E → E → E → ℝ)
      (derivOneSource : E → E → ℝ) (derivTwoSource : E → E → E → ℝ),
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x f)
        (derivOneTarget v) (derivTwoTarget v w) v w K) ∧
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target) (chartRep I x f)
        (derivOneSource v) (derivTwoSource v w) v w K) ∧
      ∀ v w,
        (∀ᵐ z ∂(μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
          z ∈ interior K → derivOneTarget v z = derivOneSource v z) ∧
        (∀ᵐ z ∂(μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
          z ∈ interior K → derivTwoTarget v w z = derivTwoSource v w z) := by
  have hKtarget : K ⊆ (extChartAt I x).target := by
    intro z hz
    have hz' := hKoverlap hz
    rw [PartialEquiv.trans_target] at hz'
    exact hz'.1
  have hKchart : K ⊆ chartU I x := fun z hz ↦ ⟨hKtarget hz, hKint hz⟩
  have HtargetOn := HasWeightedChartH2.hasWeightedChartH2OnDomain_chartWeightedMeasure
    I μ b rho delta x hrho hrhop Htarget hK hKchart
  have HsourceOn := HasWeightedChartH2.hasWeightedChartH2On_of_source_chartWeightedMeasure
    I μ b rho delta x x' Hsource hrho hrhop hK hKoverlap hKint
  exact HasWeightedChartH2On.exists_weak_representatives_agree_on_interior_restrict_measure
    I HtargetOn HsourceOn
    (measurableSet_ext_coord_change_target (I := I) x x') hKoverlap

set_option linter.unusedSectionVars false in
/-- Two honest nonlinear source-to-target overlap transports with the same target chart produce a
finite three-chart compatibility statement on the triple overlap.  The two target readings are
compared by weak uniqueness under raw Haar measure; each source reading is compared with its
target on its own overlap and the two source readings are compared after restriction to the
intersection.  The conclusion is only a.e. equality on `interior K`, with no chosen global
representative, transition cocycle formula, or atlas-wide `W^(2,2)` carrier. -/
theorem HasWeightedChartH2.exists_three_overlap_representatives_agree_on_interior
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (delta : ℝ) (x y z : M) {f : M → ℝ}
    (HsourceY : HasWeightedChartH2 I μ
      (ChartTransport.chartWeightedMeasure I μ b y rho (2 * delta))
      (ChartTransport.chartWeightedMeasure I μ b y rho (2 * delta + 2))
      (ChartTransport.chartWeightedMeasure I μ b y rho (2 * delta + 4)) y f)
    (HsourceZ : HasWeightedChartH2 I μ
      (ChartTransport.chartWeightedMeasure I μ b z rho (2 * delta))
      (ChartTransport.chartWeightedMeasure I μ b z rho (2 * delta + 2))
      (ChartTransport.chartWeightedMeasure I μ b z rho (2 * delta + 4)) z f)
    (Htarget : HasWeightedChartH2 I μ
      (ChartTransport.chartWeightedMeasure I μ b x rho (2 * delta))
      (ChartTransport.chartWeightedMeasure I μ b x rho (2 * delta + 2))
      (ChartTransport.chartWeightedMeasure I μ b x rho (2 * delta + 4)) x f)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) {K : Set E} (hK : IsCompact K)
    (hKxy : K ⊆ ((extChartAt I y).symm.trans (extChartAt I x)).target)
    (hKxz : K ⊆ ((extChartAt I z).symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∃ (derivOneTargetY : E → E → ℝ) (derivTwoTargetY : E → E → E → ℝ)
      (derivOneSourceY : E → E → ℝ) (derivTwoSourceY : E → E → E → ℝ)
      (derivOneTargetZ : E → E → ℝ) (derivTwoTargetZ : E → E → E → ℝ)
      (derivOneSourceZ : E → E → ℝ) (derivTwoSourceZ : E → E → E → ℝ),
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x f)
        (derivOneTargetY v) (derivTwoTargetY v w) v w K) ∧
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I y).symm.trans (extChartAt I x)).target)
        (chartRep I x f) (derivOneSourceY v) (derivTwoSourceY v w) v w K) ∧
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x f)
        (derivOneTargetZ v) (derivTwoTargetZ v w) v w K) ∧
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2
        (μ.restrict ((extChartAt I z).symm.trans (extChartAt I x)).target)
        (chartRep I x f) (derivOneSourceZ v) (derivTwoSourceZ v w) v w K) ∧
      ∀ v w,
        (∀ᵐ q ∂(μ.restrict
          (((extChartAt I y).symm.trans (extChartAt I x)).target ∩
            ((extChartAt I z).symm.trans (extChartAt I x)).target)),
          q ∈ interior K → derivOneTargetY v q = derivOneTargetZ v q) ∧
        (∀ᵐ q ∂(μ.restrict
          (((extChartAt I y).symm.trans (extChartAt I x)).target ∩
            ((extChartAt I z).symm.trans (extChartAt I x)).target)),
          q ∈ interior K → derivOneTargetY v q = derivOneSourceY v q) ∧
        (∀ᵐ q ∂(μ.restrict
          (((extChartAt I y).symm.trans (extChartAt I x)).target ∩
            ((extChartAt I z).symm.trans (extChartAt I x)).target)),
          q ∈ interior K → derivOneTargetY v q = derivOneSourceZ v q) ∧
        (∀ᵐ q ∂(μ.restrict
          (((extChartAt I y).symm.trans (extChartAt I x)).target ∩
            ((extChartAt I z).symm.trans (extChartAt I x)).target)),
          q ∈ interior K → derivOneSourceY v q = derivOneSourceZ v q) ∧
        (∀ᵐ q ∂(μ.restrict
          (((extChartAt I y).symm.trans (extChartAt I x)).target ∩
            ((extChartAt I z).symm.trans (extChartAt I x)).target)),
          q ∈ interior K → derivTwoTargetY v w q = derivTwoTargetZ v w q) ∧
        (∀ᵐ q ∂(μ.restrict
          (((extChartAt I y).symm.trans (extChartAt I x)).target ∩
            ((extChartAt I z).symm.trans (extChartAt I x)).target)),
          q ∈ interior K → derivTwoTargetY v w q = derivTwoSourceY v w q) ∧
        (∀ᵐ q ∂(μ.restrict
          (((extChartAt I y).symm.trans (extChartAt I x)).target ∩
            ((extChartAt I z).symm.trans (extChartAt I x)).target)),
          q ∈ interior K → derivTwoTargetY v w q = derivTwoSourceZ v w q) ∧
        (∀ᵐ q ∂(μ.restrict
          (((extChartAt I y).symm.trans (extChartAt I x)).target ∩
            ((extChartAt I z).symm.trans (extChartAt I x)).target)),
          q ∈ interior K → derivTwoSourceY v w q = derivTwoSourceZ v w q) := by
  have hxy := HasWeightedChartH2.exists_overlap_representatives_agree_on_interior_of_source
    I μ b rho delta x y HsourceY Htarget hrho hrhop hK hKxy hKint
  have hxz := HasWeightedChartH2.exists_overlap_representatives_agree_on_interior_of_source
    I μ b rho delta x z HsourceZ Htarget hrho hrhop hK hKxz hKint
  rcases hxy with ⟨derivOneTargetY, derivTwoTargetY, derivOneSourceY, derivTwoSourceY,
    hTargetY, hSourceY, hxyEq⟩
  rcases hxz with ⟨derivOneTargetZ, derivTwoTargetZ, derivOneSourceZ, derivTwoSourceZ,
    hTargetZ, hSourceZ, hxzEq⟩
  let Oxy : Set E := ((extChartAt I y).symm.trans (extChartAt I x)).target
  let Oxz : Set E := ((extChartAt I z).symm.trans (extChartAt I x)).target
  have hKxy' : K ⊆ Oxy := hKxy
  have hKxz' : K ⊆ Oxz := hKxz
  have hKtriple : K ⊆ Oxy ∩ Oxz := fun q hq ↦ ⟨hKxy' hq, hKxz' hq⟩
  have hOxy : MeasurableSet Oxy := measurableSet_ext_coord_change_target (I := I) x y
  have hOxz : MeasurableSet Oxz := measurableSet_ext_coord_change_target (I := I) x z
  have hOtriple : MeasurableSet (Oxy ∩ Oxz) := hOxy.inter hOxz
  refine ⟨derivOneTargetY, derivTwoTargetY, derivOneSourceY, derivTwoSourceY,
    derivOneTargetZ, derivTwoTargetZ, derivOneSourceZ, derivTwoSourceZ,
    hTargetY, hSourceY, hTargetZ, hSourceZ, ?_⟩
  intro v w
  have hTargetEq := (hTargetY v w).unique_on_interior (hTargetZ v w)
  have hSourceY₀ := (hSourceY v w).restrict_measure hOtriple hKtriple
  change HasWeakSecondLineDerivAtOnLocallyL2
    ((μ.restrict Oxy).restrict (Oxy ∩ Oxz)) (chartRep I x f)
    (derivOneSourceY v) (derivTwoSourceY v w) v w K at hSourceY₀
  rw [Measure.restrict_restrict_of_subset inter_subset_left] at hSourceY₀
  have hSourceY' : HasWeakSecondLineDerivAtOnLocallyL2
      (μ.restrict (Oxy ∩ Oxz)) (chartRep I x f)
      (derivOneSourceY v) (derivTwoSourceY v w) v w K := by
    exact hSourceY₀
  have hSourceZ₀ := (hSourceZ v w).restrict_measure hOtriple hKtriple
  change HasWeakSecondLineDerivAtOnLocallyL2
    ((μ.restrict Oxz).restrict (Oxy ∩ Oxz)) (chartRep I x f)
    (derivOneSourceZ v) (derivTwoSourceZ v w) v w K at hSourceZ₀
  rw [Measure.restrict_restrict_of_subset inter_subset_right] at hSourceZ₀
  have hSourceZ' : HasWeakSecondLineDerivAtOnLocallyL2
      (μ.restrict (Oxy ∩ Oxz)) (chartRep I x f)
      (derivOneSourceZ v) (derivTwoSourceZ v w) v w K := by
    exact hSourceZ₀
  have hSourceEq := hSourceY'.unique_on_interior hSourceZ'
  have hTargetOne : ∀ᵐ q ∂(μ.restrict (Oxy ∩ Oxz)), q ∈ interior K →
      derivOneTargetY v q = derivOneTargetZ v q :=
    ae_restrict_of_ae hTargetEq.1
  have hTargetTwo : ∀ᵐ q ∂(μ.restrict (Oxy ∩ Oxz)), q ∈ interior K →
      derivTwoTargetY v w q = derivTwoTargetZ v w q :=
    ae_restrict_of_ae hTargetEq.2
  have hxyOne₀ := (hxyEq v w).1
  change (∀ᵐ q ∂(μ.restrict Oxy), q ∈ interior K →
    derivOneTargetY v q = derivOneSourceY v q) at hxyOne₀
  have hxzOne₀ := (hxzEq v w).1
  change (∀ᵐ q ∂(μ.restrict Oxz), q ∈ interior K →
    derivOneTargetZ v q = derivOneSourceZ v q) at hxzOne₀
  have hxyOne : ∀ᵐ q ∂(μ.restrict (Oxy ∩ Oxz)), q ∈ interior K →
      derivOneTargetY v q = derivOneSourceY v q :=
    ae_restrict_of_ae_restrict_of_subset (μ := μ) (s := Oxy ∩ Oxz) (t := Oxy)
      inter_subset_left hxyOne₀
  have hxzOne : ∀ᵐ q ∂(μ.restrict (Oxy ∩ Oxz)), q ∈ interior K →
      derivOneTargetZ v q = derivOneSourceZ v q :=
    ae_restrict_of_ae_restrict_of_subset (μ := μ) (s := Oxy ∩ Oxz) (t := Oxz)
      inter_subset_right hxzOne₀
  have hxyTwo₀ := (hxyEq v w).2
  change (∀ᵐ q ∂(μ.restrict Oxy), q ∈ interior K →
    derivTwoTargetY v w q = derivTwoSourceY v w q) at hxyTwo₀
  have hxzTwo₀ := (hxzEq v w).2
  change (∀ᵐ q ∂(μ.restrict Oxz), q ∈ interior K →
    derivTwoTargetZ v w q = derivTwoSourceZ v w q) at hxzTwo₀
  have hxyTwo : ∀ᵐ q ∂(μ.restrict (Oxy ∩ Oxz)), q ∈ interior K →
      derivTwoTargetY v w q = derivTwoSourceY v w q :=
    ae_restrict_of_ae_restrict_of_subset (μ := μ) (s := Oxy ∩ Oxz) (t := Oxy)
      inter_subset_left hxyTwo₀
  have hxzTwo : ∀ᵐ q ∂(μ.restrict (Oxy ∩ Oxz)), q ∈ interior K →
      derivTwoTargetZ v w q = derivTwoSourceZ v w q :=
    ae_restrict_of_ae_restrict_of_subset (μ := μ) (s := Oxy ∩ Oxz) (t := Oxz)
      inter_subset_right hxzTwo₀
  have hTargetSourceZOne : ∀ᵐ q ∂(μ.restrict (Oxy ∩ Oxz)), q ∈ interior K →
      derivOneTargetY v q = derivOneSourceZ v q := by
    filter_upwards [hTargetOne, hxzOne] with q hq hq'
    intro hqint
    exact (hq hqint).trans (hq' hqint)
  have hTargetSourceZTwo : ∀ᵐ q ∂(μ.restrict (Oxy ∩ Oxz)), q ∈ interior K →
      derivTwoTargetY v w q = derivTwoSourceZ v w q := by
    filter_upwards [hTargetTwo, hxzTwo] with q hq hq'
    intro hqint
    exact (hq hqint).trans (hq' hqint)
  refine ⟨hTargetOne, hxyOne, hTargetSourceZOne, hSourceEq.1,
    hTargetTwo, hxyTwo, hTargetSourceZTwo, hSourceEq.2⟩

/-- A globally `C²` scalar field has the exact canonical weighted weak chart `H²` witness on
every compact piece of every honest chart.  The proof inserts a smooth chart cutoff equal to one
on the displayed compact piece, proves the three slots for the compactly supported product, and
then transfers only the zeroth chart reading back to the original field on that piece.  The
derivative witnesses remain local to that chart and compact piece; this is neither an overlap
compatibility statement nor a finite global norm assertion. -/
theorem hasWeightedChartH2On_of_contMDiff_chartWeightedMeasure
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    HasWeightedChartH2On I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 h K := by
  rcases exists_contDiff_cutoff_one_on_compact_subset_open hK (isOpen_chartU' I x0) hKsub with
    ⟨psi, hpsi, hpsic, hpsisub, -, hpsiK⟩
  let g : M → ℝ := fun p ↦ ChartPush.chartPush I x0 psi p * h p
  have hpush : ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) :=
    ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub
  have hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g := by
    exact hpush.mul hh
  have hzero : ∀ p, p ∉ (extChartAt I x0).symm '' tsupport psi → g p = 0 := by
    intro p hp
    change ChartPush.chartPush I x0 psi p * h p = 0
    rw [ChartPush.chartPush_eq_zero_of_notMem_chartSupp I x0 hp, zero_mul]
  have Hglobal := hasWeightedChartH2_of_contDiff_chartWeightedMeasure I μ μ b rho δ x0
    hpsic hpsisub hg hzero hrho hrhop
  have hKsupport : K ⊆ tsupport psi := by
    intro y hy
    apply subset_tsupport psi
    change psi y ≠ 0
    rw [hpsiK y hy]
    norm_num
  have Hlocal : HasWeightedChartH2On I μ
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
      x0 g K :=
    HasWeightedChartH2.toWeightedChartH2On_of_subset_chartWeightedMeasure
      I μ b rho δ x0 hpsic hpsisub hKsupport hrho hrhop Hglobal
  exact HasWeightedChartH2On.congr_chartRep_on_restrict I Hlocal hK.measurableSet
    (fun y hy ↦ by
      change chartRep I x0 (fun p ↦ ChartPush.chartPush I x0 psi p * h p) y =
        chartRep I x0 h y
      rw [chartRep_chartPush_mul I x0 psi h]
      change psi y * chartRep I x0 h y = chartRep I x0 h y
      rw [hpsiK y hy, one_mul])

/-- The common-carrier predicate obtained by requiring the exact compact-local weighted chart
`H²` condition in every chart center.  It keeps one manifold function but permits independent
weak representatives in different charts.  Accordingly this is an atlas-indexed local carrier,
not a proof of overlap compatibility, a finite global three-slot norm, a completion, or the
paper's `W^(2,2)_δ`. -/
def HasWeightedAtlasLocalH2 [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (h : M → ℝ) : Prop :=
  ∀ x0 : M, HasWeightedChartH2OnDomain I μ
    (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ))
    (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2))
    (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)) x0 h (chartU I x0)

set_option linter.unusedSectionVars false in
/-- An atlas-local weighted witness exposes its honest Euclidean weak-second data on every
compact piece of every displayed chart.  The derivative representatives are the ones stored by
that chart-and-compact witness; no equality between representatives from different charts is
asserted, and no manifold weak derivative or global `W^(2,2)` object is constructed. -/
theorem HasWeightedAtlasLocalH2.toWeakSecondOnLocallyL2
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ)
    {h : M → ℝ} (H : HasWeightedAtlasLocalH2 I μ b rho δ h)
    (x0 : M) {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ chartU I x0) :
    ∃ derivOne : E → E → ℝ, ∃ derivTwo : E → E → E → ℝ,
      ∀ v w : E, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x0 h)
        (derivOne v) (derivTwo v w) v w K := by
  rcases H x0 hK hKsub with ⟨derivOne, derivTwo, _, _, _, hweak⟩
  exact ⟨derivOne, derivTwo, hweak⟩

set_option linter.unusedSectionVars false in
/-- A family of compact-local weighted chart witnesses yields one fixed local weak-second
representative when the raw-measure slots and the representative compatibility are supplied
explicitly.  The compatibility is stated for every witness stored by the local predicate, so the
conclusion does not depend on an untracked choice of representatives.  This is a genuine local
sheaf prerequisite: it produces `HasWeakSecondLineDerivAtOnLocallyL2` on one chart domain, but it
does not glue different charts, construct a global finite norm, or identify the result with paper
`W^(2,2)`.
-/
theorem HasWeightedChartH2OnDomain.toWeakSecondOnLocallyL2_of_compatible
    {weakMu mu0 mu1 mu2 : Measure E} {x0 : M} {h : M → ℝ} {U : Set E}
    (H : HasWeightedChartH2OnDomain I weakMu mu0 mu1 mu2 x0 h U)
    (D₁ : E → E → ℝ) (D₂ : E → E → E → ℝ)
    (hraw0 : ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ U →
      MemLp (chartRep I x0 h) 2 (weakMu.restrict K))
    (hraw1 : ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ U → ∀ v : E,
      MemLp (D₁ v) 2 (weakMu.restrict K))
    (hraw2 : ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ U → ∀ v w : E,
      MemLp (D₂ v w) 2 (weakMu.restrict K))
    (hcompat : ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ U
      → ∀ {derivOne : E → E → ℝ} {derivTwo : E → E → E → ℝ},
        HasWeightedChartH2On I weakMu (mu0.restrict K) (mu1.restrict K)
          (mu2.restrict K) x0 h K
        → (∀ v, derivOne v =ᵐ[weakMu.restrict K] D₁ v)
          ∧ (∀ v w, derivTwo v w =ᵐ[weakMu.restrict K] D₂ v w)) :
    ∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 weakMu (chartRep I x0 h)
      (D₁ v) (D₂ v w) v w U := by
  intro v w
  refine ⟨?_, ?_⟩
  · change HasWeakLineDerivAtOn weakMu (chartRep I x0 h) (D₁ v) v U ∧
      HasWeakLineDerivAtOn weakMu (D₁ v) (D₂ v w) w U
    have hident : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ U →
        (∫ x, chartRep I x0 h x * fderiv ℝ φ x v ∂weakMu =
            - ∫ x, D₁ v x * φ x ∂weakMu) ∧
          (∫ x, D₁ v x * fderiv ℝ φ x w ∂weakMu =
            - ∫ x, D₂ v w x * φ x ∂weakMu) := by
      intro φ hφ hφc hφU
      have hK : IsCompact (tsupport φ) := hφc.isCompact
      have hlocal := H hK hφU
      rcases hlocal with ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
      have hlocal' : HasWeightedChartH2On I weakMu (mu0.restrict (tsupport φ))
          (mu1.restrict (tsupport φ)) (mu2.restrict (tsupport φ)) x0 h (tsupport φ) :=
        ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
      have hcomp := hcompat hK hφU (derivOne := derivOne) (derivTwo := derivTwo) hlocal'
      rcases hcomp with ⟨hderivOne, hderivTwo⟩
      have hKmeas : MeasurableSet (tsupport φ) := hK.measurableSet
      have hfirst_rhs :
          (∫ x, derivOne v x * φ x ∂weakMu) =
            ∫ x, D₁ v x * φ x ∂weakMu := by
        calc
          (∫ x, derivOne v x * φ x ∂weakMu) =
              ∫ x, derivOne v x * φ x ∂(weakMu.restrict (tsupport φ)) :=
            (WeakDeriv.integral_restrict_eq_integral_of_tsupport_subset hKmeas
              tsupport_mul_subset_right).symm
          _ = ∫ x, D₁ v x * φ x ∂(weakMu.restrict (tsupport φ)) := by
            exact integral_congr_ae ((hderivOne v).mono fun x hx ↦
              congrArg (fun z : ℝ ↦ z * φ x) hx)
          _ = ∫ x, D₁ v x * φ x ∂weakMu :=
            WeakDeriv.integral_restrict_eq_integral_of_tsupport_subset hKmeas
              tsupport_mul_subset_right
      have hsecond_left :
          (∫ x, derivOne v x * fderiv ℝ φ x w ∂weakMu) =
            ∫ x, D₁ v x * fderiv ℝ φ x w ∂weakMu := by
        calc
          (∫ x, derivOne v x * fderiv ℝ φ x w ∂weakMu) =
              ∫ x, derivOne v x * fderiv ℝ φ x w ∂(weakMu.restrict (tsupport φ)) :=
            (WeakDeriv.integral_restrict_eq_integral_of_tsupport_subset hKmeas
              (tsupport_mul_subset_right.trans
                (EuclideanClosable.tsupport_fderiv_apply_subset w))).symm
          _ = ∫ x, D₁ v x * fderiv ℝ φ x w ∂(weakMu.restrict (tsupport φ)) := by
            exact integral_congr_ae ((hderivOne v).mono fun x hx ↦
              congrArg (fun z : ℝ ↦ z * fderiv ℝ φ x w) hx)
          _ = ∫ x, D₁ v x * fderiv ℝ φ x w ∂weakMu :=
            WeakDeriv.integral_restrict_eq_integral_of_tsupport_subset hKmeas
              (tsupport_mul_subset_right.trans
                (EuclideanClosable.tsupport_fderiv_apply_subset w))
      have hsecond_rhs :
          (∫ x, derivTwo v w x * φ x ∂weakMu) =
            ∫ x, D₂ v w x * φ x ∂weakMu := by
        calc
          (∫ x, derivTwo v w x * φ x ∂weakMu) =
              ∫ x, derivTwo v w x * φ x ∂(weakMu.restrict (tsupport φ)) :=
            (WeakDeriv.integral_restrict_eq_integral_of_tsupport_subset hKmeas
              tsupport_mul_subset_right).symm
          _ = ∫ x, D₂ v w x * φ x ∂(weakMu.restrict (tsupport φ)) := by
            exact integral_congr_ae ((hderivTwo v w).mono fun x hx ↦
              congrArg (fun z : ℝ ↦ z * φ x) hx)
          _ = ∫ x, D₂ v w x * φ x ∂weakMu :=
            WeakDeriv.integral_restrict_eq_integral_of_tsupport_subset hKmeas
              tsupport_mul_subset_right
      have hfirst := (hweak v w).1.1 φ hφ hφc (subset_rfl : tsupport φ ⊆ tsupport φ)
      have hsecond := (hweak v w).1.2 φ hφ hφc (subset_rfl : tsupport φ ⊆ tsupport φ)
      rw [hfirst_rhs] at hfirst
      rw [hsecond_left, hsecond_rhs] at hsecond
      exact ⟨hfirst, hsecond⟩
    exact ⟨fun φ hφ hφc hφU ↦ (hident φ hφ hφc hφU).1,
      fun φ hφ hφc hφU ↦ (hident φ hφ hφc hφU).2⟩
  · change ∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp (chartRep I x0 h) 2 (weakMu.restrict K) ∧
        MemLp (D₁ v) 2 (weakMu.restrict K) ∧ MemLp (D₂ v w) 2 (weakMu.restrict K)
    intro K hK hKU
    exact ⟨hraw0 hK hKU, hraw1 hK hKU v, hraw2 hK hKU v w⟩

set_option linter.unusedSectionVars false in
/-- The preceding local weak-second bridge consumes raw-Haar representative compatibility.  For
the exact chart-weighted slots, that compatibility may instead be checked in the corresponding
weighted measure: compact positive-density comparison transfers both a.e. equalities to raw
Haar, while the same comparison transfers the three stored weighted `L²` slots.  This is still a
one-chart compact-local result; it does not glue charts or construct the paper `W^(2,2)` space. -/
theorem HasWeightedChartH2OnDomain.toWeakSecondOnLocallyL2_of_chartWeighted_compatible
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {h : M → ℝ} {U : Set E}
    (hU : U ⊆ (extChartAt I x0).target)
    (H : HasWeightedChartH2OnDomain I μ
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)) x0 h U)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (D₁ : E → E → ℝ) (D₂ : E → E → E → ℝ)
    (hcompat : ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ U
      → ∀ {derivOne : E → E → ℝ} {derivTwo : E → E → E → ℝ},
        HasWeightedChartH2On I μ
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
          x0 h K
        → (∀ v, derivOne v =ᵐ[((ChartTransport.chartWeightedMeasure I μ b x0 rho
              (2 * δ + 2)).restrict K)] D₁ v)
          ∧ (∀ v w, derivTwo v w =ᵐ[((ChartTransport.chartWeightedMeasure I μ b x0 rho
              (2 * δ + 4)).restrict K)] D₂ v w)) :
    ∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x0 h)
      (D₁ v) (D₂ v w) v w U := by
  have hraw0 : ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ U →
      MemLp (chartRep I x0 h) 2 (μ.restrict K) := by
    intro K hK hKU
    rcases H hK hKU with ⟨_, _, h0, _, _, _⟩
    exact ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure I μ b x0 hrho hrhop
      (2 * δ) hK (hKU.trans hU) h0
  have hraw1 : ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ U → ∀ v : E,
      MemLp (D₁ v) 2 (μ.restrict K) := by
    intro K hK hKU v
    rcases H hK hKU with ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
    have hlocal : HasWeightedChartH2On I μ
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
        x0 h K := ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
    have hmem : MemLp (derivOne v) 2 (μ.restrict K) :=
        ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure I μ b x0 hrho hrhop
        (2 * δ + 2) hK (hKU.trans hU) (h1 v)
    have haeWeighted := (hcompat hK hKU (derivOne := derivOne) (derivTwo := derivTwo)
      hlocal).1 v
    have haeRaw := ChartTransport.ae_restrict_of_ae_chartWeightedMeasure I μ b x0 hrho hrhop
      (2 * δ + 2) hK (hKU.trans hU) haeWeighted
    exact (MeasureTheory.memLp_congr_ae haeRaw).1 hmem
  have hraw2 : ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ U → ∀ v w : E,
      MemLp (D₂ v w) 2 (μ.restrict K) := by
    intro K hK hKU v w
    rcases H hK hKU with ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
    have hlocal : HasWeightedChartH2On I μ
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
        ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
        x0 h K := ⟨derivOne, derivTwo, h0, h1, h2, hweak⟩
    have hmem : MemLp (derivTwo v w) 2 (μ.restrict K) :=
        ChartTransport.memLp_restrict_of_memLp_chartWeightedMeasure I μ b x0 hrho hrhop
        (2 * δ + 4) hK (hKU.trans hU) (h2 v w)
    have haeWeighted := (hcompat hK hKU (derivOne := derivOne) (derivTwo := derivTwo)
      hlocal).2 v w
    have haeRaw := ChartTransport.ae_restrict_of_ae_chartWeightedMeasure I μ b x0 hrho hrhop
      (2 * δ + 4) hK (hKU.trans hU) haeWeighted
    exact (MeasureTheory.memLp_congr_ae haeRaw).1 hmem
  apply HasWeightedChartH2OnDomain.toWeakSecondOnLocallyL2_of_compatible I H D₁ D₂
    hraw0 hraw1 hraw2
  intro K hK hKU derivOne derivTwo hlocal
  rcases hcompat hK hKU hlocal with ⟨hderivOne, hderivTwo⟩
  refine ⟨?_, ?_⟩
  · intro v
    exact ChartTransport.ae_restrict_of_ae_chartWeightedMeasure I μ b x0 hrho hrhop
      (2 * δ + 2) hK (hKU.trans hU) (hderivOne v)
  · intro v w
    exact ChartTransport.ae_restrict_of_ae_chartWeightedMeasure I μ b x0 hrho hrhop
      (2 * δ + 4) hK (hKU.trans hU) (hderivTwo v w)

set_option linter.unusedSectionVars false in
/-- A chart-weighted representative compatibility hypothesis produces the corresponding
three-slot weighted carrier for the named domain representatives.  The weak identities come from
the preceding raw-Haar bridge, while the first and second weighted `MemLp` slots are transferred
by the displayed almost-everywhere equalities on each compact piece.  This is a one-chart local
consumer: it does not choose representatives across different charts, prove a global finite norm,
or construct the paper `W^(2,2)` space. -/
theorem HasWeightedChartH2OnDomain.toWeightedChartH2OnDomain_of_chartWeighted_compatible
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (x0 : M) {h : M → ℝ} {U : Set E}
    (hU : U ⊆ (extChartAt I x0).target)
    (H : HasWeightedChartH2OnDomain I μ
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)) x0 h U)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (D₁ : E → E → ℝ) (D₂ : E → E → E → ℝ)
    (hcompat : ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ U
      → ∀ {derivOne : E → E → ℝ} {derivTwo : E → E → E → ℝ},
        HasWeightedChartH2On I μ
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
          x0 h K
        → (∀ v, derivOne v =ᵐ[((ChartTransport.chartWeightedMeasure I μ b x0 rho
              (2 * δ + 2)).restrict K)] D₁ v)
          ∧ (∀ v w, derivTwo v w =ᵐ[((ChartTransport.chartWeightedMeasure I μ b x0 rho
              (2 * δ + 4)).restrict K)] D₂ v w)) :
    HasWeightedChartH2OnDomain I
      μ
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)) x0 h U := by
  have hweak : ∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x0 h)
      (D₁ v) (D₂ v w) v w U :=
    HasWeightedChartH2OnDomain.toWeakSecondOnLocallyL2_of_chartWeighted_compatible
      I μ b rho δ x0 hU H hrho hrhop D₁ D₂ hcompat
  intro K hK hKU
  rcases H hK hKU with ⟨derivOne, derivTwo, h0, h1, h2, hlocal⟩
  have hcomp := hcompat hK hKU (derivOne := derivOne) (derivTwo := derivTwo)
    ⟨derivOne, derivTwo, h0, h1, h2, hlocal⟩
  rcases hcomp with ⟨hderivOne, hderivTwo⟩
  refine ⟨D₁, D₂, h0, ?_, ?_, ?_⟩
  · intro v
    exact (MeasureTheory.memLp_congr_ae (hderivOne v)).1 (h1 v)
  · intro v w
    exact (MeasureTheory.memLp_congr_ae (hderivTwo v w)).1 (h2 v w)
  · intro v w
    exact (hweak v w).restrict hKU

set_option linter.unusedSectionVars false in
/-- The one-chart compatible-carrier consumer lifts pointwise over the atlas index.  Each chart
center receives its own named weighted domain carrier, with compatibility checked on every
compact piece in that chart; no equality between representatives from different chart centers is
introduced.  In particular, this remains an atlas-indexed local package rather than a global
finite-norm or completed `W^(2,2)` construction. -/
theorem HasWeightedAtlasLocalH2.toWeightedChartH2OnDomain_of_chartWeighted_compatible
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) {h : M → ℝ}
    (H : HasWeightedAtlasLocalH2 I μ b rho δ h)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (D₁ : ∀ x0 : M, E → E → ℝ)
    (D₂ : ∀ x0 : M, E → E → E → ℝ)
    (hcompat : ∀ x0 : M, ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ chartU I x0
      → ∀ {derivOne : E → E → ℝ} {derivTwo : E → E → E → ℝ},
        HasWeightedChartH2On I μ
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
          x0 h K
        → (∀ v, derivOne v =ᵐ[((ChartTransport.chartWeightedMeasure I μ b x0 rho
              (2 * δ + 2)).restrict K)] (D₁ x0) v)
          ∧ (∀ v w, derivTwo v w =ᵐ[((ChartTransport.chartWeightedMeasure I μ b x0 rho
              (2 * δ + 4)).restrict K)] (D₂ x0) v w)) :
    ∀ x0, HasWeightedChartH2OnDomain I
      μ
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)) x0 h (chartU I x0) := by
  intro x0
  apply HasWeightedChartH2OnDomain.toWeightedChartH2OnDomain_of_chartWeighted_compatible
    I μ b rho δ x0 (chartU_subset_target I x0) (H x0) hrho hrhop (D₁ x0) (D₂ x0)
  intro K hK hKU derivOne derivTwo hlocal
  exact hcompat x0 hK hKU hlocal

set_option linter.unusedSectionVars false in
/-- An atlas-local carrier yields chartwise weak-second witnesses once each chart supplies named
first and ordered-second representatives together with the exact weighted compatibility required
by the one-chart bridge.  The representatives may still depend on the chart center: this theorem
does not assert overlap agreement, select a global representative, or construct paper `W^(2,2)`. -/
theorem HasWeightedAtlasLocalH2.toWeakSecondOnLocallyL2_of_chartWeighted_compatible
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) {h : M → ℝ}
    (H : HasWeightedAtlasLocalH2 I μ b rho δ h)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (D₁ : ∀ x0 : M, E → E → ℝ)
    (D₂ : ∀ x0 : M, E → E → E → ℝ)
    (hcompat : ∀ x0 : M, ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ chartU I x0
      → ∀ {derivOne : E → E → ℝ} {derivTwo : E → E → E → ℝ},
        HasWeightedChartH2On I μ
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ)).restrict K)
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2)).restrict K)
          ((ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)).restrict K)
          x0 h K
        → (∀ v, derivOne v =ᵐ[((ChartTransport.chartWeightedMeasure I μ b x0 rho
              (2 * δ + 2)).restrict K)] (D₁ x0) v)
          ∧ (∀ v w, derivTwo v w =ᵐ[((ChartTransport.chartWeightedMeasure I μ b x0 rho
              (2 * δ + 4)).restrict K)] (D₂ x0) v w)) :
    ∀ x0 v w, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x0 h)
      ((D₁ x0) v) ((D₂ x0) v w) v w (chartU I x0) := by
  intro x0
  apply HasWeightedChartH2OnDomain.toWeakSecondOnLocallyL2_of_chartWeighted_compatible
    I μ b rho δ x0 (chartU_subset_target I x0) (H x0) hrho hrhop (D₁ x0) (D₂ x0)
  intro K hK hKU derivOne derivTwo hlocal
  exact hcompat x0 hK hKU hlocal

set_option linter.unusedSectionVars false in
/-- Local witnesses supplied on nested compact pieces agree on the interior of the smaller piece.
The larger witness is restricted before applying weak uniqueness, so the conclusion is a genuine
presheaf consistency statement under the fixed weak measure.  It makes no boundary assertion and
does not select a global representative, prove a finite global norm, or glue different charts. -/
theorem HasWeightedChartH2OnDomain.exists_nested_weak_representatives_agree_on_interior
    {weakMu mu0 mu1 mu2 : Measure E} [IsFiniteMeasureOnCompacts weakMu]
    {x0 : M} {h : M → ℝ} {U : Set E}
    (H : HasWeightedChartH2OnDomain I weakMu mu0 mu1 mu2 x0 h U)
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hKU : K ⊆ U) (hLU : L ⊆ U) (hKL : K ⊆ L) :
    ∃ derivOneK : E → E → ℝ, ∃ derivTwoK : E → E → E → ℝ,
    ∃ derivOneL : E → E → ℝ, ∃ derivTwoL : E → E → E → ℝ,
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 weakMu (chartRep I x0 h)
        (derivOneK v) (derivTwoK v w) v w K) ∧
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 weakMu (chartRep I x0 h)
        (derivOneL v) (derivTwoL v w) v w L) ∧
      ∀ v w, (∀ᵐ z ∂weakMu, z ∈ interior K → derivOneK v z = derivOneL v z) ∧
        (∀ᵐ z ∂weakMu, z ∈ interior K → derivTwoK v w z = derivTwoL v w z) := by
  rcases H hK hKU with ⟨derivOneK, derivTwoK, _, _, _, hweakK⟩
  rcases H hL hLU with ⟨derivOneL, derivTwoL, _, _, _, hweakL⟩
  refine ⟨derivOneK, derivTwoK, derivOneL, derivTwoL, hweakK, hweakL, ?_⟩
  intro v w
  exact (hweakK v w).unique_on_interior ((hweakL v w).restrict hKL)

/-- Atlas-indexed domain-local weighted chart witnesses form a real submodule.  The proof is
pointwise in the chart center and therefore does not introduce a transition or gluing claim. -/
def weightedAtlasLocalH2Submodule [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ) : Submodule ℝ (M → ℝ) where
  carrier := {h | HasWeightedAtlasLocalH2 I μ b rho δ h}
  zero_mem' := by
    intro x0 K _ _
    exact HasWeightedChartH2On.zero I
  add_mem' := by
    intro f g hf hg x0 K hK hKU
    exact HasWeightedChartH2On.add I (hf x0 hK hKU) (hg x0 hK hKU)
  smul_mem' := by
    intro c f hf x0 K hK hKU
    exact HasWeightedChartH2On.smul I c (hf x0 hK hKU)

/-- Globally `C²` scalar fields belong to the atlas-indexed local carrier.  This is a
non-vacuous local regularity inclusion: for each chart and compact test piece the preceding
cutoff theorem produces a witness.  It still says nothing about a global weighted norm,
completion, or a Levi--Civita Hessian. -/
theorem hasWeightedAtlasLocalH2_of_contMDiff
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    HasWeightedAtlasLocalH2 I μ b rho δ h := by
  intro x0 K hK hKU
  exact hasWeightedChartH2On_of_contMDiff_chartWeightedMeasure
    I μ b rho δ x0 hK hKU hh hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A compact smooth chart push with explicitly localized model support simultaneously belongs
to the atlas-local weak `H²` carrier and to the invariant supplied-connection Hilbert--Schmidt
pre-carrier.  Both components are produced from the same proved `C²` manifold scalar.  This does
not identify the independent weak chart representatives with the strong Hessian, glue overlaps,
or construct the paper's Levi--Civita `W^(2,2)_δ` space. -/
theorem chartPush_memHilbertSchmidtData_and_hasWeightedAtlasLocalH2_of_image_tsupport_subset_trivialization
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b eb : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x0 xT : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (himage : (extChartAt I x0).symm '' tsupport psi ⊆
      (trivializationAt E (TangentSpace I (M := M)) xT).baseSet)
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    SecondOrderPre.HilbertSchmidtData I μ b rho δ cov (ChartPush.chartPush I x0 psi) ∧
      HasWeightedAtlasLocalH2 I μ b rho δ (ChartPush.chartPush I x0 psi) := by
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) :=
    ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub
  refine ⟨chartPush_memHilbertSchmidtData_of_image_tsupport_subset_trivialization
    I μ b eb rho δ cov x0 xT hpsi hpsic hpsisub himage hE hcov hrho hrhop, ?_⟩
  exact hasWeightedAtlasLocalH2_of_contMDiff I μ b rho δ hsmooth hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A smooth compact chart push simultaneously inhabits the atlas-local weak `H²` carrier and
the invariant supplied-connection Hilbert--Schmidt data package without choosing one tangent
trivialization for its entire support.  The two components share only the proved smooth scalar;
their weak and strong second-order representatives are not identified or glued here. -/
theorem chartPush_memHilbertSchmidtData_and_hasWeightedAtlasLocalH2_of_chartU
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x0 : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    SecondOrderPre.HilbertSchmidtData I μ b rho δ cov (ChartPush.chartPush I x0 psi) ∧
      HasWeightedAtlasLocalH2 I μ b rho δ (ChartPush.chartPush I x0 psi) := by
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) :=
    ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub
  exact ⟨chartPush_memHilbertSchmidtData_of_chartU I μ b rho δ cov x0 hpsi hpsic hpsisub
    hE hcov hrho hrhop,
    hasWeightedAtlasLocalH2_of_contMDiff I μ b rho δ hsmooth hrho hrhop⟩

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A smooth compact chart push has both the strong supplied-connection Hessian pre-carrier
datum and the separately proved atlas-local weak `H²` membership.  They use the same smooth
scalar, but their second-order representatives are neither identified nor glued, and this is not
a completed `W^(2,2)_δ` space or a Levi--Civita result. -/
theorem chartPush_memStrongHilbertSchmidtData_and_hasWeightedAtlasLocalH2_of_chartU
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x0 : M) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) psi)
    (hpsic : HasCompactSupport psi) (hpsisub : tsupport psi ⊆ chartU I x0)
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    SecondOrderPre.StrongHilbertSchmidtData I μ b rho δ cov (ChartPush.chartPush I x0 psi) ∧
      HasWeightedAtlasLocalH2 I μ b rho δ (ChartPush.chartPush I x0 psi) := by
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) 2 (ChartPush.chartPush I x0 psi) :=
    ChartPush.contMDiff_chartPush_of_chartU I x0 (hpsi.of_le (by norm_num)) hpsic hpsisub
  exact ⟨SecondOrderPre.strongHilbertSchmidtData_of_contMDiff_two_hasCompactSupport
      I μ b rho δ cov hE hcov hsmooth
      (ChartPush.hasCompactSupport_chartPush_of_chartU I hpsic hpsisub) hrho hrhop,
    hasWeightedAtlasLocalH2_of_contMDiff I μ b rho δ hsmooth hrho hrhop⟩

/-- On a nonempty manifold the atlas-indexed local carrier has a concrete nonzero member: the
constant function `1`.  Nonzeroness is evaluated at an actual point; it is not inferred from a
submodule or an empty chart domain. -/
theorem exists_nonzero_hasWeightedAtlasLocalH2
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    ∃ h : M → ℝ, h ≠ 0 ∧ HasWeightedAtlasLocalH2 I μ b rho δ h := by
  refine ⟨1, ?_, hasWeightedAtlasLocalH2_of_contMDiff I μ b rho δ
    contMDiff_const hrho hrhop⟩
  let x : M := Classical.choice (show Nonempty M from inferInstance)
  intro hzero
  have hx := congrFun hzero x
  norm_num at hx

/-- A family of global canonical weighted chart witnesses, one for every chart center, maps
to the atlas-indexed local carrier.  This only performs compact localization chart by chart;
it does not prove that the witnesses agree on overlaps or that their local seminorms have a
finite global sum. -/
theorem hasWeightedAtlasLocalH2_of_global_chart_witnesses
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) {h : M → ℝ}
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (H : ∀ x0 : M, HasWeightedChartH2 I μ
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 2))
      (ChartTransport.chartWeightedMeasure I μ b x0 rho (2 * δ + 4)) x0 h) :
    HasWeightedAtlasLocalH2 I μ b rho δ h := by
  intro x0
  exact HasWeightedChartH2.hasWeightedChartH2OnDomain_chartWeightedMeasure
    I μ b rho δ x0 hrho hrhop (H x0)

omit [IsManifold I 2 M] in
/-- The chart-local weak `H²` predicate contains the zero function. -/
theorem HasChartH2.zero {mu : Measure E} [mu.IsAddHaarMeasure] {x0 : M} :
    HasChartH2 I mu x0 (0 : M → ℝ) := by
  refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
  · rw [ChartBridge.chartRep_zero]
    exact MemLp.zero'
  · intro v
    exact MemLp.zero'
  · intro v w
    exact MemLp.zero'
  · intro v w
    constructor
    · rw [ChartBridge.chartRep_zero]
      exact hasWeakLineDerivAt_const 0 v
    · exact hasWeakLineDerivAt_const 0 w

/-- The functions with a fixed chart-local weak `H²` witness form a real submodule.
This remains chart-local and unweighted; it does not identify the resulting submodules across
different chart centers. -/
def chartH2Submodule (mu : Measure E) [mu.IsAddHaarMeasure] (x0 : M) :
    Submodule ℝ (M → ℝ) where
  carrier := {h | HasChartH2 I mu x0 h}
  zero_mem' := HasChartH2.zero I
  add_mem' := HasChartH2.add I
  smul_mem' := fun c _ hc ↦ HasChartH2.smul I c hc

/-- A compactly chart-supported smooth `C²` function has all three unweighted Euclidean `L²`
slots of its extension-by-zero chart reading, together with its weak second derivatives. -/
theorem hasChartH2_of_contMDiff
    (mu : Measure E) [mu.IsAddHaarMeasure] (x0 : M) {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x0) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (hsupp : ∀ p, p ∉ (extChartAt I x0).symm '' K → h p = 0) :
    HasChartH2 I mu x0 h := by
  let f : E → ℝ := chartRep I x0 h
  have hfcompact : HasCompactSupport f := by
    simpa only [f] using hasCompactSupport_chartRep I x0 hK hKsub hsupp
  have hfcont : ContDiff ℝ 2 f := by
    simpa only [f] using contDiff_chartRep_of_compactSupport I x0 hK hKsub hh hsupp
  refine ⟨(fun v y ↦ fderiv ℝ f y v),
    (fun v w y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z v) y w), ?_, ?_, ?_, ?_⟩
  · exact hfcont.continuous.memLp_of_hasCompactSupport hfcompact
  · intro v
    have hfirst : ContDiff ℝ 1 (fderiv ℝ f) :=
      hfcont.fderiv_right (by norm_num)
    simpa only [f] using
      (hfirst.clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
        (hfcompact.fderiv_apply ℝ v)
  · intro v w
    have hfirst : ContDiff ℝ 1 (fderiv ℝ f) :=
      hfcont.fderiv_right (by norm_num)
    have hfirst_v : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y v) := by
      simpa only using hfirst.clm_apply contDiff_const
    have hsecond : Continuous (fderiv ℝ (fun z ↦ fderiv ℝ f z v)) :=
      hfirst_v.continuous_fderiv (by norm_num)
    simpa only [f] using
      (hsecond.clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hfcompact.fderiv_apply ℝ v).fderiv_apply ℝ w)
  · intro v w
    exact ChartSecondBridge.hasWeakSecondLineDerivAt_chartRep I mu x0 hK hKsub hh hsupp v w

/-- A compactly supported smooth Euclidean function, pushed through a chart, belongs to the
chart-local weak `H²` carrier.  This is a generator theorem for one chart only; it says nothing
about changing charts or about a global manifold Sobolev space. -/
theorem hasChartH2_chartPush_of_contDiff
    (mu : Measure E) [mu.IsAddHaarMeasure] [T2Space M] (x0 : M) {w : E → ℝ}
    (hw : ContDiff ℝ 2 w) (hwsupp : HasCompactSupport w)
    (hwsub : tsupport w ⊆ chartU I x0) :
    HasChartH2 I mu x0 (ChartPush.chartPush I x0 w) := by
  apply hasChartH2_of_contMDiff I mu x0 hwsupp hwsub
  · exact ChartPush.contMDiff_chartPush_of_chartU I x0 hw hwsupp hwsub
  · intro p hp
    apply ChartPush.chartPush_eq_zero_of_notMem_chartSupp I x0
    simpa only [ChartPush.chartSupp] using hp

end SteklovLean.ChartLocalH2

section AxiomCheck

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2On' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2On
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain.mono
/-- info: 'SteklovLean.ChartLocalH2.weightedChartH2OnDomainSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.weightedChartH2OnDomainSubmodule
/-- info: 'SteklovLean.ChartLocalH2.weightedChartH2OnDomainRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.weightedChartH2OnDomainRestrict
/-- info: 'SteklovLean.ChartLocalH2.weightedChartH2OnDomainRestrict_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.weightedChartH2OnDomainRestrict_self
/-- info: 'SteklovLean.ChartLocalH2.weightedChartH2OnDomainRestrict_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.weightedChartH2OnDomainRestrict_comp
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2On.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2On.restrict
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2On.congr_chartRep_on_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2On.congr_chartRep_on_restrict
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2On.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2On.add
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2On.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2On.smul
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2On.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2On.zero
/-- info: 'SteklovLean.ChartLocalH2.weightedChartH2OnSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.weightedChartH2OnSubmodule
/-- info: 'SteklovLean.ChartLocalH2.weightedChartH2OnRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.weightedChartH2OnRestrict
/-- info: 'SteklovLean.ChartLocalH2.compactWeightedChartH2OnSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.compactWeightedChartH2OnSubmodule
/-- info: 'SteklovLean.ChartLocalH2.compactWeightedChartH2OnRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.compactWeightedChartH2OnRestrict
/-- info: 'SteklovLean.ChartLocalH2.compactWeightedChartH2OnRestrict_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.compactWeightedChartH2OnRestrict_self
/-- info: 'SteklovLean.ChartLocalH2.compactWeightedChartH2OnRestrict_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.compactWeightedChartH2OnRestrict_comp
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartBasisSecondOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartBasisSecondOn
/-- info: 'SteklovLean.ChartLocalH2.exists_weighted_basis_second_finset_sum_of_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_weighted_basis_second_finset_sum_of_basis
/-- info: 'SteklovLean.ChartLocalH2.exists_weighted_basis_first_finset_sum_of_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_weighted_basis_first_finset_sum_of_basis
/-- info: 'SteklovLean.ChartLocalH2.exists_weighted_basis_bifinset_sum_of_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_weighted_basis_bifinset_sum_of_basis
/-- info: 'SteklovLean.ChartLocalH2.hasWeightedChartH2On_of_basisSecondOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedChartH2On_of_basisSecondOn
/-- info: 'SteklovLean.ChartLocalH2.hasWeightedSecondLineDerivAtOnLocallyL2_withChartWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedSecondLineDerivAtOnLocallyL2_withChartWeightedSlots
/-- info: 'SteklovLean.ChartLocalH2.exists_weighted_fullTransformedFirst_second_family_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_weighted_fullTransformedFirst_second_family_of_second
/-- info: 'SteklovLean.ChartLocalH2.exists_weighted_chartRep_fullTransformedFirst_second_family_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_weighted_chartRep_fullTransformedFirst_second_family_of_second
/-- info: 'SteklovLean.ChartLocalH2.hasWeightedChartBasisSecondOn_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedChartBasisSecondOn_of_source
/-- info: 'SteklovLean.ChartLocalH2.hasWeightedChartH2On_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedChartH2On_of_source

/-- info: 'SteklovLean.ChartLocalH2.chartRep_ext_coord_change_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartRep_ext_coord_change_eq

/-- info: 'SteklovLean.ChartLocalH2.chartRep_ext_coord_change_symm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartRep_ext_coord_change_symm_eq

/-- info: 'SteklovLean.ChartLocalH2.memLp_chartRep_ext_coord_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_chartRep_ext_coord_change

/-- info: 'SteklovLean.ChartLocalH2.hasWeakLineDerivAtOnLocallyL2_jacobian_chartRep_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeakLineDerivAtOnLocallyL2_jacobian_chartRep_target

/-- info: 'SteklovLean.ChartLocalH2.memLp_jacobian_inverse_weak_target_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_jacobian_inverse_weak_target_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.memLp_jacobian_chartRep_target_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_jacobian_chartRep_target_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.memLp_fullTransformedFirst_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_fullTransformedFirst_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_derivOne_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_derivOne_target

/-- info: 'SteklovLean.ChartLocalH2.integrable_pairings_jacobian_chartRep_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.integrable_pairings_jacobian_chartRep_target

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.toWeakSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.toWeakSecond

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.congr_chartRep_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.congr_chartRep_ae

/-- info: 'SteklovLean.ChartLocalH2.hasWeightedChartH2_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedChartH2_of_contDiff

/-- info: 'SteklovLean.ChartLocalH2.hasWeightedChartH2_of_contDiff_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedChartH2_of_contDiff_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.exists_classical_weighted_chart_derivatives_of_contDiff_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_classical_weighted_chart_derivatives_of_contDiff_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.hessian_apply_eq_chartGradientDerivative_of_connection_agrees_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hessian_apply_eq_chartGradientDerivative_of_connection_agrees_at

/-- info: 'SteklovLean.ChartLocalH2.hessian_apply_eq_chartGradientDerivative_add_correction_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hessian_apply_eq_chartGradientDerivative_add_correction_at

/-- info: 'SteklovLean.ChartLocalH2.trivializationCoords_grad_eq_inverseGramOp_mvfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.trivializationCoords_grad_eq_inverseGramOp_mvfderiv

/-- info: 'SteklovLean.ChartLocalH2.mvfderiv_frame_eq_gramOp_apply_trivializationCoords_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.mvfderiv_frame_eq_gramOp_apply_trivializationCoords_grad

/-- info: 'SteklovLean.ChartLocalH2.mvfderiv_chartFrameFib_eq_gramOp_apply_trivializationCoords_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.mvfderiv_chartFrameFib_eq_gramOp_apply_trivializationCoords_grad

/-- info: 'SteklovLean.ChartLocalH2.contMDiffAt_trivializationCoords_grad_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.contMDiffAt_trivializationCoords_grad_of_contMDiff_two

/-- info: 'SteklovLean.ChartLocalH2.hessian_apply_eq_chartGradientDerivative_add_correction_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hessian_apply_eq_chartGradientDerivative_add_correction_of_contMDiff_two

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.memLp_restrict_of_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.memLp_restrict_of_chartWeightedMeasure
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.toWeakSecondOnLocallyL2_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.toWeakSecondOnLocallyL2_chartWeightedMeasure
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_derivatives_ae_eq_on_interior_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_derivatives_ae_eq_on_interior_of_contMDiff
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_derivatives_ae_eq_on_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_derivatives_ae_eq_on_of_measure_diff_zero
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.exists_weakSecond_and_classical_ae_eq_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.exists_weakSecond_and_classical_ae_eq_of_measure_diff_zero
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_first_derivative_ae_eq_mvfderiv_frame_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_first_derivative_ae_eq_mvfderiv_frame_of_measure_diff_zero
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_first_derivative_ae_eq_mvfderiv_chartFrame_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_first_derivative_ae_eq_mvfderiv_chartFrame_of_measure_diff_zero
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_first_derivative_ae_eq_gramOp_apply_trivializationCoords_grad_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_first_derivative_ae_eq_gramOp_apply_trivializationCoords_grad_of_measure_diff_zero
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_first_derivative_ae_eq_gramOp_apply_trivializationCoords_grad_chartFrame_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_first_derivative_ae_eq_gramOp_apply_trivializationCoords_grad_chartFrame_of_measure_diff_zero
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_second_derivative_ae_symmetric_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_second_derivative_ae_symmetric_of_measure_diff_zero
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_second_derivative_ae_eq_fderiv_fderiv_flip_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_second_derivative_ae_eq_fderiv_fderiv_flip_of_measure_diff_zero
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_second_derivative_ae_eq_chartSecondDerivative_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_second_derivative_ae_eq_chartSecondDerivative_of_measure_diff_zero

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_second_derivative_ae_eq_ext_coord_change_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.classical_second_derivative_ae_eq_ext_coord_change_of_measure_diff_zero

/-- info: 'SteklovLean.ChartLocalH2.memLp_ext_coord_change_second_of_contMDiff_two_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_ext_coord_change_second_of_contMDiff_two_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.extCoordChangeSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.extCoordChangeSecond
/-- info: 'SteklovLean.ChartLocalH2.extCoordChangeSecond_eq_chartSecondDerivative_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.extCoordChangeSecond_eq_chartSecondDerivative_of_mem_interior_source
/-- info: 'SteklovLean.ChartLocalH2.extCoordChangeSecond_target_independent_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.extCoordChangeSecond_target_independent_of_mem_interior_source
/-- info: 'SteklovLean.ChartLocalH2.extCoordChangeSecond_frameNorm_eq_chartSecondDerivativeFrameNorm_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.extCoordChangeSecond_frameNorm_eq_chartSecondDerivativeFrameNorm_of_mem_interior_source
/-- info: 'SteklovLean.ChartLocalH2.memLp_extCoordChangeSecond_frameNorm_target_independent_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_extCoordChangeSecond_frameNorm_target_independent_of_mem_interior_source
/-- info: 'SteklovLean.ChartLocalH2.memLp_extCoordChangeSecond_frameNorm_iff_target_independent_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_extCoordChangeSecond_frameNorm_iff_target_independent_of_mem_interior_source

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.memLp_extCoordChangeSecond_frameNorm_target_independent_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.memLp_extCoordChangeSecond_frameNorm_target_independent_of_source

/-- info: 'SteklovLean.ChartLocalH2.memLp_ext_coord_change_second_frameNorm_of_contMDiff_two_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_ext_coord_change_second_frameNorm_of_contMDiff_two_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.memLp_ext_coord_change_second_frameNorm_of_ae_identification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.memLp_ext_coord_change_second_frameNorm_of_ae_identification

/-- info: 'SteklovLean.ChartLocalH2.chartSecondDerivative_eq_swap_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartSecondDerivative_eq_swap_of_contDiff
/-- info: 'SteklovLean.ChartLocalH2.fderiv_comp_second_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.fderiv_comp_second_apply
/-- info: 'SteklovLean.ChartLocalH2.fderiv_chartRep_ext_coord_change_comp_second_apply_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.fderiv_chartRep_ext_coord_change_comp_second_apply_of_mem_interior_source
/-- info: 'SteklovLean.ChartLocalH2.chartSecondDerivative_ext_coord_change_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartSecondDerivative_ext_coord_change_of_mem_interior_source
/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.exists_fullTransformedFirst_second_family_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.exists_fullTransformedFirst_second_family_of_second
/-- info: 'SteklovLean.ChartLocalH2.continuous_chartSecondDerivative_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.continuous_chartSecondDerivative_of_contDiff
/-- info: 'SteklovLean.ChartLocalH2.memLp_chartSecondDerivative_apply_of_contMDiff_two_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_chartSecondDerivative_apply_of_contMDiff_two_chartWeightedMeasure
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.toWeightedChartH2On_of_subset_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.toWeightedChartH2On_of_subset_chartWeightedMeasure
/-- info: 'SteklovLean.ChartLocalH2.hasWeightedChartH2On_chartPush_cutoff_one_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedChartH2On_chartPush_cutoff_one_chartWeightedMeasure
/-- info: 'SteklovLean.ChartLocalH2.exists_chartPush_cutoff_one_hasWeightedChartH2On_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_chartPush_cutoff_one_hasWeightedChartH2On_chartWeightedMeasure
/-- info: 'SteklovLean.ChartLocalH2.exists_nonzero_hasWeightedChartH2On_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_nonzero_hasWeightedChartH2On_chartWeightedMeasure
/-- info: 'SteklovLean.ChartLocalH2.exists_chartPush_cutoff_one_mem_C1d_and_hasWeightedChartH2On' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_chartPush_cutoff_one_mem_C1d_and_hasWeightedChartH2On
/-- info: 'SteklovLean.ChartLocalH2.exists_chartPush_cutoff_one_mem_C1d_hasWeightedChartH2On_and_laplacianOnSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_chartPush_cutoff_one_mem_C1d_hasWeightedChartH2On_and_laplacianOnSupport
/-- info: 'SteklovLean.ChartLocalH2.exists_chartPush_cutoff_one_mem_C1d_hasWeightedChartH2On_and_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_chartPush_cutoff_one_mem_C1d_hasWeightedChartH2On_and_laplacian
/-- info: 'SteklovLean.ChartLocalH2.memLp_hessianFrameNorm_chartPush_of_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_hessianFrameNorm_chartPush_of_chartU
/-- info: 'SteklovLean.ChartLocalH2.memLp_hessianFrameNorm_gramSchmidt_chartPush_of_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_hessianFrameNorm_gramSchmidt_chartPush_of_chartU
/-- info: 'SteklovLean.ChartLocalH2.memLaplacianLp_chartPush_of_chartU_of_image_tsupport_subset_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLaplacianLp_chartPush_of_chartU_of_image_tsupport_subset_trivialization
/-- info: 'SteklovLean.ChartLocalH2.chartPush_memHilbertSchmidtData_of_image_tsupport_subset_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartPush_memHilbertSchmidtData_of_image_tsupport_subset_trivialization

/-- info: 'SteklovLean.ChartLocalH2.chartPush_memHilbertSchmidtData_of_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartPush_memHilbertSchmidtData_of_chartU

/-- info: 'SteklovLean.ChartLocalH2.memLaplacianLp_chartPush_of_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLaplacianLp_chartPush_of_chartU

/-- info: 'SteklovLean.ChartLocalH2.chartPush_memHilbertSchmidtData_of_globalLeviCandidate_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartPush_memHilbertSchmidtData_of_globalLeviCandidate_action

/-- info: 'SteklovLean.ChartLocalH2.memLaplacianLp_chartPush_of_globalLeviCandidate_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLaplacianLp_chartPush_of_globalLeviCandidate_action

/-- info: 'SteklovLean.ChartLocalH2.exists_chartPush_cutoff_one_conditional_smoothSecondCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_chartPush_cutoff_one_conditional_smoothSecondCore
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.compact_test_pairings_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.compact_test_pairings_integrable
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.compact_weak_identities_with_integrable_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.compact_weak_identities_with_integrable_pairings

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.toWeakSecondOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.toWeakSecondOnLocallyL2
/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.congr_chartRep_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.congr_chartRep_ae

/-- info: 'SteklovLean.ChartLocalH2.hasChartH2_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasChartH2_of_contMDiff

/-- info: 'SteklovLean.ChartLocalH2.memLp_mul_continuous_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_mul_continuous_compact

/-- info: 'SteklovLean.ChartLocalH2.memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset

/-- info: 'SteklovLean.ChartLocalH2.hasWeakSecondLineDerivAt_mul_smooth_of_memLp_restrict_of_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeakSecondLineDerivAt_mul_smooth_of_memLp_restrict_of_tsupport_subset

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.mul_chartPush_cutoff_toHasChartH2_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.mul_chartPush_cutoff_toHasChartH2_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.memLp_mul_continuous_compact_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_mul_continuous_compact_of_finite

/-- info: 'SteklovLean.ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact_of_finite

/-- info: 'SteklovLean.ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact

/-- info: 'SteklovLean.ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp

/-- info: 'SteklovLean.ChartLocalH2.integral_fderiv_apply_smooth_vectorField_of_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.integral_fderiv_apply_smooth_vectorField_of_memLp

/-- info: 'SteklovLean.ChartLocalH2.hasWeakLineDerivAt_add_of_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeakLineDerivAt_add_of_memLp

/-- info: 'SteklovLean.ChartLocalH2.hasWeakSecondLineDerivAt_mul_smooth_of_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeakSecondLineDerivAt_mul_smooth_of_memLp

/-- info: 'SteklovLean.ChartLocalH2.hasWeakSecondLineDerivAt_mul_smooth_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeakSecondLineDerivAt_mul_smooth_of_compact

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.add

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.smul

/-- info: 'SteklovLean.ChartLocalH2.chartRep_chartPush_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartRep_chartPush_mul

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.mul_chartPush_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.mul_chartPush_cutoff
/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.mul_chartPush_cutoff_toWeakSecondOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.mul_chartPush_cutoff_toWeakSecondOnLocallyL2

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.mul_chartPush_cutoff_toWeightedChartH2On_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.mul_chartPush_cutoff_toWeightedChartH2On_of_source

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.exists_chartPush_cutoff_toWeightedChartH2On_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.exists_chartPush_cutoff_toWeightedChartH2On_of_source

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.hasWeightedChartH2On_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.hasWeightedChartH2On_of_source

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.hasWeightedChartH2On_of_source_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.hasWeightedChartH2On_of_source_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.hasWeightedChartH2OnDomain_of_source_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.hasWeightedChartH2OnDomain_of_source_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.hasWeightedChartH2OnDomain_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.hasWeightedChartH2OnDomain_of_source

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.hasWeightedChartH2OnDomain_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.hasWeightedChartH2OnDomain_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.hasWeightedChartH2On_of_contMDiff_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedChartH2On_of_contMDiff_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedAtlasLocalH2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedAtlasLocalH2
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedAtlasLocalH2.toWeakSecondOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedAtlasLocalH2.toWeakSecondOnLocallyL2
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedAtlasLocalH2.toWeakSecondOnLocallyL2_of_chartWeighted_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedAtlasLocalH2.toWeakSecondOnLocallyL2_of_chartWeighted_compatible
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain.toWeakSecondOnLocallyL2_of_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain.toWeakSecondOnLocallyL2_of_compatible
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain.toWeakSecondOnLocallyL2_of_chartWeighted_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain.toWeakSecondOnLocallyL2_of_chartWeighted_compatible
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain.toWeightedChartH2OnDomain_of_chartWeighted_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain.toWeightedChartH2OnDomain_of_chartWeighted_compatible
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedAtlasLocalH2.toWeightedChartH2OnDomain_of_chartWeighted_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedAtlasLocalH2.toWeightedChartH2OnDomain_of_chartWeighted_compatible
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain.exists_nested_weak_representatives_agree_on_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2OnDomain.exists_nested_weak_representatives_agree_on_interior
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2On.restrict_weak_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2On.restrict_weak_measure
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2On.exists_weak_representatives_agree_on_interior_restrict_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2On.exists_weak_representatives_agree_on_interior_restrict_measure
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2On.exists_three_weak_representatives_agree_on_interior_restrict_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2On.exists_three_weak_representatives_agree_on_interior_restrict_inter
/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.exists_overlap_representatives_agree_on_interior_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.exists_overlap_representatives_agree_on_interior_of_source

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.exists_three_overlap_representatives_agree_on_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.exists_three_overlap_representatives_agree_on_interior

/-- info: 'SteklovLean.ChartLocalH2.weightedAtlasLocalH2Submodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.weightedAtlasLocalH2Submodule

/-- info: 'SteklovLean.ChartLocalH2.hasWeightedAtlasLocalH2_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedAtlasLocalH2_of_contMDiff

/-- info: 'SteklovLean.ChartLocalH2.chartPush_memHilbertSchmidtData_and_hasWeightedAtlasLocalH2_of_image_tsupport_subset_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartPush_memHilbertSchmidtData_and_hasWeightedAtlasLocalH2_of_image_tsupport_subset_trivialization

/-- info: 'SteklovLean.ChartLocalH2.chartPush_memHilbertSchmidtData_and_hasWeightedAtlasLocalH2_of_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartPush_memHilbertSchmidtData_and_hasWeightedAtlasLocalH2_of_chartU

/-- info: 'SteklovLean.ChartLocalH2.chartPush_memStrongHilbertSchmidtData_and_hasWeightedAtlasLocalH2_of_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartPush_memStrongHilbertSchmidtData_and_hasWeightedAtlasLocalH2_of_chartU

/-- info: 'SteklovLean.ChartLocalH2.exists_nonzero_hasWeightedAtlasLocalH2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.exists_nonzero_hasWeightedAtlasLocalH2

/-- info: 'SteklovLean.ChartLocalH2.hasWeightedAtlasLocalH2_of_global_chart_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedAtlasLocalH2_of_global_chart_witnesses

/-- info: 'SteklovLean.ChartLocalH2.hasWeightedChartH2_mul_chartPush_cutoff_of_explicit_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasWeightedChartH2_mul_chartPush_cutoff_of_explicit_memLp

/-- info: 'SteklovLean.ChartLocalH2.HasChartH2.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasChartH2.zero

/-- info: 'SteklovLean.ChartLocalH2.chartH2Submodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartH2Submodule

/-- info: 'SteklovLean.ChartLocalH2.hasChartH2_chartPush_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasChartH2_chartPush_of_contDiff

/-- info: 'SteklovLean.ChartLocalH2.chartSecondDerivativeFrameSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartSecondDerivativeFrameSq

/-- info: 'SteklovLean.ChartLocalH2.chartSecondDerivativeFrameNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.chartSecondDerivativeFrameNorm

/-- info: 'SteklovLean.ChartLocalH2.continuous_chartSecondDerivativeFrameSq_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.continuous_chartSecondDerivativeFrameSq_of_contDiff

/-- info: 'SteklovLean.ChartLocalH2.continuous_chartSecondDerivativeFrameNorm_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.continuous_chartSecondDerivativeFrameNorm_of_contDiff

/-- info: 'SteklovLean.ChartLocalH2.hasCompactSupport_chartSecondDerivativeFrameSq_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasCompactSupport_chartSecondDerivativeFrameSq_of_contMDiff_two

/-- info: 'SteklovLean.ChartLocalH2.hasCompactSupport_chartSecondDerivativeFrameNorm_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.hasCompactSupport_chartSecondDerivativeFrameNorm_of_contMDiff_two

/-- info: 'SteklovLean.ChartLocalH2.memLp_chartSecondDerivativeFrameNorm_of_contMDiff_two_chartWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.memLp_chartSecondDerivativeFrameNorm_of_contMDiff_two_chartWeightedMeasure

/-- info: 'SteklovLean.ChartLocalH2.HasWeightedChartH2.memLp_chartSecondDerivativeFrameNorm_of_ae_identification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartLocalH2.HasWeightedChartH2.memLp_chartSecondDerivativeFrameNorm_of_ae_identification

end AxiomCheck
