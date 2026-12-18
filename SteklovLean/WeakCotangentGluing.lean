module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.PiolaIdentity
public import SteklovLean.WeakRepresentativeGluing

@[expose] public section

/-!
# Almost-everywhere gluing of weak cotangent representatives

This module performs the first genuinely bundle-valued gluing step for weak first
derivatives.  On a two-dimensional chart overlap, weak uniqueness compares an independently
chosen target derivative with the Jacobian-corrected representative constructed by the weak
change-of-variables theorem.  The proved Piola identity then removes the correction term, so
the comparison is with the clean cotangent transition law.

The second part records the correct measurable notion available for a dependent cotangent
bundle: measurable scalar coefficients in each chart, together with almost-everywhere chart
readings of one intrinsic field.  A countable compatible family is glued by first-patch
selection.  No classical gradient, continuous representative, or strong Sobolev promotion is
asserted.  A global weighted norm still needs the Riemannian norm/measure change-of-variables
theorem; local `MemLp` classes are preserved exactly under the proved a.e. readings.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ENNReal

noncomputable section

namespace SteklovLean.WeakCotangentGluing

set_option linter.unusedSectionVars false

open SteklovLean.ChartLocalH2
open SteklovLean.ClosableManifold
open SteklovLean.WeakDeriv
open SteklovLean.WeakCotangentTransition
open SteklovLean.PiolaIdentity
open SteklovLean.WeakRepresentativeGluing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

section Pairwise

/-- On an actual two-dimensional chart overlap, weak uniqueness and Piola turn the
Jacobian-corrected source representative into the clean principal cotangent reading a.e.  The
two weak witnesses are independent inputs; their equality is a conclusion, not a compatibility
hypothesis. -/
theorem weakFirst_eq_transformedFirstPrincipal_ae
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g : Fin 2 → E → ℝ) (Dtarget DtwoTarget DtwoSource : E → ℝ) (i j : Fin 2)
    {K : Set E}
    (hTarget : HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x q)
      Dtarget DtwoTarget (b i) (b j) K)
    (hSource : HasWeakSecondLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (chartRep I x q)
      (fullTransformedFirst (I := I) b x x' (b i) (chartRep I x' q) g)
      DtwoSource (b i) (b j) K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∀ᵐ z ∂(μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
      z ∈ interior K →
        Dtarget z = transformedFirstPrincipal (I := I) b x x' (b i) g z := by
  have hu := (hTarget.unique_on_interior_restrict_measure hSource
    (measurableSet_ext_coord_change_target (I := I) x x') hKoverlap).1
  filter_upwards [hu] with z hz hzK
  rw [hz hzK]
  exact fullTransformedFirst_eq_principal_fin_two b x x' (b i)
    (chartRep I x' q) g (hKoverlap (interior_subset hzK))
      (hKint (interior_subset hzK))

/-- Direct overlap consumer.  Actual source weak `H²` data construct the literal transformed
representative; an independently supplied target compact witness chooses its own weak first
derivative.  For every basis direction those two choices agree a.e. with the clean principal
cotangent law.  Thus pairwise compatibility is derived from weak uniqueness and Piola rather
than supplied as an atlas premise. -/
theorem HasWeightedChartH2On.exists_basisFirst_eq_principal_ae_of_source
    [T2Space M] [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (x x' : M) (q : M → ℝ) {g : Fin 2 → E → ℝ}
    {h : Fin 2 → Fin 2 → E → ℝ}
    (hweak : ∀ i j, HasWeakSecondLineDerivAt μ (chartRep I x' q)
      (g i) (h i j) (b i) (b j))
    (hf : MemLp (chartRep I x' q) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hh : ∀ i j, MemLp (h i j) 2 μ)
    {rho : M → ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (t0 t1 t2 : ℝ) {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (Htarget : HasWeightedChartH2On I μ
      ((ChartTransport.chartWeightedMeasure I μ b x rho t0).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t1).restrict K)
      ((ChartTransport.chartWeightedMeasure I μ b x rho t2).restrict K) x q K) :
    ∃ D₁ : E → E → ℝ, ∃ D₂ : E → E → E → ℝ,
      (∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I x q)
        (D₁ v) (D₂ v w) v w K) ∧
      (∀ i, MemLp (D₁ (b i)) 2
        ((ChartTransport.chartWeightedMeasure I μ b x rho t1).restrict K)) ∧
      ∀ i, ∀ᵐ z ∂(μ.restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).target),
        z ∈ interior K →
          D₁ (b i) z = transformedFirstPrincipal (I := I) b x x' (b i) g z := by
  rcases Htarget with ⟨D₁, D₂, -, hD₁, -, htarget⟩
  obtain ⟨Dsource, hsource⟩ :=
    exists_weighted_chartRep_fullTransformedFirst_second_family_of_second
      I μ b x x' q hweak hf hg hh hrho hrhop t0 t1 t2 hK hKoverlap hKint
  refine ⟨D₁, D₂, htarget, fun i ↦ hD₁ (b i), ?_⟩
  intro i
  exact weakFirst_eq_transformedFirstPrincipal_ae I μ b x x' q g
    (D₁ (b i)) (D₂ (b i) (b 0)) (Dsource i 0) i 0
    (htarget (b i) (b 0)) ((hsource i 0).1) hKoverlap hKint

/-- Replacing a local scalar chart reading by the clean overlap reading does not change its
weighted `L²` class on the displayed overlap piece.  This is the exact norm information proved
at this stage; it is not yet an invariant global cotangent norm. -/
theorem memLp_transformedFirstPrincipal_of_ae
    (ν : Measure E) {K : Set E} {p : ℝ≥0∞} (Dtarget principal : E → ℝ)
    (hD : MemLp Dtarget p (ν.restrict K))
    (hEq : Dtarget =ᵐ[ν.restrict K] principal) :
    MemLp principal p (ν.restrict K) :=
  hD.ae_eq hEq

end Pairwise

section CountableAtlas

variable [MeasurableSpace M] [BorelSpace M]
  [IsManifold I 1 M]

/-- The measurable weak notion for a cotangent field.  Since the fibres vary with `p`,
measurability is stated by measurable scalar coefficients in countably many chart
trivializations, and the intrinsic field is required to have those readings a.e. on each patch.
This avoids inventing a measurable structure on the total cotangent bundle. -/
structure ChartwiseMeasurableCotangentField
    (ν : Measure M) (b : Module.Basis (Fin 2) ℝ E)
    (centres : ℕ → M) (U : ℕ → Set M) where
  field : ∀ p : M, TangentSpace I p →L[ℝ] ℝ
  coeff : ℕ → Fin 2 → M → ℝ
  coeff_aestronglyMeasurable : ∀ n i,
    AEStronglyMeasurable (coeff n i) (ν.restrict (U n))
  chart_reading : ∀ n, ∀ᵐ p ∂ν.restrict (U n), field p =
    chartCovector I (centres n) p (basisCovector b (fun i ↦ coeff n i p))

/-- The intrinsic local cotangent field reconstructed from scalar basis readings. -/
def localCotangentField (b : Module.Basis (Fin 2) ℝ E) (centre : M)
    (coeff : Fin 2 → M → ℝ) (p : M) : TangentSpace I p →L[ℝ] ℝ :=
  chartCovector I centre p (basisCovector b (fun i ↦ coeff i p))

/-- A countable family of chartwise measurable scalar readings which gives the same intrinsic
covector a.e. on every overlap glues to a chartwise measurable cotangent field.  The global field
is selected from the first patch containing the point; `firstCoverGlue_find_mem` and countable
a.e. compatibility prove every local chart-reading statement. -/
theorem exists_chartwiseMeasurableCotangentField
    (ν : Measure M) (b : Module.Basis (Fin 2) ℝ E)
    (centres : ℕ → M) (U : ℕ → Set M) (coeff : ℕ → Fin 2 → M → ℝ)
    (hU : ∀ n, MeasurableSet (U n))
    (hmeas : ∀ n i, AEStronglyMeasurable (coeff n i) (ν.restrict (U n)))
    (hcover : ∀ p, ∃ n, p ∈ U n)
    (hcompat : ∀ n m, ∀ᵐ p ∂ν.restrict (U n ∩ U m),
      localCotangentField I b (centres n) (coeff n) p =
        localCotangentField I b (centres m) (coeff m) p) :
    ∃ G : ChartwiseMeasurableCotangentField I ν b centres U,
      G.field = fun p ↦ localCotangentField I b
        (centres (firstCoverIndex U hcover p)) (coeff (firstCoverIndex U hcover p)) p := by
  classical
  let F : ∀ p : M, TangentSpace I p →L[ℝ] ℝ := fun p ↦
    localCotangentField I b (centres (firstCoverIndex U hcover p))
      (coeff (firstCoverIndex U hcover p)) p
  have hread : ∀ n, ∀ᵐ p ∂ν.restrict (U n), F p =
      localCotangentField I b (centres n) (coeff n) p := by
    intro n
    apply (ae_restrict_iff' (hU n)).2
    have hall : ∀ᵐ p ∂ν, ∀ m : ℕ, p ∈ U n ∩ U m →
        localCotangentField I b (centres m) (coeff m) p =
          localCotangentField I b (centres n) (coeff n) p := by
      apply ae_all_iff.2
      intro m
      have hm := hcompat m n
      have hm' : ∀ᵐ p ∂ν, p ∈ U m ∩ U n →
          localCotangentField I b (centres m) (coeff m) p =
            localCotangentField I b (centres n) (coeff n) p :=
        (ae_restrict_iff' ((hU m).inter (hU n))).1 hm
      filter_upwards [hm'] with p hp hpin
      exact hp ⟨hpin.2, hpin.1⟩
    filter_upwards [hall] with p hp hpn
    exact hp (firstCoverIndex U hcover p)
      ⟨hpn, firstCoverGlue_find_mem U hcover p⟩
  let G : ChartwiseMeasurableCotangentField I ν b centres U :=
    { field := F
      coeff := coeff
      coeff_aestronglyMeasurable := hmeas
      chart_reading := hread }
  exact ⟨G, rfl⟩

/-- Chartwise readings determine a weak cotangent field uniquely a.e. under a countable cover.
This is representative canonicality, not pointwise uniqueness on null sets. -/
theorem ChartwiseMeasurableCotangentField.ae_eq
    (ν : Measure M) (b : Module.Basis (Fin 2) ℝ E)
    (centres : ℕ → M) (U : ℕ → Set M) (hU : ∀ n, MeasurableSet (U n))
    (hcover : ∀ p, ∃ n, p ∈ U n)
    (G G' : ChartwiseMeasurableCotangentField I ν b centres U)
    (hcoeff : ∀ n i, G.coeff n i =ᵐ[ν.restrict (U n)] G'.coeff n i) :
    ∀ᵐ p ∂ν, G.field p = G'.field p := by
  have hlocal : ∀ n, ∀ᵐ p ∂ν.restrict (U n), G.field p = G'.field p := by
    intro n
    have hc : ∀ᵐ p ∂ν.restrict (U n), ∀ i, G.coeff n i p = G'.coeff n i p := by
      exact ae_all_iff.2 (hcoeff n)
    filter_upwards [G.chart_reading n, G'.chart_reading n, hc] with p hG hG' hp
    rw [hG, hG']
    congr 2
    funext i
    exact hp i
  have hlocal' : ∀ n, ∀ᵐ p ∂ν, p ∈ U n → G.field p = G'.field p :=
    fun n ↦ (ae_restrict_iff' (hU n)).1 (hlocal n)
  have hall : ∀ᵐ p ∂ν, ∀ n, p ∈ U n → G.field p = G'.field p :=
    ae_all_iff.2 hlocal'
  filter_upwards [hall] with p hp
  obtain ⟨n, hpn⟩ := hcover p
  exact hp n hpn

/-- A local `MemLp` bound is invariant under replacing the selected global field reading by its
proved a.e.-equal local scalar coefficient.  This is the finite weighted statement available
without a norm comparison between coordinate covectors and the intrinsic Riemannian norm. -/
theorem memLp_chartCoefficient_iff_of_ae
    (ν : Measure M) {U : Set M} {p : ℝ≥0∞} {f g : M → ℝ}
    (hfg : f =ᵐ[ν.restrict U] g) :
    MemLp f p (ν.restrict U) ↔ MemLp g p (ν.restrict U) :=
  memLp_congr_ae hfg

end CountableAtlas

end SteklovLean.WeakCotangentGluing

section AxiomCheck

/-- info: 'SteklovLean.WeakCotangentGluing.weakFirst_eq_transformedFirstPrincipal_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentGluing.weakFirst_eq_transformedFirstPrincipal_ae

/-- info: 'SteklovLean.WeakCotangentGluing.exists_chartwiseMeasurableCotangentField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentGluing.exists_chartwiseMeasurableCotangentField

/-- info: 'SteklovLean.WeakCotangentGluing.ChartwiseMeasurableCotangentField.ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentGluing.ChartwiseMeasurableCotangentField.ae_eq

end AxiomCheck
