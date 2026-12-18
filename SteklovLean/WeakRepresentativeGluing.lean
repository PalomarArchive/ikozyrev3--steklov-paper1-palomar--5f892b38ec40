module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.GlobalWeakW22Core

@[expose] public section

/-!
# Countable almost-everywhere gluing for weak representatives

Weak derivatives are equivalence classes modulo null sets. Thus a countable atlas cannot use
the ordinary pointwise sheaf gluing lemma directly: representatives on two patches agree only
almost everywhere. This file supplies the missing measure-theoretic gluing operation. It
chooses the first patch containing a point and proves that the resulting measurable function
agrees almost everywhere with every local representative.

This endpoint is deliberately representation-theoretic. Applying it to coordinate weak
derivatives still requires the chart-transition law. In particular second coordinate partials
must first be corrected by the connection before they can be glued as a covariant Hessian.
-/

open MeasureTheory

noncomputable section

namespace SteklovLean.WeakRepresentativeGluing

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The first index of a countable cover containing a point. -/
def firstCoverIndex (U : ℕ → Set α) (hcover : ∀ x, ∃ n, x ∈ U n) (x : α) : ℕ := by
  classical
  exact Nat.find (hcover x)

/-- The measurable representative obtained by choosing the first member of a countable cover.
The cover is supplied pointwise, so the definition has no default branch. -/
def firstCoverGlue (U : ℕ → Set α) (f : ℕ → α → β)
    (hcover : ∀ x, ∃ n, x ∈ U n) : α → β :=
  fun x ↦ f (firstCoverIndex U hcover x) x

/-- The selected index really contains the point. -/
theorem firstCoverGlue_find_mem (U : ℕ → Set α) (hcover : ∀ x, ∃ n, x ∈ U n) (x : α) :
    x ∈ U (firstCoverIndex U hcover x) := by
  classical
  unfold firstCoverIndex
  exact Nat.find_spec (hcover x)

/-- Countable first-patch selection preserves measurability. -/
theorem measurable_firstCoverGlue (U : ℕ → Set α) (f : ℕ → α → β)
    (hU : ∀ n, MeasurableSet (U n)) (hf : ∀ n, Measurable (f n))
    (hcover : ∀ x, ∃ n, x ∈ U n) :
    Measurable (firstCoverGlue U f hcover) := by
  classical
  letI : ∀ n, DecidablePred (U n) := fun n ↦ Classical.decPred (U n)
  unfold firstCoverGlue firstCoverIndex
  exact Measurable.find hf hU hcover

/-- A countable family of measurable local representatives which is compatible almost
everywhere on every overlap glues to one measurable global representative. The conclusion is
the correct weak sheaf statement: equality with each local representative is asserted under the
measure restricted to that patch. -/
theorem firstCoverGlue_ae_eq_restrict (μ : Measure α) (U : ℕ → Set α) (f : ℕ → α → β)
    (hU : ∀ n, MeasurableSet (U n)) (hf : ∀ n, Measurable (f n))
    (hcover : ∀ x, ∃ n, x ∈ U n)
    (hcompat : ∀ n m, f n =ᵐ[μ.restrict (U n ∩ U m)] f m) (n : ℕ) :
    firstCoverGlue U f hcover =ᵐ[μ.restrict (U n)] f n := by
  classical
  apply (ae_restrict_iff' (hU n)).2
  have hall : ∀ᵐ x ∂μ, ∀ m : ℕ, x ∈ U n ∩ U m → f m x = f n x := by
    apply ae_all_iff.2
    intro m
    have hm := hcompat m n
    have hm' : ∀ᵐ x ∂μ, x ∈ U m ∩ U n → f m x = f n x :=
      (ae_restrict_iff' ((hU m).inter (hU n))).1 hm
    filter_upwards [hm'] with x hx hxin
    exact hx ⟨hxin.2, hxin.1⟩
  filter_upwards [hall] with x hx hxn
  exact hx (firstCoverIndex U hcover x) ⟨hxn, firstCoverGlue_find_mem U hcover x⟩

/-- Existential form convenient for downstream weak-derivative packages. -/
theorem exists_measurable_ae_glue (μ : Measure α) (U : ℕ → Set α) (f : ℕ → α → β)
    (hU : ∀ n, MeasurableSet (U n)) (hf : ∀ n, Measurable (f n))
    (hcover : ∀ x, ∃ n, x ∈ U n)
    (hcompat : ∀ n m, f n =ᵐ[μ.restrict (U n ∩ U m)] f m) :
    ∃ g : α → β, Measurable g ∧ ∀ n, g =ᵐ[μ.restrict (U n)] f n := by
  refine ⟨firstCoverGlue U f hcover, measurable_firstCoverGlue U f hU hf hcover, ?_⟩
  exact firstCoverGlue_ae_eq_restrict μ U f hU hf hcover hcompat

section Normed

variable [NormedAddCommGroup β] [BorelSpace β]

/-- A canonical measurable modification of a representative known only to be strongly
measurable almost everywhere on one measurable patch. It is extended by zero before taking the
measurable modification, so no measurability outside the patch is required. -/
def measurableExtension (μ : Measure α) (U : Set α) (f : α → β)
    (hU : MeasurableSet U) (hf : AEStronglyMeasurable f (μ.restrict U)) : α → β :=
  let hfi : AEStronglyMeasurable (U.indicator f) μ :=
    (aestronglyMeasurable_indicator_iff hU).2 hf
  hfi.mk (U.indicator f)

theorem measurable_measurableExtension (μ : Measure α) (U : Set α) (f : α → β)
    (hU : MeasurableSet U) (hf : AEStronglyMeasurable f (μ.restrict U)) :
    Measurable (measurableExtension μ U f hU hf) := by
  let hfi : AEStronglyMeasurable (U.indicator f) μ :=
    (aestronglyMeasurable_indicator_iff hU).2 hf
  unfold measurableExtension
  exact hfi.stronglyMeasurable_mk.measurable

/-- On the patch, the measurable extension represents the original weak class. -/
theorem measurableExtension_ae_eq_restrict (μ : Measure α) (U : Set α) (f : α → β)
    (hU : MeasurableSet U) (hf : AEStronglyMeasurable f (μ.restrict U)) :
    measurableExtension μ U f hU hf =ᵐ[μ.restrict U] f := by
  let hfi : AEStronglyMeasurable (U.indicator f) μ :=
    (aestronglyMeasurable_indicator_iff hU).2 hf
  have hmk : U.indicator f =ᵐ[μ]
      measurableExtension μ U f hU hf := by
    exact hfi.ae_eq_mk
  have hind : U.indicator f =ᵐ[μ.restrict U] f := indicator_ae_eq_restrict hU.nullMeasurableSet
  filter_upwards [ae_restrict_of_ae hmk, hind] with x hx hxi
  exact hx.symm.trans hxi

/-- Almost-everywhere measurable local representatives can be glued without choosing any
pointwise-compatible versions. The measurable modifications and their compatibility are derived,
not assumed. This is the form used by weak derivatives obtained from local `MemLp` witnesses. -/
theorem exists_measurable_ae_glue_of_restrict (μ : Measure α) (U : ℕ → Set α)
    (f : ℕ → α → β) (hU : ∀ n, MeasurableSet (U n))
    (hf : ∀ n, AEStronglyMeasurable (f n) (μ.restrict (U n)))
    (hcover : ∀ x, ∃ n, x ∈ U n)
    (hcompat : ∀ n m, f n =ᵐ[μ.restrict (U n ∩ U m)] f m) :
    ∃ g : α → β, Measurable g ∧ ∀ n, g =ᵐ[μ.restrict (U n)] f n := by
  let fm : ℕ → α → β := fun n ↦ measurableExtension μ (U n) (f n) (hU n) (hf n)
  have hfm : ∀ n, Measurable (fm n) := fun n ↦
    measurable_measurableExtension μ (U n) (f n) (hU n) (hf n)
  have hfm_local : ∀ n, fm n =ᵐ[μ.restrict (U n)] f n := fun n ↦
    measurableExtension_ae_eq_restrict μ (U n) (f n) (hU n) (hf n)
  have hfm_compat : ∀ n m, fm n =ᵐ[μ.restrict (U n ∩ U m)] fm m := by
    intro n m
    have hn : fm n =ᵐ[μ.restrict (U n ∩ U m)] f n :=
      ae_restrict_of_ae_restrict_of_subset (s := U n ∩ U m) (t := U n)
        Set.inter_subset_left (hfm_local n)
    have hm : fm m =ᵐ[μ.restrict (U n ∩ U m)] f m :=
      ae_restrict_of_ae_restrict_of_subset (s := U n ∩ U m) (t := U m)
        Set.inter_subset_right (hfm_local m)
    exact hn.trans ((hcompat n m).trans hm.symm)
  rcases exists_measurable_ae_glue μ U fm hU hfm hcover hfm_compat with ⟨g, hg, hglue⟩
  refine ⟨g, hg, fun n ↦ (hglue n).trans (hfm_local n)⟩

end Normed

section NestedChart

open SteklovLean.ChartLocalH2
open SteklovLean.WeakDeriv
open SteklovLean.ClosableManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- An atlas-local witness itself selects and glues weak representatives along any nested
compact exhaustion of one chart domain. No local derivative family or overlap equality is an
input: both are obtained from the compact-local witnesses and weak uniqueness. The result is
still coordinate-side; cross-chart Jacobian and Christoffel transport are separate. -/
theorem HasWeightedChartH2OnDomain.exists_glued_representatives_on_exhaustion
    {weakMu mu0 mu1 mu2 : Measure E} [IsFiniteMeasureOnCompacts weakMu]
    {x0 : M} {h : M → ℝ} {U : Set E}
    (Hh : HasWeightedChartH2OnDomain I weakMu mu0 mu1 mu2 x0 h U)
    (K : ℕ → Set E) (hK : ∀ n, IsCompact (K n)) (hKU : ∀ n, K n ⊆ U)
    (hmono : Monotone K) (hcover : ∀ x : E, ∃ n, x ∈ interior (K n)) :
    ∃ D₁ : ℕ → E → E → ℝ, ∃ D₂ : ℕ → E → E → E → ℝ,
    ∃ G₁ : E → E → ℝ, ∃ G₂ : E → E → E → ℝ,
      (∀ n v w, HasWeakSecondLineDerivAtOnLocallyL2 weakMu (chartRep I x0 h)
        (D₁ n v) (D₂ n v w) v w (K n)) ∧
      (∀ v, Measurable (G₁ v)) ∧ (∀ v w, Measurable (G₂ v w)) ∧
      (∀ n v, G₁ v =ᵐ[weakMu.restrict (interior (K n))] D₁ n v) ∧
      (∀ n v w, G₂ v w =ᵐ[weakMu.restrict (interior (K n))] D₂ n v w) := by
  have hlocal : ∀ n, ∃ D₁n : E → E → ℝ, ∃ D₂n : E → E → E → ℝ,
      ∀ v w, HasWeakSecondLineDerivAtOnLocallyL2 weakMu (chartRep I x0 h)
        (D₁n v) (D₂n v w) v w (K n) := by
    intro n
    rcases Hh (hK n) (hKU n) with ⟨D₁n, D₂n, _, _, _, hw⟩
    exact ⟨D₁n, D₂n, hw⟩
  choose D₁ D₂ hweak using hlocal
  have hcompat₁ : ∀ v n m,
      D₁ n v =ᵐ[weakMu.restrict (interior (K n) ∩ interior (K m))] D₁ m v := by
    intro v n m
    rcases le_total n m with hnm | hmn
    · have hu := ((hweak n v 0).unique_on_interior
        ((hweak m v 0).restrict (hmono hnm))).1
      apply (ae_restrict_iff' ((measurableSet_interior).inter measurableSet_interior)).2
      filter_upwards [hu] with x hx hxin
      exact hx hxin.1
    · have hu := ((hweak m v 0).unique_on_interior
        ((hweak n v 0).restrict (hmono hmn))).1
      apply (ae_restrict_iff' ((measurableSet_interior).inter measurableSet_interior)).2
      filter_upwards [hu] with x hx hxin
      exact (hx hxin.2).symm
  have hcompat₂ : ∀ v w n m,
      D₂ n v w =ᵐ[weakMu.restrict (interior (K n) ∩ interior (K m))] D₂ m v w := by
    intro v w n m
    rcases le_total n m with hnm | hmn
    · have hu := ((hweak n v w).unique_on_interior
        ((hweak m v w).restrict (hmono hnm))).2
      apply (ae_restrict_iff' ((measurableSet_interior).inter measurableSet_interior)).2
      filter_upwards [hu] with x hx hxin
      exact hx hxin.1
    · have hu := ((hweak m v w).unique_on_interior
        ((hweak n v w).restrict (hmono hmn))).2
      apply (ae_restrict_iff' ((measurableSet_interior).inter measurableSet_interior)).2
      filter_upwards [hu] with x hx hxin
      exact (hx hxin.2).symm
  have hmeas₁ : ∀ v n,
      AEStronglyMeasurable (D₁ n v) (weakMu.restrict (interior (K n))) := by
    intro v n
    have hm := ((hweak n v 0).2 (K n) (hK n) subset_rfl).2.1.aestronglyMeasurable
    exact hm.mono_measure (Measure.restrict_mono_set weakMu interior_subset)
  have hmeas₂ : ∀ v w n,
      AEStronglyMeasurable (D₂ n v w) (weakMu.restrict (interior (K n))) := by
    intro v w n
    have hm := ((hweak n v w).2 (K n) (hK n) subset_rfl).2.2.aestronglyMeasurable
    exact hm.mono_measure (Measure.restrict_mono_set weakMu interior_subset)
  have hglue₁ : ∀ v, ∃ g : E → ℝ, Measurable g ∧
      ∀ n, g =ᵐ[weakMu.restrict (interior (K n))] D₁ n v := by
    intro v
    exact exists_measurable_ae_glue_of_restrict weakMu (fun n ↦ interior (K n))
      (fun n ↦ D₁ n v) (fun _ ↦ measurableSet_interior) (hmeas₁ v) hcover
      (hcompat₁ v)
  choose G₁ hG₁meas hG₁eq using hglue₁
  have hglue₂ : ∀ v w, ∃ g : E → ℝ, Measurable g ∧
      ∀ n, g =ᵐ[weakMu.restrict (interior (K n))] D₂ n v w := by
    intro v w
    exact exists_measurable_ae_glue_of_restrict weakMu (fun n ↦ interior (K n))
      (fun n ↦ D₂ n v w) (fun _ ↦ measurableSet_interior) (hmeas₂ v w) hcover
      (hcompat₂ v w)
  choose G₂ hG₂meas hG₂eq using hglue₂
  exact ⟨D₁, D₂, G₁, G₂, hweak, hG₁meas, hG₂meas,
    (fun n v ↦ hG₁eq v n), (fun n v w ↦ hG₂eq v w n)⟩

end NestedChart

end SteklovLean.WeakRepresentativeGluing

section AxiomCheck

/-- info: 'SteklovLean.WeakRepresentativeGluing.exists_measurable_ae_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakRepresentativeGluing.exists_measurable_ae_glue

/-- info: 'SteklovLean.WeakRepresentativeGluing.exists_measurable_ae_glue_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakRepresentativeGluing.exists_measurable_ae_glue_of_restrict

/-- info: 'SteklovLean.WeakRepresentativeGluing.HasWeightedChartH2OnDomain.exists_glued_representatives_on_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakRepresentativeGluing.HasWeightedChartH2OnDomain.exists_glued_representatives_on_exhaustion

end AxiomCheck
