module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.WeakCotangentGluing
public import SteklovLean.WeightedL2
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Riemannian-measure and weighted `L²` layer for glued weak cotangents

The raw weak identities live under model Haar measure.  This module transports measurable
almost-everywhere predicates on an actual chart overlap to the one named Riemannian measure,
using the proved positive chart density and chart-pullback formula.  It then records the
intrinsic dual norm of the already glued cotangent field, proves its chart invariance, and
assembles finitely many local weighted `L²` bounds into a global bound.

There is no second-derivative or strong-Sobolev promotion here.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ENNReal

noncomputable section

namespace SteklovLean.WeakCotangentRiemannian

set_option linter.unusedSectionVars false

open SteklovLean
open SteklovLean.WeakCotangentTransition
open SteklovLean.WeakCotangentGluing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

section MeasureTransfer

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The named Riemannian measure restricted to a two-chart overlap is exactly the chart inverse
pushforward of the positive Riemannian-density measure restricted to the corresponding model
overlap. -/
theorem riemannianMeasure_restrict_overlap_eq_map
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) (x x' : M) :
    (riemannianMeasure (M := M) I μ b).restrict
        ((chartAt H x).source ∩ (chartAt H x').source) =
      Measure.map (extChartAt I x).symm
        ((μ.withDensity (riemannianChartDensity I b x)).restrict
          ((extChartAt I x').symm.trans (extChartAt I x)).target) := by
  let S : Set M := (chartAt H x).source ∩ (chartAt H x').source
  have hSx : S ⊆ (chartAt H x).source := inter_subset_left
  calc
    (riemannianMeasure (M := M) I μ b).restrict S =
        ((riemannianMeasure (M := M) I μ b).restrict
          (chartAt H x).source).restrict S := by
            rw [Measure.restrict_restrict_of_subset hSx]
    _ = ((chartPullback I x
          (μ.withDensity (riemannianChartDensity I b x))).restrict
            (chartAt H x).source).restrict S := by
          rw [riemannianMeasure_restrict I μ b x, ← chartPullback_eq]
    _ = (chartPullback I x
          (μ.withDensity (riemannianChartDensity I b x))).restrict S := by
          rw [Measure.restrict_restrict_of_subset hSx]
    _ = _ := by
      simpa only [S] using
        (restrict_chartPullback (I := I) x x'
          (μ.withDensity (riemannianChartDensity I b x)))

/-- A measurable a.e. assertion under raw Haar measure on a genuine chart overlap remains true
under the single intrinsic Riemannian measure on the manifold overlap.  Positivity is not an
extra premise: absolute continuity follows from the actual Riemannian chart density. -/
theorem ae_riemannianMeasure_overlap_of_ae_chart
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (x x' : M) {P : M → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ z ∂μ.restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target,
        P ((extChartAt I x).symm z)) :
    ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict
      ((chartAt H x).source ∩ (chartAt H x').source), P p := by
  let T : Set E := ((extChartAt I x').symm.trans (extChartAt I x)).target
  let ν : Measure E := μ.withDensity (riemannianChartDensity I b x)
  have hdens : ∀ᵐ z ∂ν.restrict T, P ((extChartAt I x).symm z) := by
    exact ((withDensity_absolutelyContinuous μ
      (riemannianChartDensity I b x)).restrict T).ae_le h
  have hT : T ⊆ (extChartAt I x).target := ext_coord_change_target_subset x x'
  have hpull : ∀ᵐ z ∂ν.restrict T, P (chartPull I x z) := by
    filter_upwards [hdens, ae_restrict_mem (measurableSet_ext_coord_change_target
      (I := I) x x')] with z hz hzT
    rw [chartPull_eqOn x (hT hzT)]
    exact hz
  have hmapPull : ∀ᵐ p ∂Measure.map (chartPull I x) (ν.restrict T), P p :=
    (ae_map_iff (measurable_chartPull x).aemeasurable hP).2 hpull
  have hmaps : Measure.map (chartPull I x) (ν.restrict T) =
      Measure.map (extChartAt I x).symm (ν.restrict T) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (measurableSet_ext_coord_change_target
      (I := I) x x')] with z hz
    exact chartPull_eqOn x (hT hz)
  have hmap : ∀ᵐ p ∂Measure.map (extChartAt I x).symm (ν.restrict T), P p := by
    rw [← hmaps]
    exact hmapPull
  rw [riemannianMeasure_restrict_overlap_eq_map I μ b x x']
  simpa only [ν, T] using hmap

/-- Direct Paper-shaped first-derivative consumer: weak uniqueness supplies the coordinate
almost-everywhere equality, Piola turns it into the clean principal cotangent law, and the chart
density transports that statement to the unique Riemannian measure.  Measurability of the
displayed equality set is retained explicitly because weak representatives are only selected up
to null sets. -/
theorem weakFirst_eq_principal_ae_riemannianOverlap
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g : Fin 2 → E → ℝ) (Dtarget DtwoTarget DtwoSource : E → ℝ) (i j : Fin 2)
    {K : Set E}
    (hTarget : WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I x q)
      Dtarget DtwoTarget (b i) (b j) K)
    (hSource : WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (ClosableManifold.chartRep I x q)
      (fullTransformedFirst (I := I) b x x' (b i) (ClosableManifold.chartRep I x' q) g)
      DtwoSource (b i) (b j) K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (hmeas : MeasurableSet {p : M |
      (extChartAt I x p ∈ interior K →
        Dtarget (extChartAt I x p) =
          transformedFirstPrincipal (I := I) b x x' (b i) g (extChartAt I x p))}) :
    ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict
      ((chartAt H x).source ∩ (chartAt H x').source),
      extChartAt I x p ∈ interior K →
        Dtarget (extChartAt I x p) =
          transformedFirstPrincipal (I := I) b x x' (b i) g (extChartAt I x p) := by
  apply ae_riemannianMeasure_overlap_of_ae_chart I μ b x x' hmeas
  have hcoord := WeakCotangentGluing.weakFirst_eq_transformedFirstPrincipal_ae
    I μ b x x' q g Dtarget DtwoTarget DtwoSource i j hTarget hSource hKoverlap hKint
  filter_upwards [hcoord, ae_restrict_mem
    (measurableSet_ext_coord_change_target (I := I) x x')] with z hz hzT hzK
  have hright : extChartAt I x ((extChartAt I x).symm z) = z :=
    (extChartAt I x).right_inv (ext_coord_change_target_subset x x' hzT)
  rw [hright] at hzK
  simpa only [hright] using hz hzK

end MeasureTransfer

section Norm

variable {ι : Type*} [Fintype ι]

/-- The intrinsic dual norm of a cotangent field. -/
def intrinsicCotangentNorm (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (p : M) : ℝ :=
  ‖G p‖

/-- The chart formula is the norm of the actual intrinsic covector reconstructed from its model
coefficients.  In particular this is not the norm of the raw coefficient vector in an arbitrary
model norm. -/
theorem intrinsicCotangentNorm_chart_formula (b : Module.Basis ι ℝ E)
    (c p : M) (a : ι → ℝ) :
    intrinsicCotangentNorm (I := I) (fun q ↦
      chartCovector I c q (basisCovector b a)) p =
        ‖chartCovector I c p (basisCovector b a)‖ := rfl

/-- The intrinsic dual norm is unchanged by the genuine cotangent coordinate-change law. -/
theorem norm_chartCovector_eq_of_coordChange
    {c c' p : M} (hp : p ∈ (extChartAt I c).source)
    (hp' : p ∈ (extChartAt I c').source) {ξ ξ' : E →L[ℝ] ℝ}
    (hξ : ξ' = ξ.comp (tangentCoordChange I c' c p)) :
    ‖chartCovector I c' p ξ'‖ = ‖chartCovector I c p ξ‖ := by
  rw [chartCovector_eq_of_coordChange I hp hp' hξ]

end Norm

section WeightedAssembly

variable (μ : Measure E) [μ.IsAddHaarMeasure]
  (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (δ : ℝ)

/-- The norm of a chartwise glued field agrees a.e. with the norm computed from every local
intrinsic chart representative. -/
theorem ChartwiseMeasurableCotangentField.intrinsicNorm_ae_eq_local
    (centres : ℕ → M) (U : ℕ → Set M)
    (G : ChartwiseMeasurableCotangentField I
      (weightedMeasure (M := M) I μ b rho δ) b centres U) (n : ℕ) :
    intrinsicCotangentNorm (I := I) G.field =ᵐ[
      (weightedMeasure (M := M) I μ b rho δ).restrict (U n)]
      fun p ↦ ‖localCotangentField I b (centres n) (G.coeff n) p‖ := by
  filter_upwards [G.chart_reading n] with p hp
  exact congrArg norm hp

/-- A finite measurable cover assembles local weighted `L²` bounds for one actual glued
cotangent norm into a global weighted `L²` bound.  Global integrability is concluded, not
assumed; only global a.e.-strong measurability of the scalar norm and the finite local bounds are
inputs. -/
theorem ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_finiteCover
    (centres : ℕ → M) (U : ℕ → Set M)
    (G : ChartwiseMeasurableCotangentField I
      (weightedMeasure (M := M) I μ b rho δ) b centres U)
    (s : Finset ℕ)
    (hcover : (⋃ n ∈ s, U n) = (Set.univ : Set M))
    (hlocal : ∀ n ∈ s, MemLp (intrinsicCotangentNorm (I := I) G.field) 2
      ((weightedMeasure (M := M) I μ b rho δ).restrict (U n))) :
    MemLp (intrinsicCotangentNorm (I := I) G.field) 2
      (weightedMeasure (M := M) I μ b rho δ) := by
  have hmeasUnion : AEStronglyMeasurable (intrinsicCotangentNorm (I := I) G.field)
      ((weightedMeasure (M := M) I μ b rho δ).restrict
        (⋃ n : {n // n ∈ s}, U n.1)) := by
    exact AEStronglyMeasurable.iUnion (fun n ↦ (hlocal n.1 n.2).aestronglyMeasurable)
  have hsets : (⋃ n : {n // n ∈ s}, U n.1) = (⋃ n ∈ s, U n) := by
    ext p
    simp
  have hmeas : AEStronglyMeasurable (intrinsicCotangentNorm (I := I) G.field)
      (weightedMeasure (M := M) I μ b rho δ) := by
    rw [hsets, hcover] at hmeasUnion
    simpa only [Measure.restrict_univ] using hmeasUnion
  apply (memLp_two_iff_integrable_sq hmeas).2
  have hiAux : ∀ t : Finset ℕ,
      (∀ n ∈ t, MemLp (intrinsicCotangentNorm (I := I) G.field) 2
        ((weightedMeasure (M := M) I μ b rho δ).restrict (U n))) →
      IntegrableOn (fun p ↦ intrinsicCotangentNorm (I := I) G.field p ^ 2)
        (⋃ n ∈ t, U n) (weightedMeasure (M := M) I μ b rho δ) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [IntegrableOn]
    | @insert n t hn ih =>
        intro ht
        rw [Finset.set_biUnion_insert]
        have hfirst : IntegrableOn
            (fun p ↦ intrinsicCotangentNorm (I := I) G.field p ^ 2) (U n)
            (weightedMeasure (M := M) I μ b rho δ) :=
          (ht n (Finset.mem_insert_self n t)).integrable_sq
        have hrest : IntegrableOn
            (fun p ↦ intrinsicCotangentNorm (I := I) G.field p ^ 2)
            (⋃ m ∈ t, U m) (weightedMeasure (M := M) I μ b rho δ) :=
          ih (fun m hm ↦ ht m (Finset.mem_insert_of_mem hm))
        exact hfirst.union hrest
  have hi : IntegrableOn (fun p ↦ intrinsicCotangentNorm (I := I) G.field p ^ 2)
      (⋃ n ∈ s, U n) (weightedMeasure (M := M) I μ b rho δ) := hiAux s hlocal
  simpa only [hcover, integrableOn_univ] using hi

/-- Equivalent local representatives may be used to verify each finite-cover `L²` premise. -/
theorem ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_local_iff
    (centres : ℕ → M) (U : ℕ → Set M)
    (G : ChartwiseMeasurableCotangentField I
      (weightedMeasure (M := M) I μ b rho δ) b centres U) (n : ℕ) :
    MemLp (intrinsicCotangentNorm (I := I) G.field) 2
        ((weightedMeasure (M := M) I μ b rho δ).restrict (U n)) ↔
      MemLp (fun p ↦ ‖localCotangentField I b (centres n) (G.coeff n) p‖) 2
        ((weightedMeasure (M := M) I μ b rho δ).restrict (U n)) :=
  memLp_congr_ae
    (ChartwiseMeasurableCotangentField.intrinsicNorm_ae_eq_local
      I μ b rho δ centres U G n)

end WeightedAssembly

end SteklovLean.WeakCotangentRiemannian

section AxiomCheck

/-- info: 'SteklovLean.WeakCotangentRiemannian.ae_riemannianMeasure_overlap_of_ae_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentRiemannian.ae_riemannianMeasure_overlap_of_ae_chart

/-- info: 'SteklovLean.WeakCotangentRiemannian.norm_chartCovector_eq_of_coordChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentRiemannian.norm_chartCovector_eq_of_coordChange

/-- info: 'SteklovLean.WeakCotangentRiemannian.ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_finiteCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentRiemannian.ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_finiteCover

end AxiomCheck
