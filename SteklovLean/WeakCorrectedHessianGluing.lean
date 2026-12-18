module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.WeakCorrectedHessianTransition
public import SteklovLean.WeakCotangentCountableL2
public import SteklovLean.BilinearHilbertSchmidt

@[expose] public section

/-!
# Countable gluing of weak corrected Hessians

Weak first- and second-coordinate representatives are corrected by the actual induced
Levi--Civita Christoffel coefficient and wrapped into the intrinsic dependent fibre
`T_p M ->L T_p M ->L R`.  Pairwise almost-everywhere compatibility then gives a genuine
countable first-cover field with canonical local readings.

No measurable structure on the total tensor bundle is asserted.  The scalar intrinsic
Hilbert--Schmidt norm is basis independent; its global weighted `L2` membership is assembled
from local `MemLp` facts and an explicit summability hypothesis.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold BigOperators

namespace SteklovLean.WeakCorrectedHessianGluing

open WeakCorrectedHessianTransition
open WeakCotangentTransition
open InducedCorrectedHessianBundle
open CovariantHessianTransition
open ImmersionCoordinates ImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]

/-- The intrinsic local weak corrected Hessian reconstructed from scalar first- and
second-coordinate readings in the chart based at `centre`. -/
def localCorrectedHessian (F : C2Immersion (M := M) I)
    (b : Module.Basis (Fin 2) ℝ E) (centre : M)
    (first : Fin 2 → M → ℝ) (second : Fin 2 → Fin 2 → M → ℝ)
    (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  chartCovariantTwoTensor F centre p
    (correctedChartHessian
      (basisCovector b (fun i ↦ first i p))
      (basisBilinear b (fun i j ↦ second i j p))
      (InducedLeviChristoffelTransition.inducedLeviChristoffel F centre p))

/-- The same local intrinsic tensor when the selected weak coefficients are functions on the
model chart rather than functions on the manifold. -/
def localCorrectedHessianFromChart (F : C2Immersion (M := M) I)
    (b : Module.Basis (Fin 2) ℝ E) (centre : M)
    (first : Fin 2 → E → ℝ) (second : Fin 2 → Fin 2 → E → ℝ)
    (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  localCorrectedHessian F b centre
    (fun i p ↦ first i (extChartAt I centre p))
    (fun i j p ↦ second i j (extChartAt I centre p)) p

/-- The proved weak corrected-coordinate transition gives equality of the actual intrinsic
fibre tensors on a compact interior overlap.  This is still stated in chart measure; the
Riemannian-measure transfer below retains the required measurable-predicate premise. -/
theorem localCorrectedHessianFromChart_eq_ae_of_source
    (F : C2Immersion (M := M) I) (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt mu
      (ClosableManifold.chartRep I x' q) (g i) (h i j) (b i) (b j))
    (hf : MemLp (ClosableManifold.chartRep I x' q) 2 mu)
    (hg : ∀ i, MemLp (g i) 2 mu) (hh : ∀ i j, MemLp (h i j) 2 mu)
    (Htarget : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 mu
      (ClosableManifold.chartRep I x q) (g' i) (h' i j) (b i) (b j) K) :
    ∀ᵐ z ∂mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target,
      z ∈ interior K →
        localCorrectedHessianFromChart F b x g' h' ((extChartAt I x).symm z) =
          localCorrectedHessianFromChart F b x' g h ((extChartAt I x).symm z) := by
  have hcoord := corrected_basisBilinear_inducedLevi_eq_ae_of_source
    F mu b x x' q g g' h h' hK hKoverlap hKint hweak hf hg hh Htarget
  filter_upwards [hcoord,
    ae_restrict_mem (measurableSet_ext_coord_change_target (I := I) x x')] with z hzEq hzT
  intro hzK
  have hzint : z ∈ interior (range I) := hKint (interior_subset hzK)
  have hzInv : z ∈ ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    simpa only [ext_coord_change_source_eq_target (I := I) x' x] using hzT
  have hzInvInt : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range x' x hzInv hzint
  have hwrap := chartCovariantTwoTensor_eq_of_coordChange
    (I := I) F x' x hzInvInt
      (correctedChartHessian
        (basisCovector b (fun i ↦ g i
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (basisBilinear b (fun i j ↦ h i j
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (InducedLeviChristoffelTransition.inducedLeviChristoffel F x'
          ((extChartAt I x).symm z)))
      (correctedChartHessian
        (basisCovector b (fun i ↦ g' i z))
        (basisBilinear b (fun i j ↦ h' i j z))
        (InducedLeviChristoffelTransition.inducedLeviChristoffel F x
          ((extChartAt I x).symm z))) (hzEq hzK)
  have hzx : z ∈ (extChartAt I x).target := ext_coord_change_target_subset x x' hzT
  have hrev :
      ((extChartAt I x').symm.trans (extChartAt I x)).symm z =
        extChartAt I x' ((extChartAt I x).symm z) := rfl
  rw [hrev] at hwrap
  simpa only [localCorrectedHessianFromChart, localCorrectedHessian,
    (extChartAt I x).right_inv hzx, Function.comp_apply] using hwrap

/-- Riemannian-measure form of the preceding intrinsic overlap equality.  As in the proved
first-derivative transfer, measurability of the displayed equality set remains explicit because
independently selected weak representatives are only specified up to null sets. -/
theorem localCorrectedHessianFromChart_eq_ae_riemannianOverlap_of_source
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    (F : C2Immersion (M := M) I) (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt mu
      (ClosableManifold.chartRep I x' q) (g i) (h i j) (b i) (b j))
    (hf : MemLp (ClosableManifold.chartRep I x' q) 2 mu)
    (hg : ∀ i, MemLp (g i) 2 mu) (hh : ∀ i j, MemLp (h i j) 2 mu)
    (Htarget : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 mu
      (ClosableManifold.chartRep I x q) (g' i) (h' i j) (b i) (b j) K)
    (hmeas : MeasurableSet {p : M | extChartAt I x p ∈ interior K →
      localCorrectedHessianFromChart F b x g' h' p =
        localCorrectedHessianFromChart F b x' g h p}) :
    ∀ᵐ p ∂(riemannianMeasure (M := M) I mu b).restrict
        ((chartAt H x).source ∩ (chartAt H x').source),
      extChartAt I x p ∈ interior K →
        localCorrectedHessianFromChart F b x g' h' p =
          localCorrectedHessianFromChart F b x' g h p := by
  apply WeakCotangentRiemannian.ae_riemannianMeasure_overlap_of_ae_chart
    I mu b x x' hmeas
  have hcoord := localCorrectedHessianFromChart_eq_ae_of_source
    F mu b x x' q g g' h h' hK hKoverlap hKint hweak hf hg hh Htarget
  filter_upwards [hcoord,
    ae_restrict_mem (measurableSet_ext_coord_change_target (I := I) x x')] with z hz hzT
  have hzx : z ∈ (extChartAt I x).target := ext_coord_change_target_subset x x' hzT
  simpa only [(extChartAt I x).right_inv hzx] using hz

/-- A countably charted weak covariant-Hessian field.  Only its fibrewise field and canonical
almost-everywhere chart readings are recorded.  In particular this structure does not claim
measurability of a section of a tensor-bundle total space. -/
structure ChartwiseAECovariantHessianField (F : C2Immersion (M := M) I)
    (nu : Measure M) (b : Module.Basis (Fin 2) ℝ E)
    (centres : ℕ → M) (U : ℕ → Set M) where
  field : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ
  firstCoeff : ℕ → Fin 2 → M → ℝ
  secondCoeff : ℕ → Fin 2 → Fin 2 → M → ℝ
  chart_reading : ∀ n, ∀ᵐ p ∂nu.restrict (U n), field p =
    localCorrectedHessian F b (centres n) (firstCoeff n) (secondCoeff n) p

/-- Countably many intrinsic weak corrected Hessians which agree a.e. on every overlap glue by
first-patch selection.  This is dependent-fibre gluing, not a total-space measurability theorem. -/
theorem exists_chartwiseAECovariantHessianField
    (F : C2Immersion (M := M) I) (nu : Measure M)
    (b : Module.Basis (Fin 2) ℝ E) (centres : ℕ → M) (U : ℕ → Set M)
    (first : ℕ → Fin 2 → M → ℝ)
    (second : ℕ → Fin 2 → Fin 2 → M → ℝ)
    (hU : ∀ n, MeasurableSet (U n)) (hcover : ∀ p, ∃ n, p ∈ U n)
    (hcompat : ∀ n m, ∀ᵐ p ∂nu.restrict (U n ∩ U m),
      localCorrectedHessian F b (centres n) (first n) (second n) p =
        localCorrectedHessian F b (centres m) (first m) (second m) p) :
    ∃ G : ChartwiseAECovariantHessianField F nu b centres U,
      G.field = dependentFirstCoverGlue U
        (fun n p ↦ localCorrectedHessian F b (centres n) (first n) (second n) p) hcover := by
  let localF : ∀ (n : ℕ) (p : M),
      TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
    fun n p ↦ localCorrectedHessian F b (centres n) (first n) (second n) p
  let glued := dependentFirstCoverGlue U localF hcover
  have hread : ∀ n, ∀ᵐ p ∂nu.restrict (U n), glued p = localF n p :=
    dependentFirstCoverGlue_ae_eq_restrict nu U localF hU hcover hcompat
  let G : ChartwiseAECovariantHessianField F nu b centres U :=
    { field := glued
      firstCoeff := first
      secondCoeff := second
      chart_reading := hread }
  exact ⟨G, rfl⟩

/-- Any two countable gluings with the same local intrinsic readings agree a.e. globally. -/
theorem ChartwiseAECovariantHessianField.ae_eq_of_local_readings
    (F : C2Immersion (M := M) I) (nu : Measure M)
    (b : Module.Basis (Fin 2) ℝ E) (centres : ℕ → M) (U : ℕ → Set M)
    (hU : ∀ n, MeasurableSet (U n)) (hcover : ∀ p, ∃ n, p ∈ U n)
    (G G' : ChartwiseAECovariantHessianField F nu b centres U)
    (hlocal : ∀ n, ∀ᵐ p ∂nu.restrict (U n),
      localCorrectedHessian F b (centres n) (G.firstCoeff n) (G.secondCoeff n) p =
        localCorrectedHessian F b (centres n) (G'.firstCoeff n) (G'.secondCoeff n) p) :
    ∀ᵐ p ∂nu, G.field p = G'.field p := by
  have hn : ∀ n, ∀ᵐ p ∂nu.restrict (U n), G.field p = G'.field p := by
    intro n
    filter_upwards [G.chart_reading n, G'.chart_reading n, hlocal n] with p hG hG' hloc
    exact hG.trans (hloc.trans hG'.symm)
  have hn' : ∀ n, ∀ᵐ p ∂nu, p ∈ U n → G.field p = G'.field p :=
    fun n ↦ (ae_restrict_iff' (hU n)).1 (hn n)
  have hall : ∀ᵐ p ∂nu, ∀ n, p ∈ U n → G.field p = G'.field p :=
    ae_all_iff.2 hn'
  filter_upwards [hall] with p hp
  obtain ⟨n, hpn⟩ := hcover p
  exact hp n hpn

section IntrinsicNorm

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-- Fibrewise Hilbert--Schmidt norm of an intrinsic covariant two-tensor, computed in the
canonical pointwise choice of an orthonormal two-frame.  No measurability of that choice is
claimed. -/
noncomputable def intrinsicHessianHilbertSchmidtNorm
    (hE : Module.finrank ℝ E = 2)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) (p : M) : ℝ := by
  let frame := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  exact Real.sqrt (∑ i, ∑ j, (G p (frame i) (frame j)) ^ 2)

/-- The intrinsic Hessian Hilbert--Schmidt density is independent of the orthonormal two-frame
used to read it. -/
theorem intrinsicHessianHilbertSchmidtNorm_eq_frame
    (hE : Module.finrank ℝ E = 2)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) (p : M)
    (frame : OrthonormalBasis (Fin 2) ℝ (TangentSpace I p)) :
    intrinsicHessianHilbertSchmidtNorm (I := I) hE G p =
      Real.sqrt (∑ i, ∑ j, (G p (frame i) (frame j)) ^ 2) := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) :=
    FiniteDimensional.complete ℝ (TangentSpace I p)
  let chosen := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  unfold intrinsicHessianHilbertSchmidtNorm
  dsimp only
  congr 1
  exact BilinearHilbertSchmidt.sum_sq_apply_eq_sum_sq_apply (G p) chosen frame

/-- The glued intrinsic Hilbert--Schmidt norm has every local chart reading almost everywhere. -/
theorem ChartwiseAECovariantHessianField.intrinsicNorm_ae_eq_local
    (F : C2Immersion (M := M) I) (nu : Measure M)
    (b : Module.Basis (Fin 2) ℝ E) (hE : Module.finrank ℝ E = 2)
    (centres : ℕ → M) (U : ℕ → Set M)
    (G : ChartwiseAECovariantHessianField F nu b centres U) (n : ℕ) :
    intrinsicHessianHilbertSchmidtNorm (I := I) hE G.field =ᵐ[nu.restrict (U n)]
      intrinsicHessianHilbertSchmidtNorm (I := I) hE
        (localCorrectedHessian F b (centres n) (G.firstCoeff n) (G.secondCoeff n)) := by
  filter_upwards [G.chart_reading n] with p hp
  unfold intrinsicHessianHilbertSchmidtNorm
  dsimp only
  rw [hp]

section WeightedCountableAssembly

variable [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- A countable cover with local weighted `L2` control and summable local square integrals
assembles the intrinsic Hilbert--Schmidt density globally.  The local `MemLp` facts, rather than
a total-space tensor measurability assertion, supply scalar a.e.-strong measurability. -/
theorem ChartwiseAECovariantHessianField.intrinsicNorm_memLp_two_of_countableCover
    (F : C2Immersion (M := M) I) (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (centres : ℕ → M) (U : ℕ → Set M)
    (G : ChartwiseAECovariantHessianField F
      (weightedMeasure (M := M) I mu b rho delta) b centres U)
    (hcover : (⋃ n, U n) = (Set.univ : Set M))
    (hlocal : ∀ n, MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE G.field) 2
      ((weightedMeasure (M := M) I mu b rho delta).restrict (U n)))
    (hsum : Summable fun n ↦
      ∫ p in U n, ‖intrinsicHessianHilbertSchmidtNorm (I := I) hE G.field p ^ 2‖
        ∂(weightedMeasure (M := M) I mu b rho delta)) :
    MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE G.field) 2
      (weightedMeasure (M := M) I mu b rho delta) := by
  let nu := weightedMeasure (M := M) I mu b rho delta
  let N := intrinsicHessianHilbertSchmidtNorm (I := I) hE G.field
  have hmeasUnion : AEStronglyMeasurable N (nu.restrict (⋃ n, U n)) :=
    AEStronglyMeasurable.iUnion (fun n ↦ (hlocal n).aestronglyMeasurable)
  have hmeas : AEStronglyMeasurable N nu := by
    rw [hcover, Measure.restrict_univ] at hmeasUnion
    exact hmeasUnion
  apply (memLp_two_iff_integrable_sq hmeas).2
  have hUnion : IntegrableOn (fun p ↦ N p ^ 2) (⋃ n, U n) nu :=
    integrableOn_iUnion_of_summable_integral_norm
      (fun n ↦ (hlocal n).integrable_sq) hsum
  simpa only [hcover, integrableOn_univ] using hUnion

/-- Estimate-friendly weighted assembly: explicit summable upper bounds suffice for the local
square integrals. -/
theorem ChartwiseAECovariantHessianField.intrinsicNorm_memLp_two_of_countableCover_of_bounds
    (F : C2Immersion (M := M) I) (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (centres : ℕ → M) (U : ℕ → Set M)
    (G : ChartwiseAECovariantHessianField F
      (weightedMeasure (M := M) I mu b rho delta) b centres U)
    (hcover : (⋃ n, U n) = (Set.univ : Set M))
    (hlocal : ∀ n, MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE G.field) 2
      ((weightedMeasure (M := M) I mu b rho delta).restrict (U n)))
    (B : ℕ → ℝ) (hB : Summable B)
    (hbound : ∀ n,
      ∫ p in U n, ‖intrinsicHessianHilbertSchmidtNorm (I := I) hE G.field p ^ 2‖
          ∂(weightedMeasure (M := M) I mu b rho delta) ≤ B n) :
    MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE G.field) 2
      (weightedMeasure (M := M) I mu b rho delta) := by
  have hsum : Summable fun n ↦
      ∫ p in U n, ‖intrinsicHessianHilbertSchmidtNorm (I := I) hE G.field p ^ 2‖
        ∂(weightedMeasure (M := M) I mu b rho delta) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hbound hB
  exact ChartwiseAECovariantHessianField.intrinsicNorm_memLp_two_of_countableCover
    F mu b rho delta hE centres U G hcover hlocal hsum

end WeightedCountableAssembly

end IntrinsicNorm

end SteklovLean.WeakCorrectedHessianGluing

section AxiomCheck

/-- info: 'SteklovLean.WeakCorrectedHessianGluing.localCorrectedHessianFromChart_eq_ae_riemannianOverlap_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCorrectedHessianGluing.localCorrectedHessianFromChart_eq_ae_riemannianOverlap_of_source

/-- info: 'SteklovLean.WeakCorrectedHessianGluing.exists_chartwiseAECovariantHessianField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCorrectedHessianGluing.exists_chartwiseAECovariantHessianField

/-- info: 'SteklovLean.WeakCorrectedHessianGluing.ChartwiseAECovariantHessianField.ae_eq_of_local_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCorrectedHessianGluing.ChartwiseAECovariantHessianField.ae_eq_of_local_readings

/-- info: 'SteklovLean.WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm_eq_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm_eq_frame

/-- info: 'SteklovLean.WeakCorrectedHessianGluing.ChartwiseAECovariantHessianField.intrinsicNorm_memLp_two_of_countableCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCorrectedHessianGluing.ChartwiseAECovariantHessianField.intrinsicNorm_memLp_two_of_countableCover

end AxiomCheck
