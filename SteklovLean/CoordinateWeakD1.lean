module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.WeakCotangentCountableL2
public import SteklovLean.ImmersionCoordinateGradient

@[expose] public section

/-!
# The weak first derivative of an ambient coordinate is its genuine differential

This module closes the semantic first-order bridge for ambient coordinate functions.  A selected
chart coefficient is assumed only to satisfy the local weak directional identity.  The actual
`C²` coordinate supplies a second, classical weak witness; weak uniqueness identifies the two
almost everywhere.  The chart density transports those scalar identities to the one manifold
measure, and the chart reading of the glued field reconstructs the genuine intrinsic covector.

No equality between the weak and classical representatives is an input.  The measurable-set
premise below is retained because the existing chartwise carrier deliberately has no measurable
structure on the dependent cotangent total space.  Second derivatives, completion and the
Laplacian remain outside this module.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ENNReal ContDiff

noncomputable section

namespace SteklovLean.CoordinateWeakD1

open SteklovLean
open SteklovLean.ClosableManifold
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionCoordinateGradient
open SteklovLean.ImmersionInducedMetric
open SteklovLean.SecondOrderPre
open SteklovLean.RiemannianGradient
open SteklovLean.MS
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.WeakCotangentCountableL2
open SteklovLean.WeakCotangentGluing
open SteklovLean.WeakCotangentRiemannian
open SteklovLean.WeakCotangentTransition
open SteklovLean.WeakDeriv
open SteklovLean.RegularEndCoordinateGlobalAssembly

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (b : Module.Basis (Fin 2) ℝ E)

/-- The open manifold patch read by the chart at `c` over a selected open model subset `V`. -/
def chartPatch (c : M) (V : Set E) : Set M :=
  (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' V

/-- Reconstructing a covector from its readings on a chart basis gives the original covector. -/
theorem chartCovector_basisReadings_eq (c p : M)
    (hp : p ∈ (extChartAt I c).source) (η : TangentSpace I p →L[ℝ] ℝ) :
    chartCovector I c p
      (basisCovector b (fun j ↦ η (SteklovLean.chartFrameFib I c p (b j)))) = η := by
  have hbasis : basisCovector b
      (fun j ↦ η (SteklovLean.chartFrameFib I c p (b j))) =
        η.comp (SteklovLean.chartFrame I c p : E →L[ℝ] TangentSpace I p) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [basisCovector_apply]
    calc
      ∑ j, η (SteklovLean.chartFrameFib I c p (b j)) * b.coord j v =
          ∑ j, b.repr v j * η (SteklovLean.chartFrameFib I c p (b j)) := by
            apply Finset.sum_congr rfl
            intro j _
            simp only [Module.Basis.coord_apply]
            ring
      _ = η (∑ j, b.repr v j • SteklovLean.chartFrameFib I c p (b j)) := by
            rw [map_sum]
            simp only [map_smul]
            rfl
      _ = η (SteklovLean.chartFrameFib I c p v) := by
            congr 1
            change ∑ j, b.repr v j • SteklovLean.chartFrame I c p (b j) =
              SteklovLean.chartFrame I c p v
            simp_rw [← (SteklovLean.chartFrame I c p).map_smul]
            rw [← map_sum, b.sum_repr]
      _ = (η.comp (SteklovLean.chartFrame I c p : E →L[ℝ] TangentSpace I p)) v := rfl
  rw [hbasis]
  ext X
  unfold chartCovector
  simp only [ContinuousLinearMap.comp_apply]
  let xE : E := ImmersionPullbackMetric.tangentModelEquiv (I := I) p X
  change η (SteklovLean.chartFrame I c p ((tangentCoordChange I p c p) xE)) = η X
  rw [SteklovLean.chartFrame_apply]
  rw [tangentCoordChange_comp (I := I)
    (h := ⟨⟨mem_extChartAt_source p, hp⟩, mem_extChartAt_source p⟩)]
  rw [tangentCoordChange_self (I := I) (mem_extChartAt_source p)]
  rfl

/-- On an honest chart-model point, the classical chart derivative is the genuine intrinsic
differential evaluated on the corresponding chart frame. -/
theorem fderiv_chartRep_immersionCoordinate_eq_coordinateDifferential_chartFrame
    (F : C2Immersion (M := M) I) (i : Fin 3) (c : M) {y : E}
    (hy : y ∈ chartU I c) (v : E) :
    fderiv ℝ (chartRep I c (F.immersionCoordinate i)) y v =
      coordinateDifferential F i ((extChartAt I c).symm y)
        (SteklovLean.chartFrame I c ((extChartAt I c).symm y) v) := by
  let u := F.immersionCoordinate i
  have hu : MDifferentiable I 𝓘(ℝ, ℝ) u :=
    (F.immersionCoordinate_contMDiff_two i).mdifferentiable (by norm_num)
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    have htarget := (extChartAt I c).map_target (chartU_subset_target I c hy)
    rwa [extChartAt_source] at htarget
  have hy' : extChartAt I c ((extChartAt I c).symm y) = y :=
    (extChartAt I c).right_inv (chartU_subset_target I c hy)
  calc
    fderiv ℝ (chartRep I c u) y v =
        fderiv ℝ (u ∘ (extChartAt I c).symm) y v := by
          rw [fderiv_chartRep I c u hy]
    _ = fderivWithin ℝ (u ∘ (extChartAt I c).symm) (range I) y v := by
          rw [fderivWithin_of_mem_nhds (range_mem_nhds_of_mem_chartU I hy)]
    _ = mvfderiv I u ((extChartAt I c).symm y)
        (SteklovLean.chartFrame I c ((extChartAt I c).symm y) v) := by
          simpa only [hy'] using
            (ChartDerivComp.fderivWithin_comp_chart_apply I hp (hu _) v)
    _ = coordinateDifferential F i ((extChartAt I c).symm y)
        (SteklovLean.chartFrame I c ((extChartAt I c).symm y) v) := rfl

/-- The genuine classical derivative is independently a compact-locally-`L²` weak derivative
on every open model patch contained in the honest chart region. -/
theorem actualCoordinate_hasWeakLineDerivAtOnLocallyL2
    (F : C2Immersion (M := M) I) (i : Fin 3) (c : M) {V : Set E}
    (hV : IsOpen V) (hVsub : V ⊆ chartU I c) (j : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2 mu
      (chartRep I c (F.immersionCoordinate i))
      (fun y ↦ fderiv ℝ (chartRep I c (F.immersionCoordinate i)) y (b j))
      (b j) V := by
  let u := F.immersionCoordinate i
  have hu1 : ContMDiff I 𝓘(ℝ, ℝ) 1 u :=
    (F.immersionCoordinate_contMDiff_two i).of_le (by norm_num)
  have hmdiff : MDifferentiable I 𝓘(ℝ, ℝ) u := hu1.mdifferentiable (by norm_num)
  have hcontGrad : HasContGrad I u := ContGrad.hasContGrad_of_contMDiff I hu1
  refine ⟨hasWeakLineDerivAtOn_of_differentiableOn (μ := mu) hV (b j)
    (fun y hy ↦ differentiableAt_chartRep I c hmdiff (hVsub hy))
    ((continuousOn_chartRep I c hmdiff).mono hVsub)
    ((continuousOn_fderiv_chartRep I c b j hcontGrad).mono hVsub), ?_⟩
  intro K hK hKV
  constructor
  · exact memLp_restrict_compact_of_continuousOn hK
      ((continuousOn_chartRep I c hmdiff).mono (hKV.trans hVsub))
  · exact memLp_restrict_compact_of_continuousOn hK
      ((continuousOn_fderiv_chartRep I c b j hcontGrad).mono (hKV.trans hVsub))

/-- One selected scalar weak chart coefficient agrees, under the genuine weighted manifold
measure, with the corresponding reading of the actual coordinate differential. -/
theorem weakCoefficient_eq_actual_ae_manifoldPatch
    (rho : M → ℝ) (delta : ℝ)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E)
    (G : ChartwiseMeasurableCotangentField I (MS.mu1 I mu b rho delta) b centres
      (fun n ↦ chartPatch I (centres n) (V n)))
    (n : ℕ) (j : Fin 2) (hV : IsOpen (V n)) (hVsub : V n ⊆ chartU I (centres n))
    (hselected : HasWeakLineDerivAtOnLocallyL2 mu
      (chartRep I (centres n) (F.immersionCoordinate i))
      (fun y ↦ G.coeff n j ((extChartAt I (centres n)).symm y))
      (b j) (V n))
    (hmeas : MeasurableSet {p : M | p ∈ chartPatch I (centres n) (V n) →
      G.coeff n j p = coordinateDifferential F i p
        (SteklovLean.chartFrameFib I (centres n) p (b j))}) :
    G.coeff n j =ᵐ[(MS.mu1 I mu b rho delta).restrict
      (chartPatch I (centres n) (V n))]
      fun p ↦ coordinateDifferential F i p
        (SteklovLean.chartFrameFib I (centres n) p (b j)) := by
  let c := centres n
  let U := chartPatch I c (V n)
  let P : M → Prop := fun p ↦ p ∈ U →
    G.coeff n j p = coordinateDifferential F i p
      (SteklovLean.chartFrameFib I c p (b j))
  have hactual := actualCoordinate_hasWeakLineDerivAtOnLocallyL2
    I mu b F i c hV hVsub j
  have hraw : ∀ᵐ y ∂mu, y ∈ V n →
      G.coeff n j ((extChartAt I c).symm y) =
        fderiv ℝ (chartRep I c (F.immersionCoordinate i)) y (b j) :=
    hselected.unique_on hV hactual
  have hrawSelf : ∀ᵐ y ∂mu.restrict
      ((extChartAt I c).symm.trans (extChartAt I c)).target,
      P ((extChartAt I c).symm y) := by
    filter_upwards [ae_restrict_of_ae hraw,
      ae_restrict_mem (measurableSet_ext_coord_change_target (I := I) c c)] with y hy hyT
    intro hpU
    have htarget : y ∈ (extChartAt I c).target := ext_coord_change_target_subset c c hyT
    have hright : extChartAt I c ((extChartAt I c).symm y) = y :=
      (extChartAt I c).right_inv htarget
    have hyV : y ∈ V n := by
      have := hpU.2
      change extChartAt I c ((extChartAt I c).symm y) ∈ V n at this
      rwa [hright] at this
    calc
      G.coeff n j ((extChartAt I c).symm y) =
          fderiv ℝ (chartRep I c (F.immersionCoordinate i)) y (b j) := hy hyV
      _ = coordinateDifferential F i ((extChartAt I c).symm y)
          (SteklovLean.chartFrameFib I c ((extChartAt I c).symm y) (b j)) :=
        fderiv_chartRep_immersionCoordinate_eq_coordinateDifferential_chartFrame
          I F i c (hVsub hyV) (b j)
  have hriem : ∀ᵐ p ∂(riemannianMeasure (M := M) I mu b).restrict
      ((chartAt H c).source ∩ (chartAt H c).source), P p :=
    ae_riemannianMeasure_overlap_of_ae_chart I mu b c c hmeas hrawSelf
  have hweighted : ∀ᵐ p ∂(MS.mu1 I mu b rho delta).restrict
      ((chartAt H c).source ∩ (chartAt H c).source), P p := by
    exact (((withDensity_absolutelyContinuous
      (riemannianMeasure (M := M) I mu b) (Pointwise.wt rho (2 * delta + 2))).restrict
        ((chartAt H c).source ∩ (chartAt H c).source)).ae_le hriem)
  have hUS : U ⊆ (chartAt H c).source ∩ (chartAt H c).source := by
    intro p hp
    have hsource : p ∈ (chartAt H c).source := by
      have hext : p ∈ (extChartAt I c).source := hp.1
      rwa [extChartAt_source] at hext
    exact ⟨hsource, hsource⟩
  have hbig : MeasurableSet ((chartAt H c).source ∩ (chartAt H c).source) :=
    (chartAt H c).open_source.measurableSet.inter (chartAt H c).open_source.measurableSet
  have hweighted' : ∀ᵐ p ∂MS.mu1 I mu b rho delta,
      p ∈ (chartAt H c).source ∩ (chartAt H c).source → P p :=
    (ae_restrict_iff' hbig).1 hweighted
  have hUmeas : MeasurableSet U := (isOpen_extChartAt_preimage' c hV).measurableSet
  have hpatch : ∀ᵐ p ∂(MS.mu1 I mu b rho delta).restrict U, P p := by
    filter_upwards [ae_restrict_of_ae hweighted', ae_restrict_mem hUmeas] with p hp hpU
    exact hp (hUS hpU)
  filter_upwards [hpatch, ae_restrict_mem
    (isOpen_extChartAt_preimage' c hV).measurableSet] with p hp hpU
  exact hp hpU

/-- The whole chartwise glued weak field is the genuine differential of the ambient coordinate
almost everywhere.  Equality is derived chart by chart from weak uniqueness and then assembled
through the countable cover. -/
theorem gluedField_ae_eq_coordinateDifferential
    (rho : M → ℝ) (delta : ℝ)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E)
    (G : ChartwiseMeasurableCotangentField I (MS.mu1 I mu b rho delta) b centres
      (fun n ↦ chartPatch I (centres n) (V n)))
    (hV : ∀ n, IsOpen (V n)) (hVsub : ∀ n, V n ⊆ chartU I (centres n))
    (hcover : ∀ p, ∃ n, p ∈ chartPatch I (centres n) (V n))
    (hselected : ∀ n j, HasWeakLineDerivAtOnLocallyL2 mu
      (chartRep I (centres n) (F.immersionCoordinate i))
      (fun y ↦ G.coeff n j ((extChartAt I (centres n)).symm y))
      (b j) (V n))
    (hmeas : ∀ n j, MeasurableSet {p : M |
      p ∈ chartPatch I (centres n) (V n) →
        G.coeff n j p = coordinateDifferential F i p
          (SteklovLean.chartFrameFib I (centres n) p (b j))}) :
    ∀ᵐ p ∂MS.mu1 I mu b rho delta, G.field p = coordinateDifferential F i p := by
  let U : ℕ → Set M := fun n ↦ chartPatch I (centres n) (V n)
  have hlocal : ∀ n, ∀ᵐ p ∂(MS.mu1 I mu b rho delta).restrict (U n),
      G.field p = coordinateDifferential F i p := by
    intro n
    have hc : ∀ j, G.coeff n j =ᵐ[(MS.mu1 I mu b rho delta).restrict (U n)]
        fun p ↦ coordinateDifferential F i p
          (SteklovLean.chartFrameFib I (centres n) p (b j)) := fun j ↦
      weakCoefficient_eq_actual_ae_manifoldPatch I mu b rho delta F i centres V G n j
        (hV n) (hVsub n) (hselected n j) (hmeas n j)
    have hcall : ∀ᵐ p ∂(MS.mu1 I mu b rho delta).restrict (U n), ∀ j,
        G.coeff n j p = coordinateDifferential F i p
          (SteklovLean.chartFrameFib I (centres n) p (b j)) := ae_all_iff.2 hc
    filter_upwards [G.chart_reading n, hcall,
      ae_restrict_mem (isOpen_extChartAt_preimage' (centres n) (hV n)).measurableSet]
      with p hread hp hpU
    calc
      G.field p = chartCovector I (centres n) p
          (basisCovector b (fun j ↦ G.coeff n j p)) := hread
      _ = chartCovector I (centres n) p
          (basisCovector b (fun j ↦ coordinateDifferential F i p
            (SteklovLean.chartFrameFib I (centres n) p (b j)))) := by
              congr 2
              funext j
              exact hp j
      _ = coordinateDifferential F i p :=
        chartCovector_basisReadings_eq I b (centres n) p hpU.1 (coordinateDifferential F i p)
  have hlocal' : ∀ n, ∀ᵐ p ∂MS.mu1 I mu b rho delta,
      p ∈ U n → G.field p = coordinateDifferential F i p := fun n ↦
    (ae_restrict_iff' (isOpen_extChartAt_preimage' (centres n) (hV n)).measurableSet).1
      (hlocal n)
  have hall : ∀ᵐ p ∂MS.mu1 I mu b rho delta, ∀ n,
      p ∈ U n → G.field p = coordinateDifferential F i p := ae_all_iff.2 hlocal'
  filter_upwards [hall] with p hp
  obtain ⟨n, hpn⟩ := hcover p
  exact hp n hpn

/-- The coordinate differential is exactly the metric dual of the already constructed genuine
coordinate gradient. -/
theorem coordinateDifferential_eq_metricDualGradient
    (F : C2Immersion (M := M) I) (i : Fin 3) (p : M) :
    coordinateDifferential F i p = pullbackInner F p (coordinateGradient F p i) := by
  ext X
  exact (pullbackInner_coordinateGradient_eq_coordinateDifferential F p i X).symm

/-- The genuine weak first-order package for one ambient coordinate.  It records both semantic
identifications of the glued representative and the global weighted `L²` conclusion obtained
from the finite-end plus compact-core geometry. -/
structure CoordinateWeakD1Package
    (rho : M → ℝ) (delta : ℝ) (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E) where
  glued : ChartwiseMeasurableCotangentField I (MS.mu1 I mu b rho delta) b centres
    (fun n ↦ chartPatch I (centres n) (V n))
  field_ae_eq_coordinateDifferential :
    ∀ᵐ p ∂MS.mu1 I mu b rho delta, glued.field p = coordinateDifferential F i p
  field_ae_eq_metricDualGradient :
    ∀ᵐ p ∂MS.mu1 I mu b rho delta,
      glued.field p = pullbackInner F p (coordinateGradient F p i)
  weakNorm_memLp : MemLp (intrinsicCotangentNorm (I := I) glued.field) 2
    (MS.mu1 I mu b rho delta)
  actualDfNorm_memLp : MemLp (Pointwise.dfNorm I (F.immersionCoordinate i)) 2
    (MS.mu1 I mu b rho delta)

/-- Finite literal regular ends plus a compact core upgrade the semantic chartwise gluing result
to a genuinely global weak-`D1` package.  Neither representative equality nor weighted
integrability is assumed. -/
noncomputable def coordinateWeakD1PackageOfFiniteLiteralGraphEnds
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (rho : M → ℝ) (delta : ℝ) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E)
    (G : ChartwiseMeasurableCotangentField I (MS.mu1 I mu b rho delta) b centres
      (fun n ↦ chartPatch I (centres n) (V n)))
    (hV : ∀ n, IsOpen (V n)) (hVsub : ∀ n, V n ⊆ chartU I (centres n))
    (hchartCover : ∀ p, ∃ n, p ∈ chartPatch I (centres n) (V n))
    (hselected : ∀ n j, HasWeakLineDerivAtOnLocallyL2 mu
      (chartRep I (centres n) (F.immersionCoordinate i))
      (fun y ↦ G.coeff n j ((extChartAt I (centres n)).symm y))
      (b j) (V n))
    (hmeas : ∀ n j, MeasurableSet {p : M |
      p ∈ chartPatch I (centres n) (V n) →
        G.coeff n j p = coordinateDifferential F i p
          (SteklovLean.chartFrameFib I (centres n) p (b j))})
    {kappa : Type*} [Fintype kappa]
    (D : kappa → LiteralRegularGraphEndDatum I mu b rho cov hE F)
    {K : Set M} (hK : IsCompact K)
    (hendCover : ∀ q : Fin 3, K ∪ ⋃ e : kappa, ((D e).transport q).endSet = Set.univ)
    (hdelta : delta ∈ Ioo (-3 : ℝ) (-2 : ℝ)) :
    CoordinateWeakD1Package I mu b rho delta F i centres V := by
  have hsemantic : ∀ᵐ p ∂MS.mu1 I mu b rho delta,
      G.field p = coordinateDifferential F i p :=
    gluedField_ae_eq_coordinateDifferential I mu b rho delta F i centres V G
      hV hVsub hchartCover hselected hmeas
  have hmetric : ∀ᵐ p ∂MS.mu1 I mu b rho delta,
      G.field p = pullbackInner F p (coordinateGradient F p i) := by
    filter_upwards [hsemantic] with p hp
    rw [hp, coordinateDifferential_eq_metricDualGradient I F i p]
  have hactual : MemLp (Pointwise.dfNorm I (F.immersionCoordinate i)) 2
      (MS.mu1 I mu b rho delta) :=
    immersionCoordinate_dfNorm_memLp_two_of_finiteLiteralGraphEnds
      I mu b rho delta hrho hrhop cov hE hcov F D hK hendCover hdelta i
  have hnorm : intrinsicCotangentNorm (I := I) G.field =ᵐ[MS.mu1 I mu b rho delta]
      Pointwise.dfNorm I (F.immersionCoordinate i) := by
    filter_upwards [hsemantic] with p hp
    unfold intrinsicCotangentNorm Pointwise.dfNorm
    rw [hp]
    rfl
  exact
    { glued := G
      field_ae_eq_coordinateDifferential := hsemantic
      field_ae_eq_metricDualGradient := hmetric
      weakNorm_memLp := (memLp_congr_ae hnorm).2 hactual
      actualDfNorm_memLp := hactual }

end SteklovLean.CoordinateWeakD1

section AxiomCheck

/-- info: 'SteklovLean.CoordinateWeakD1.chartCovector_basisReadings_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD1.chartCovector_basisReadings_eq

/-- info: 'SteklovLean.CoordinateWeakD1.actualCoordinate_hasWeakLineDerivAtOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD1.actualCoordinate_hasWeakLineDerivAtOnLocallyL2

/-- info: 'SteklovLean.CoordinateWeakD1.weakCoefficient_eq_actual_ae_manifoldPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD1.weakCoefficient_eq_actual_ae_manifoldPatch

/-- info: 'SteklovLean.CoordinateWeakD1.gluedField_ae_eq_coordinateDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD1.gluedField_ae_eq_coordinateDifferential

/-- info: 'SteklovLean.CoordinateWeakD1.coordinateDifferential_eq_metricDualGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD1.coordinateDifferential_eq_metricDualGradient

/-- info: 'SteklovLean.CoordinateWeakD1.coordinateWeakD1PackageOfFiniteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD1.coordinateWeakD1PackageOfFiniteLiteralGraphEnds

end AxiomCheck
