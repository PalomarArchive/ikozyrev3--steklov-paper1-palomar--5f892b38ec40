module

public import SteklovLean.RiemannianPoissonHarmonicRellichConormal
public import SteklovLean.RiemannianBoundaryLengthIntegration
public import SteklovLean.FinitePhysicalEnergyCover

@[expose] public section

/-!
# The global conormal mass in one genuine Rellich plateau

This module converts the physical `ds_g` integral on an actual plateau to
the corresponding boundary-parameter integral.  It is the measure-theoretic
bridge needed before summing the finite local reverse Rellich estimates.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPoissonHarmonicRellichMeasure

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryParameter RiemannianBoundaryLength
open RiemannianGlobalBoundaryMeasure
open RiemannianPoissonHarmonicRellichPatch
open HalfSpaceW22SeamClosure
open RiemannianPoissonHarmonicRellichConormal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- The square mass of the global conormal on one physical plateau is the
exact density-weighted square mass in its genuine boundary parameter. -/
theorem LocalizedData.integral_sq_global_conormal_on_plateau
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p)
    (n : Lp ℝ 2 (boundaryMeasure e C metric hb)) :
    let c := C.centres L.base.P.chartIndex
    let z := L.base.P.modelPoint
    let O := interior {q | L.localization.a q = 1}
    let K := parameterDomain e z c ∩ {t | boundaryPoint t ∈ O}
    (∫ x in L.physicalPlateau e, ((n : M → ℝ) x) ^ 2
        ∂boundaryMeasure e C metric hb) =
      ∫ t in K, density e metric z c t *
        ((n : M → ℝ) (physicalPoint e z c t)) ^ 2 := by
  intro c z O K
  let ds := boundaryMeasure e C metric hb
  let U := (chartAt (EuclideanHalfSpace 2) c).source
  let V := L.physicalPlateau e
  let F : M → ℝ := fun x ↦ ((n : M → ℝ) x) ^ 2
  have hV : MeasurableSet V := (L.isOpen_physicalPlateau e).measurableSet
  have hU : MeasurableSet U := (chartAt (EuclideanHalfSpace 2) c).open_source.measurableSet
  have hVU : V ⊆ U := by
    intro x hx
    simpa only [U, V, LocalizedData.physicalPlateau, c, extChartAt_source] using hx.1
  have hF : Integrable F ds := by
    exact (Lp.memLp n).integrable_sq
  have hFV : Integrable (V.indicator F) (ds.restrict U) :=
    (hF.indicator hV).mono_measure Measure.restrict_le_self
  have hlength :=
    RiemannianBoundaryLengthIntegration.integrable_integral_length
      e C metric hb c z L.base.P.modelPoint_mem_frontier (V.indicator F) hFV
  calc
    (∫ x in V, F x ∂ds) =
        ∫ x in U, V.indicator F x ∂ds := by
      rw [← integral_indicator hV, ← integral_indicator hU]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ V
        · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hVU hx)]
        · by_cases hxU : x ∈ U
          · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hxU]
          · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxU]
    _ = ∫ t in parameterDomain e z c,
        density e metric z c t *
          V.indicator F (physicalPoint e z c t) := hlength.2
    _ = ∫ t in K, density e metric z c t *
        F (physicalPoint e z c t) := by
      have hD : MeasurableSet (parameterDomain e z c) :=
        (isOpen_parameterDomain e z c L.base.P.modelPoint_mem_frontier).measurableSet
      have hO : IsOpen O := isOpen_interior
      have hBO : MeasurableSet {t : ℝ | boundaryPoint t ∈ O} :=
        (hO.preimage HalfSpaceWeakTraceOperator.continuous_boundaryPoint).measurableSet
      have hK : MeasurableSet K := hD.inter hBO
      rw [← integral_indicator hD, ← integral_indicator hK]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t ↦ by
        by_cases htD : t ∈ parameterDomain e z c
        · have hiff := L.physicalPoint_mem_physicalPlateau_iff e htD
          by_cases htO : boundaryPoint t ∈ O
          · have htV : physicalPoint e z c t ∈ V := hiff.mpr htO
            have htK : t ∈ K := ⟨htD, htO⟩
            simp only [Set.indicator_of_mem htD,
              Set.indicator_of_mem htV, Set.indicator_of_mem htK]
          · have htV : physicalPoint e z c t ∉ V := fun h ↦ htO (hiff.mp h)
            have htK : t ∉ K := fun h ↦ htO h.2
            simp only [Set.indicator_of_mem htD,
              Set.indicator_of_notMem htV, Set.indicator_of_notMem htK, mul_zero]
        · have htK : t ∉ K := fun ht ↦ htD ht.1
          simp only [Set.indicator_of_notMem htD, Set.indicator_of_notMem htK]

/-- If the local packet carries the global conormal identity, its physical
plateau mass is exactly the inverse-density weighted square of the local
normal flux.  Positivity of the genuine length density justifies the
division. -/
theorem LocalizedData.integral_sq_global_conormal_eq_flux
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p)
    (n : Lp ℝ 2 (boundaryMeasure e C metric hb))
    (hconormal :
      let O := interior {q | L.localization.a q = 1}
      ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O →
        -(∑ j, RiemannianChartFlux.fluxCoeff (I e)
            (RiemannianFullChartAffineWeakJet.halfSpaceBasis e)
            (C.centres L.base.P.chartIndex) 0 j
              (physicalPoint e L.base.P.modelPoint
                (C.centres L.base.P.chartIndex) t) *
              L.localization.packet.firstTrace j t) =
          density e metric L.base.P.modelPoint
              (C.centres L.base.P.chartIndex) t *
            (n : M → ℝ) (physicalPoint e L.base.P.modelPoint
              (C.centres L.base.P.chartIndex) t)) :
    let c := C.centres L.base.P.chartIndex
    let z := L.base.P.modelPoint
    let O := interior {q | L.localization.a q = 1}
    let K := parameterDomain e z c ∩ {t | boundaryPoint t ∈ O}
    (∫ x in L.physicalPlateau e, ((n : M → ℝ) x) ^ 2
        ∂boundaryMeasure e C metric hb) =
      ∫ t in K,
        (-(∑ j, RiemannianChartFlux.fluxCoeff (I e)
            (RiemannianFullChartAffineWeakJet.halfSpaceBasis e) c 0 j
              (physicalPoint e z c t) *
              L.localization.packet.firstTrace j t)) ^ 2 /
          density e metric z c t := by
  intro c z O K
  rw [SteklovLean.RiemannianPoissonHarmonicRellichMeasure.LocalizedData.integral_sq_global_conormal_on_plateau
    e metric C hb L n]
  have hK : MeasurableSet K :=
    (isOpen_parameterDomain e z c L.base.P.modelPoint_mem_frontier).measurableSet.inter
      ((isOpen_interior.preimage
        HalfSpaceWeakTraceOperator.continuous_boundaryPoint).measurableSet)
  apply setIntegral_congr_ae hK
  filter_upwards [hconormal] with t ht
  intro htK
  have hρ : density e metric z c t ≠ 0 :=
    (density_pos e metric z c htK.1).ne'
  have hflux := ht htK.2
  rw [hflux]
  dsimp only [c, z] at hρ ⊢
  field_simp

/-- The actual finite plateau cover bounds the full physical square mass of
the global conormal by the sum of its local plateau masses.  Overlaps are
allowed, and no partition of unity is inserted. -/
theorem FiniteConormalEstimatedData.integral_sq_le_sum_plateaux
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (F : FiniteConormalEstimatedData e metric C hb hE S f G n) :
    (∫ x, ((n : M → ℝ) x) ^ 2 ∂boundaryMeasure e C metric hb) ≤
      ∑ i, ∫ x in (F.data.localized i).physicalPlateau e,
        ((n : M → ℝ) x) ^ 2 ∂boundaryMeasure e C metric hb := by
  let ds := boundaryMeasure e C metric hb
  have hboundary : MeasurableSet ((I e).boundary M) :=
    ((I e).isClosed_boundary (n := ∞) (by simp)).measurableSet
  have hempty : MeasurableSet (∅ : Set M) := MeasurableSet.empty
  have hplateau (i : Fin F.data.r) :
      MeasurableSet ((F.data.localized i).physicalPlateau e) :=
    (F.data.plateau_open i).measurableSet
  have hcover : (I e).boundary M ⊆
      (∅ : Set M) ∪ ⋃ i, (F.data.localized i).physicalPlateau e := by
    intro x hx
    obtain ⟨i, hi⟩ := F.data.cover x hx
    exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
  have hn : Integrable (fun x ↦ ((n : M → ℝ) x) ^ 2) ds :=
    (Lp.memLp n).integrable_sq
  have hlocal := FinitePhysicalEnergyCover.integral_sq_restrict_le_core_add_sum
    ds (n : M → ℝ) ((I e).boundary M) (∅ : Set M)
      (fun i : Fin F.data.r ↦ (F.data.localized i).physicalPlateau e)
      hboundary hempty hplateau hcover hn
  have hsupport := (boundaryMeasure_spec e C metric hb).2.1
  have hleft :
      (∫ x in (I e).boundary M, ((n : M → ℝ) x) ^ 2 ∂ds) =
        ∫ x, ((n : M → ℝ) x) ^ 2 ∂ds :=
    congrArg (fun μ : Measure M ↦ ∫ x, ((n : M → ℝ) x) ^ 2 ∂μ) hsupport
  calc
    (∫ x, ((n : M → ℝ) x) ^ 2 ∂ds) =
        ∫ x in (I e).boundary M, ((n : M → ℝ) x) ^ 2 ∂ds := hleft.symm
    _ ≤ _ := by simpa only [setIntegral_empty, zero_add] using hlocal

/-- Combining the exact chart change with the finite cover reduces the
global `L²(ds_g)` mass of `n` to the finite sum of inverse-density weighted
local normal-flux masses. -/
theorem FiniteConormalEstimatedData.integral_sq_le_sum_flux
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (F : FiniteConormalEstimatedData e metric C hb hE S f G n) :
    (∫ x, ((n : M → ℝ) x) ^ 2 ∂boundaryMeasure e C metric hb) ≤
      ∑ i,
        let L := F.data.localized i
        let c := C.centres L.base.P.chartIndex
        let z := L.base.P.modelPoint
        let O := interior {q | L.localization.a q = 1}
        let K := parameterDomain e z c ∩ {t | boundaryPoint t ∈ O}
        ∫ t in K,
          (-(∑ j, RiemannianChartFlux.fluxCoeff (I e)
              (RiemannianFullChartAffineWeakJet.halfSpaceBasis e) c 0 j
                (physicalPoint e z c t) *
                L.localization.packet.firstTrace j t)) ^ 2 /
            density e metric z c t := by
  calc
    _ ≤ ∑ i, ∫ x in (F.data.localized i).physicalPlateau e,
        ((n : M → ℝ) x) ^ 2 ∂boundaryMeasure e C metric hb :=
      SteklovLean.RiemannianPoissonHarmonicRellichMeasure.FiniteConormalEstimatedData.integral_sq_le_sum_plateaux
        e metric C hb F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact SteklovLean.RiemannianPoissonHarmonicRellichMeasure.LocalizedData.integral_sq_global_conormal_eq_flux
        e metric C hb (F.data.localized i) n (F.conormal i)


end SteklovLean.RiemannianPoissonHarmonicRellichMeasure

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichMeasure.LocalizedData.integral_sq_global_conormal_on_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichMeasure.LocalizedData.integral_sq_global_conormal_on_plateau

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichMeasure.LocalizedData.integral_sq_global_conormal_eq_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichMeasure.LocalizedData.integral_sq_global_conormal_eq_flux

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichMeasure.FiniteConormalEstimatedData.integral_sq_le_sum_plateaux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichMeasure.FiniteConormalEstimatedData.integral_sq_le_sum_plateaux

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichMeasure.FiniteConormalEstimatedData.integral_sq_le_sum_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichMeasure.FiniteConormalEstimatedData.integral_sq_le_sum_flux
