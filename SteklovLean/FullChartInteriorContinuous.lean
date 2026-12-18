module

public import SteklovLean.FullChartCoherentWeakJet
public import SteklovLean.CompactWeakHaarContinuous

@[expose] public section

/-!
# Continuous local scalar representatives of the original full weak space

An interior cutoff yields a genuine global weak jet after zero extension.
The compact H2 embedding constructs a continuous representative of its scalar.
The carrier, full atlas, arbitrary Haar measure and original weights are
unchanged. No harmonicity or regular representative is assumed.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartInteriorContinuous

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas WeakDeriv FullChartWeakLocalization
open FullChartWeakDomainExtension RestrictedL2ZeroExtension FullChartCoherentWeakJet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

private theorem localized_weak_univ (i j : Fin 2) (hs : tsupport ψ ⊆ interior K)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    localizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u ∈
      WeakDerivativeLimits.weakSecondLpGraph (μ.restrict K) univ (b i) (b j) := by
  let v := localizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u
  let f := fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn ((extChartAt I (C.centres n)).symm z)
  let g := gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n
  let s := rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n
  have hu := InvariantWeakW22T.data I μ b u.1
  have hKU := FullChartWeakRestriction.interior_subset_testDomain I C n hKT
  have hraw (i j : Fin 2) : HasWeakSecondLineDerivAtOnLocallyL2 (μ.restrict K)
      f (g i) (s i j) (b i) (b j) (interior K) := by
    have H := ((hu.weak_reading n i j).restrict hKU).restrict_measure hK.measurableSet interior_subset
    apply H.congr_on
    · intro z hz
      exact ClosableManifold.chartRep_eq_of_mem I (C.centres n) _
        (CompactChartL2Transport.testDomain_subset_chartU I (C.fullAtlas I) n (hKU hz))
    · exact fun _ _ ↦ rfl
    · exact fun _ _ ↦ rfl
  have hmem := CompatibleWeakLaplacian.full_chart_readings_memLp_on_compact I μ b C F rho δ hE
    hrho hpos u n hK hKT
  have H := WeakCutoffDomainExtension.weakSecond_mul_on_of_support (hraw i j).1 (hraw j i).1.1
    hmem.1 (hmem.2.1 i) (hmem.2.1 j) (hmem.2.2 i j) hψ
    (show tsupport ψ ∩ univ ⊆ interior K from inter_subset_left.trans hs)
  have heq := localizedReadingsToHaarL2_coe_ae I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u
  refine ⟨⟨H.1.1.congr_ae_on
    (heq.mono (fun _ hz _ ↦ hz.1.symm)) (heq.mono (fun _ hz _ ↦ hz.2.1.symm)),
    H.1.2.congr_ae_on (heq.mono (fun _ hz _ ↦ hz.2.1.symm))
      (heq.mono (fun _ hz _ ↦ hz.2.2.symm))⟩, ?_⟩
  intro L _ _
  exact ⟨(Lp.memLp v.1).restrict L, (Lp.memLp v.2.1).restrict L, (Lp.memLp v.2.2).restrict L⟩

/-- An interior-supported cutoff extends both weak identities to the whole
chart model. This uses no extension across the physical boundary. -/
theorem extended_weak_univ (i j : Fin 2) (hs : tsupport ψ ⊆ interior K)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x ∈
      WeakDerivativeLimits.weakSecondLpGraph μ univ (b i) (b j) := by
  obtain ⟨u, rfl⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE hrho hpos
    (C.fullAtlas I) x
  have H := localized_weak_univ I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j hs u
  simpa only [extendedReadingsToHaarL2, ContinuousLinearMap.comp_apply,
    completedLocalizedReadingsToHaarL2_coe, ContinuousLinearMap.coe_prodMap',
    WeakDerivativeLimits.weakSecondLpGraph, mem_ofPred_eq, Prod.map_fst, Prod.map_snd,
    LinearIsometry.coe_toContinuousLinearMap] using
      zeroExtension_weakSecond μ hK.measurableSet H

private theorem extended_zero (i j : Fin 2)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    let v := extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x
    ∀ᵐ z ∂μ, z ∉ K → v.1 z = 0 ∧ v.2.1 z = 0 ∧ v.2.2 z = 0 := by
  obtain ⟨u, rfl⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE hrho hpos
    (C.fullAtlas I) x
  filter_upwards [extendedReadings_coe_ae I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u]
    with z hz hzK
  simpa only [indicator_of_notMem hzK] using hz

/-- The scalar, both first derivatives, and all four second derivatives in the coherent
localized jet vanish almost everywhere outside the same compact chart buffer. -/
theorem coherentJet_zero_ae_outside
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x
    ∀ᵐ z ∂μ, z ∉ K →
      v.1 z = 0 ∧ (∀ i, v.2.1 i z = 0) ∧ ∀ i j, v.2.2 i j z = 0 := by
  let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x
  have hz (i j : Fin 2) : ∀ᵐ z ∂μ, z ∉ K →
      v.1 z = 0 ∧ v.2.1 i z = 0 ∧ v.2.2 i j z = 0 := by
    have hp := coherentJet_pair I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j x
    have H := extended_zero I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j x
    rw [← hp] at H
    exact H
  have hall : ∀ᵐ z ∂μ, ∀ i j, z ∉ K →
      v.1 z = 0 ∧ v.2.1 i z = 0 ∧ v.2.2 i j z = 0 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hz i j
  filter_upwards [hall] with z hzall hzK
  exact ⟨(hzall 0 0 hzK).1, fun i ↦ (hzall i 0 hzK).2.1,
    fun i j ↦ (hzall i j hzK).2.2⟩

include hrho hpos hK hKT hψ in
/-- Every completed weak scalar has a continuous representative after any
smooth cutoff supported inside the compact chart buffer. -/
theorem exists_continuous_cutoff (hs : tsupport ψ ⊆ interior K)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    ∃ u : E → ℝ, Continuous u ∧
      K.indicator (fun z ↦ ψ z *
        (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
          CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
            ((extChartAt I (C.centres n)).symm z)) =ᵐ[μ] u := by
  let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x
  have hw (i : Fin 2) : HasWeakSecondLineDerivAtOnLocallyL2 μ
      v.1 (v.2.1 i) (v.2.2 i i) (b i) (b i) univ := by
    change (v.1, v.2.1 i, v.2.2 i i) ∈ WeakDerivativeLimits.weakSecondLpGraph μ univ (b i) (b i)
    rw [coherentJet_pair]
    exact extended_weak_univ I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i i hs x
  have hz (i : Fin 2) : ∀ᵐ z ∂μ, z ∉ K →
      v.1 z = 0 ∧ v.2.1 i z = 0 ∧ v.2.2 i i z = 0 := by
    have hp := coherentJet_pair I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i i x
    have H := extended_zero I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i i x
    rw [← hp] at H
    exact H
  obtain ⟨u, hu, heu⟩ := CompactWeakHaarContinuous.exists_continuous_ae μ b
    v.1 v.2.1 (fun i ↦ v.2.2 i i) hK
    ((ae_all_iff.mpr hz).mono fun z hz hzK ↦
      ⟨(hz 0 hzK).1, fun i ↦ (hz i hzK).2.1, fun i ↦ (hz i hzK).2.2⟩) hw
  exact ⟨u, hu, (coherentJet_value_ae I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x).symm.trans heu⟩

include hrho hpos in
/-- An interior chart point alone selects one neighborhood on which every
element of the original completed weak space has a continuous scalar reading. -/
theorem exists_local_continuous {z : E}
    (hz : z ∈ WeakW22Atlas.testDomain I (C.fullAtlas I) n) :
    ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ U ⊆ WeakW22Atlas.testDomain I (C.fullAtlas I) n ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
        ∃ u : E → ℝ, Continuous u ∧
          ∀ᵐ y ∂μ, y ∈ U →
            (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
              CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
                ((extChartAt I (C.centres n)).symm y) = u y := by
  have hU : IsOpen (WeakW22Atlas.testDomain I (C.fullAtlas I) n) :=
    isOpen_interior
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let K := Metric.closedBall z (r / 2)
  let ψ : ContDiffBump z :=
    { rIn := r / 8, rOut := r / 4, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hKr : K ⊆ Metric.ball z r := Metric.closedBall_subset_ball (by linarith)
  have hKT : K ⊆ (extChartAt I (C.centres n)).target := by
    exact (hKr.trans hball).trans (by
      rw [WeakW22Atlas.testDomain, C.modelPatch_fullAtlas I n]
      exact interior_subset)
  have hs : tsupport (ψ : E → ℝ) ⊆ interior K := by
    rw [ψ.tsupport_eq]
    intro y hy
    exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds_of_mem
      ((Metric.closedBall_subset_ball (by dsimp [ψ]; linarith)) hy))
  refine ⟨Metric.ball z (r / 8), Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    (Metric.ball_subset_ball (by linarith)).trans hball, ?_⟩
  intro x
  obtain ⟨u, hu, heu⟩ := exists_continuous_cutoff I μ b C F rho δ hE hrho hpos n
    (isCompact_closedBall z (r / 2)) hKT ψ ψ.contDiff hs x
  refine ⟨u, hu, heu.mono fun y hy hyU ↦ ?_⟩
  have hyK : y ∈ K := Metric.mem_closedBall.mpr
    ((Metric.mem_ball.mp hyU).le.trans (by linarith))
  have hyψ : ψ y = 1 := ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hyU)
  rw [indicator_of_mem hyK, hyψ, one_mul] at hy
  exact hy

end SteklovLean.FullChartInteriorContinuous

/-- info: 'SteklovLean.FullChartInteriorContinuous.extended_weak_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorContinuous.extended_weak_univ

/-- info: 'SteklovLean.FullChartInteriorContinuous.coherentJet_zero_ae_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorContinuous.coherentJet_zero_ae_outside

/-- info: 'SteklovLean.FullChartInteriorContinuous.exists_continuous_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorContinuous.exists_continuous_cutoff

/-- info: 'SteklovLean.FullChartInteriorContinuous.exists_local_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorContinuous.exists_local_continuous
