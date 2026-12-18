module

public import SteklovLean.FullChartWeakRestriction
public import SteklovLean.RiemannianConnectionCoefficientBounds

@[expose] public section

/-! # Intrinsic weak restrictions on compact full-chart pieces

This is the immersion-free restriction operator for the metric-compatible
weak `W²,²` carrier.  It retains the literal value, first coordinate
derivative, and ordered second coordinate derivative on a compact chart
piece which may meet the physical boundary.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianFullChartWeakRestriction

open GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas
open CompactChartL2Transport InvariantWeakCoefficientBounds
open RiemannianConnectionCoefficientBounds

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)

public abbrev Raw (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I mu b rho delta hE (C.fullAtlas I)

/-- The intrinsic scalar/first/ordered-second chart reader is bounded on a
compact full-target piece, including pieces meeting the boundary. -/
def chartReadingsToHaarL2
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target) :
    Raw I mu b C rho delta hE →L[ℝ]
      (Lp ℝ 2 (mu.restrict K) × Lp ℝ 2 (mu.restrict K) ×
        Lp ℝ 2 (mu.restrict K)) := by
  let S := (extChartAt I (C.centres n)).symm '' K
  have hS : IsCompact S := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (C.centres n)).mono hKT)
  have hSA : S ⊆ (C.fullAtlas I).patch n := by
    rintro _ ⟨z, hz, rfl⟩
    exact (extChartAt I (C.centres n)).map_target (hKT hz)
  let forget := (ConnectionCompatibleWeakW22.compatibleSubmodule I b
    (RiemannianChartHessian.coefficients I) (C.fullAtlas I)
      mu rho delta hE).subtypeL
  let value := (chartLpToHaarL2 I mu b (C.centres n) rho hrho hpos
    (2 * delta) hK hKT).comp
      ((valueToCompactL2 I mu b rho delta hE (C.fullAtlas I) S).comp forget)
  let first := (chartLpToHaarL2 I mu b (C.centres n) rho hrho hpos
    (2 * delta + 2) hK hKT).comp
      ((gradientCoeffToL2 I mu b rho delta hE (C.fullAtlas I)
        n i hS hSA).comp forget)
  let second := (chartLpToHaarL2 I mu b (C.centres n) rho hrho hpos
    (2 * delta + 4) hK hKT).comp
      (rawSecondCoeffToL2 I mu b rho delta hE hrho hpos
        (C.fullAtlas I) n i j hS hSA)
  exact value.prod (first.prod second)

/-- The bounded reader represents the literal three raw chart readings. -/
theorem chartReadingsToHaarL2_coe_ae
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (u : Raw I mu b C rho delta hE) :
    let v := chartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
      n i j hK hKT u
    ∀ᵐ z ∂mu.restrict K,
      v.1 z = (InvariantWeakW22T.raw I mu b u.1).fn
          ((extChartAt I (C.centres n)).symm z) ∧
      v.2.1 z = gradientCoeffChartReading I
          (InvariantWeakW22T.raw I mu b u.1) n i z ∧
      v.2.2 z = rawSecondChartReading I
          (InvariantWeakW22T.raw I mu b u.1) n i j z := by
  let S := (extChartAt I (C.centres n)).symm '' K
  have hS : IsCompact S := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (C.centres n)).mono hKT)
  have hSA : S ⊆ (C.fullAtlas I).patch n := by
    rintro _ ⟨z, hz, rfl⟩
    exact (extChartAt I (C.centres n)).map_target (hKT hz)
  have hu := InvariantWeakW22T.data I mu b u.1
  filter_upwards [
    chartLpToHaarL2_toLp_coe_ae I mu b (C.centres n) hrho hpos
      (2 * delta) hK hKT (hu.value_mem.restrict S),
    chartLpToHaarL2_toLp_coe_ae I mu b (C.centres n) hrho hpos
      (2 * delta + 2) hK hKT
      (gradientCoeff_memLp_on_compact I mu b hu n i hS hSA),
    chartLpToHaarL2_toLp_coe_ae I mu b (C.centres n) hrho hpos
      (2 * delta + 4) hK hKT
      (rawSecondCoeff_memLp_on_compact I mu b hrho hpos
        hu u.2 n i j hS hSA)] with z hf hg hh
  exact ⟨hf, hg, hh⟩

/-- Both ordered weak derivative identities survive restriction to the
compact full-chart piece. -/
theorem chartReadingsToHaarL2_mem_weakSecondLpGraph
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (u : Raw I mu b C rho delta hE) :
    chartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
        n i j hK hKT u ∈
      WeakDerivativeLimits.weakSecondLpGraph
        (mu.restrict K) (interior K) (b i) (b j) := by
  let v := chartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
    n i j hK hKT u
  have hKU := FullChartWeakRestriction.interior_subset_testDomain I C n hKT
  have H := (((InvariantWeakW22T.data I mu b u.1).weak_reading n i j).restrict
    hKU).restrict_measure hK.measurableSet interior_subset
  have heq := chartReadingsToHaarL2_coe_ae I mu b C rho delta hE
    hrho hpos n i j hK hKT u
  have hf : ∀ᵐ z ∂mu.restrict K, z ∈ interior K →
      ClosableManifold.chartRep I (C.centres n)
        (InvariantWeakW22T.raw I mu b u.1).fn z = v.1 z := by
    filter_upwards [heq] with z hz hzK
    exact (ClosableManifold.chartRep_eq_of_mem I (C.centres n) _
      (CompactChartL2Transport.testDomain_subset_chartU I
        (C.fullAtlas I) n (hKU hzK))).trans hz.1.symm
  have hg : ∀ᵐ z ∂mu.restrict K, z ∈ interior K →
      gradientCoeffChartReading I (InvariantWeakW22T.raw I mu b u.1)
        n i z = v.2.1 z :=
    heq.mono (fun _ hz _ ↦ hz.2.1.symm)
  have hh : ∀ᵐ z ∂mu.restrict K, z ∈ interior K →
      rawSecondChartReading I (InvariantWeakW22T.raw I mu b u.1)
        n i j z = v.2.2 z :=
    heq.mono (fun _ hz _ ↦ hz.2.2.symm)
  refine ⟨⟨H.1.1.congr_ae_on hf hg, H.1.2.congr_ae_on hg hh⟩, ?_⟩
  intro L _ _
  exact ⟨(Lp.memLp v.1).restrict L, (Lp.memLp v.2.1).restrict L,
    (Lp.memLp v.2.2).restrict L⟩

/-- Bounded restriction of the completed intrinsic carrier. -/
def completedChartReadingsToHaarL2
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target) :
    UniformSpace.Completion (Raw I mu b C rho delta hE) →L[ℝ]
      (Lp ℝ 2 (mu.restrict K) × Lp ℝ 2 (mu.restrict K) ×
        Lp ℝ 2 (mu.restrict K)) :=
  (chartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
    n i j hK hKT).fromCompletion

theorem completedChartReadingsToHaarL2_coe
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (u : Raw I mu b C rho delta hE) :
    completedChartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
      n i j hK hKT
      (u : UniformSpace.Completion (Raw I mu b C rho delta hE)) =
        chartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
          n i j hK hKT u :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

/-- Closedness of the weak second-derivative graph passes the local weak
semantics to every point of the abstract completion; no raw representative
of the completed point is required. -/
theorem completedChartReadingsToHaarL2_mem_weakSecondLpGraph
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (x : UniformSpace.Completion (Raw I mu b C rho delta hE)) :
    completedChartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
        n i j hK hKT x ∈
      WeakDerivativeLimits.weakSecondLpGraph
        (mu.restrict K) (interior K) (b i) (b j) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
      exact (WeakDerivativeLimits.isClosed_weakSecondLpGraph
        (mu.restrict K) (interior K) (b i) (b j)).preimage
          (completedChartReadingsToHaarL2 I mu b C rho delta hE
            hrho hpos n i j hK hKT).continuous
  | ih u =>
      rw [completedChartReadingsToHaarL2_coe]
      exact chartReadingsToHaarL2_mem_weakSecondLpGraph
        I mu b C rho delta hE hrho hpos n i j hK hKT u

end SteklovLean.RiemannianFullChartWeakRestriction

section AxiomCheck

#print axioms SteklovLean.RiemannianFullChartWeakRestriction.chartReadingsToHaarL2
#print axioms SteklovLean.RiemannianFullChartWeakRestriction.chartReadingsToHaarL2_coe_ae
#print axioms SteklovLean.RiemannianFullChartWeakRestriction.chartReadingsToHaarL2_mem_weakSecondLpGraph
#print axioms SteklovLean.RiemannianFullChartWeakRestriction.completedChartReadingsToHaarL2_mem_weakSecondLpGraph

end AxiomCheck
