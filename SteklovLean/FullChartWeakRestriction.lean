module

public import SteklovLean.CompatibleWeakLaplacian

@[expose] public section

/-!
# Bounded weak restrictions on compact full chart pieces

The compact piece may meet the physical boundary. The value and both derivative
slots are read in Haar-L² on that entire piece, using the actual metric, weight
and induced connection bounds. The weak derivative identities hold on its open
interior. No trace, Green identity or smooth density hypothesis is an input.

These are local bulk restrictions of the compatible geometric carrier. They do
not yet construct the boundary trace or extend a weak function across a boundary.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartWeakRestriction

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas CompactChartL2Transport InvariantWeakCoefficientBounds
open InducedLeviCoefficientBounds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- A compact full-target piece has its open interior in the honest weak
test domain. The compact piece itself need not avoid the boundary. -/
theorem interior_subset_testDomain (n : ℕ) {K : Set E}
    (hKT : K ⊆ (extChartAt I (C.centres n)).target) :
    interior K ⊆ WeakW22Atlas.testDomain I (C.fullAtlas I) n := by
  rw [WeakW22Atlas.testDomain, C.modelPatch_fullAtlas I n]
  exact interior_mono hKT

/-- The actual scalar/first/ordered-second chart reader is bounded on full
compact chart pieces, including those which meet the physical boundary. -/
def chartReadingsToHaarL2 (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target) :
    CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE →L[ℝ]
      (Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K)) := by
  let S := (extChartAt I (C.centres n)).symm '' K
  have hS : IsCompact S := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (C.centres n)).mono hKT)
  have hSA : S ⊆ (C.fullAtlas I).patch n := by
    rintro _ ⟨z, hz, rfl⟩
    exact (extChartAt I (C.centres n)).map_target (hKT hz)
  let forget := (compatibleSubmodule I b F (C.fullAtlas I) μ rho δ hE).subtypeL
  let value := (chartLpToHaarL2 I μ b (C.centres n) rho hrho hpos (2 * δ) hK hKT).comp
    ((valueToCompactL2 I μ b rho δ hE (C.fullAtlas I) S).comp forget)
  let first := (chartLpToHaarL2 I μ b (C.centres n) rho hrho hpos (2 * δ + 2) hK hKT).comp
    ((gradientCoeffToL2 I μ b rho δ hE (C.fullAtlas I) n i hS hSA).comp forget)
  let second := (chartLpToHaarL2 I μ b (C.centres n) rho hrho hpos (2 * δ + 4) hK hKT).comp
    (rawSecondCoeffToL2 I μ b F rho δ hE hrho hpos (C.fullAtlas I) n i j hS hSA)
  exact value.prod (first.prod second)

/-- On the full compact piece the L² classes agree with the original scalar
function and its actual coordinate derivatives. The scalar is the inverse-chart
composition, not an assumed zero extension through the boundary. -/
theorem chartReadingsToHaarL2_coe_ae (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    let v := chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT u
    ∀ᵐ z ∂μ.restrict K,
      v.1 z = (InvariantWeakW22T.raw I μ b u.1).fn ((extChartAt I (C.centres n)).symm z) ∧
      v.2.1 z = gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z ∧
      v.2.2 z = rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z := by
  let S := (extChartAt I (C.centres n)).symm '' K
  have hS : IsCompact S := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (C.centres n)).mono hKT)
  have hSA : S ⊆ (C.fullAtlas I).patch n := by
    rintro _ ⟨z, hz, rfl⟩
    exact (extChartAt I (C.centres n)).map_target (hKT hz)
  have hu := InvariantWeakW22T.data I μ b u.1
  filter_upwards [
    chartLpToHaarL2_toLp_coe_ae I μ b (C.centres n) hrho hpos (2 * δ) hK hKT
      (hu.value_mem.restrict S),
    chartLpToHaarL2_toLp_coe_ae I μ b (C.centres n) hrho hpos (2 * δ + 2) hK hKT
      (gradientCoeff_memLp_on_compact I μ b hu n i hS hSA),
    chartLpToHaarL2_toLp_coe_ae I μ b (C.centres n) hrho hpos (2 * δ + 4) hK hKT
      (rawSecondCoeff_memLp_on_compact I μ b F hrho hpos hu u.2 n i j hS hSA)] with z hf hg hh
  exact ⟨hf, hg, hh⟩

/-- Both ordered weak derivative identities survive the actual restriction.
Only the test functions stay in the open interior of the compact piece. -/
theorem chartReadingsToHaarL2_mem_weakSecondLpGraph (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT u ∈
      WeakDerivativeLimits.weakSecondLpGraph (μ.restrict K) (interior K) (b i) (b j) := by
  let v := chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT u
  have hKU := interior_subset_testDomain I C n hKT
  have H := (((InvariantWeakW22T.data I μ b u.1).weak_reading n i j).restrict hKU).restrict_measure
    hK.measurableSet interior_subset
  have heq := chartReadingsToHaarL2_coe_ae I μ b C F rho δ hE hrho hpos n i j hK hKT u
  have hf : ∀ᵐ z ∂μ.restrict K, z ∈ interior K →
      ClosableManifold.chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn z = v.1 z := by
    filter_upwards [heq] with z hz hzK
    exact (ClosableManifold.chartRep_eq_of_mem I (C.centres n) _
      (testDomain_subset_chartU I (C.fullAtlas I) n (hKU hzK))).trans hz.1.symm
  have hg : ∀ᵐ z ∂μ.restrict K, z ∈ interior K →
      gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z = v.2.1 z :=
    heq.mono (fun z hz _ ↦ hz.2.1.symm)
  have hh : ∀ᵐ z ∂μ.restrict K, z ∈ interior K →
      rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z = v.2.2 z :=
    heq.mono (fun z hz _ ↦ hz.2.2.symm)
  refine ⟨⟨H.1.1.congr_ae_on hf hg, H.1.2.congr_ae_on hg hh⟩, ?_⟩
  intro L _ _
  exact ⟨(Lp.memLp v.1).restrict L, (Lp.memLp v.2.1).restrict L, (Lp.memLp v.2.2).restrict L⟩

/-- Bounded restriction of the completed compatible geometric carrier to a
compact full chart piece. -/
def completedChartReadingsToHaarL2 (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target) :
    UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) →L[ℝ]
      (Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K)) :=
  (chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT).fromCompletion

theorem completedChartReadingsToHaarL2_coe (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    completedChartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) =
        chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT u :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

/-- Every completed weak element has the genuine local weak derivatives,
including when the compact piece reaches a physical boundary. -/
theorem completedChartReadingsToHaarL2_mem_weakSecondLpGraph (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    completedChartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT x ∈
      WeakDerivativeLimits.weakSecondLpGraph (μ.restrict K) (interior K) (b i) (b j) := by
  obtain ⟨u, rfl⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE hrho hpos
    (C.fullAtlas I) x
  rw [completedChartReadingsToHaarL2_coe]
  exact chartReadingsToHaarL2_mem_weakSecondLpGraph I μ b C F rho δ hE hrho hpos n i j hK hKT u

/-- The uniform local estimate on the completed carrier uses the operator
constructed from compact metric, connection and weight bounds. -/
theorem norm_completedChartReadingsToHaarL2_le (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    ‖completedChartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT x‖ ≤
      ‖chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT‖ * ‖x‖ := by
  obtain ⟨u, rfl⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE hrho hpos
    (C.fullAtlas I) x
  rw [completedChartReadingsToHaarL2_coe, UniformSpace.Completion.norm_coe]
  exact (chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT).le_opNorm u

/-- The local value is exactly the inverse-chart pullback of the same global
scalar L² class used by the completed geometric Laplacian carrier. -/
theorem completedChartReadingsToHaarL2_value_ae (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    ((completedChartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT x).1 : E → ℝ)
      =ᵐ[μ.restrict K] fun z ↦
        (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
          CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
            ((extChartAt I (C.centres n)).symm z) := by
  obtain ⟨u, rfl⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE hrho hpos
    (C.fullAtlas I) x
  rw [completedChartReadingsToHaarL2_coe]
  have hfn := CompatibleWeakLaplacian.completedValueToW02_coe_ae I μ b C F rho δ hE u
  have hpull := comp_symm_ae_eq_of_compactWeighted_ae_eq I μ b (C.centres n) hrho hpos
    (2 * δ) hK hKT (ae_restrict_of_ae hfn)
  filter_upwards [chartReadingsToHaarL2_coe_ae I μ b C F rho δ hE hrho hpos n i j hK hKT u,
    hpull] with z hz hp
  exact hz.1.trans hp.symm

/-- A genuine sum of all three local L² energies is bounded in the global
graph norm. Its finite constant comes from the constructed geometric reader. -/
theorem completedChartReadingsToHaarL2_energy_le (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    let v := completedChartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT x
    ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 ≤
      3 * ‖chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT‖ ^ 2 * ‖x‖ ^ 2 := by
  let v := completedChartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT x
  have h := norm_completedChartReadingsToHaarL2_le I μ b C F rho δ hE hrho hpos n i j hK hKT x
  have h0 := mul_self_le_mul_self (norm_nonneg v.1) ((norm_fst_le v).trans h)
  have h1 := mul_self_le_mul_self (norm_nonneg v.2.1)
    (((norm_fst_le v.2).trans (norm_snd_le v)).trans h)
  have h2 := mul_self_le_mul_self (norm_nonneg v.2.2)
    (((norm_snd_le v.2).trans (norm_snd_le v)).trans h)
  change ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 ≤ _
  nlinarith

/-- info: 'SteklovLean.FullChartWeakRestriction.interior_subset_testDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interior_subset_testDomain

/-- info: 'SteklovLean.FullChartWeakRestriction.chartReadingsToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartReadingsToHaarL2

/-- info: 'SteklovLean.FullChartWeakRestriction.chartReadingsToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartReadingsToHaarL2_coe_ae

/-- info: 'SteklovLean.FullChartWeakRestriction.chartReadingsToHaarL2_mem_weakSecondLpGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartReadingsToHaarL2_mem_weakSecondLpGraph

/-- info: 'SteklovLean.FullChartWeakRestriction.completedChartReadingsToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedChartReadingsToHaarL2

/-- info: 'SteklovLean.FullChartWeakRestriction.completedChartReadingsToHaarL2_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedChartReadingsToHaarL2_coe

/-- info: 'SteklovLean.FullChartWeakRestriction.completedChartReadingsToHaarL2_mem_weakSecondLpGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedChartReadingsToHaarL2_mem_weakSecondLpGraph

/-- info: 'SteklovLean.FullChartWeakRestriction.norm_completedChartReadingsToHaarL2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_completedChartReadingsToHaarL2_le

/-- info: 'SteklovLean.FullChartWeakRestriction.completedChartReadingsToHaarL2_value_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedChartReadingsToHaarL2_value_ae

/-- info: 'SteklovLean.FullChartWeakRestriction.completedChartReadingsToHaarL2_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedChartReadingsToHaarL2_energy_le

end SteklovLean.FullChartWeakRestriction
