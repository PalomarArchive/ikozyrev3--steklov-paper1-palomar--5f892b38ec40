module

public import SteklovLean.CompactChartL2Transport

@[expose] public section

/-!
# Consistent local weak limits on nested chart compacts

The bounded restrictions commute with the actual chart readings. Uniqueness of
Lp limits then makes the limits from a global graph Cauchy sequence consistent.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.ChartLimitConsistency

section Restriction

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- The canonical bounded restriction between L² classes on nested sets. -/
def restrictL2 {K L : Set α} (hKL : K ⊆ L) :
    Lp ℝ 2 (μ.restrict L) →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by norm_num)
    (by simpa only [one_smul] using Measure.restrict_mono hKL (le_refl μ))

theorem restrictL2_coe_ae {K L : Set α} (hKL : K ⊆ L) (f : Lp ℝ 2 (μ.restrict L)) :
    (restrictL2 μ hKL f : α → ℝ) =ᵐ[μ.restrict K] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by norm_num)
    (by simpa only [one_smul] using Measure.restrict_mono hKL (le_refl μ)) f

/-- Restriction of the scalar, first and second slots together. -/
def restrictTriple {K L : Set α} (hKL : K ⊆ L) :
    (Lp ℝ 2 (μ.restrict L) × Lp ℝ 2 (μ.restrict L) × Lp ℝ 2 (μ.restrict L)) →L[ℝ]
      (Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K)) :=
  (restrictL2 μ hKL).prodMap ((restrictL2 μ hKL).prodMap (restrictL2 μ hKL))

theorem restrictTriple_coe_ae {K L : Set α} (hKL : K ⊆ L)
    (f : Lp ℝ 2 (μ.restrict L) × Lp ℝ 2 (μ.restrict L) × Lp ℝ 2 (μ.restrict L)) :
    ∀ᵐ x ∂μ.restrict K,
      (restrictTriple μ hKL f).1 x = f.1 x ∧
      (restrictTriple μ hKL f).2.1 x = f.2.1 x ∧
      (restrictTriple μ hKL f).2.2 x = f.2.2 x := by
  filter_upwards [restrictL2_coe_ae μ hKL f.1, restrictL2_coe_ae μ hKL f.2.1,
    restrictL2_coe_ae μ hKL f.2.2] with x h₀ h₁ h₂
  exact ⟨h₀, h₁, h₂⟩

/-- Equality of all three function representatives a.e. identifies the L² triple. -/
theorem triple_eq_of_coe_ae {K : Set α}
    {f g : Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K)}
    (h : ∀ᵐ x ∂μ.restrict K, f.1 x = g.1 x ∧ f.2.1 x = g.2.1 x ∧ f.2.2 x = g.2.2 x) :
    f = g :=
  Prod.ext (Lp.ext (h.mono (fun _ hx ↦ hx.1)))
    (Prod.ext (Lp.ext (h.mono (fun _ hx ↦ hx.2.1))) (Lp.ext (h.mono (fun _ hx ↦ hx.2.2))))

end Restriction

open CompactChartL2Transport GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Restriction commutes with the actual bounded chart readings, despite
the different representatives chosen in each Lp space. -/
theorem restrictTriple_chartReadings
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (hLU : L ⊆ WeakW22Atlas.testDomain I A n)
    (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    restrictTriple μ hKL (chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hL hLU u) =
      chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK (hKL.trans hLU) u := by
  have hlarge := ae_restrict_of_ae_restrict_of_subset hKL
    (chartReadingsToHaarL2_coe_ae I μ b F rho δ hE hrho hpos A n i j hL hLU u)
  have hsmall := chartReadingsToHaarL2_coe_ae I μ b F rho δ hE hrho hpos A n i j hK (hKL.trans hLU) u
  apply triple_eq_of_coe_ae μ
  filter_upwards [restrictTriple_coe_ae μ hKL
    (chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hL hLU u), hlarge, hsmall]
    with x hr hl hs
  exact ⟨hr.1.trans (hl.1.trans hs.1.symm),
    hr.2.1.trans (hl.2.1.trans hs.2.1.symm), hr.2.2.trans (hl.2.2.trans hs.2.2.symm)⟩

/-- Limits of chart readings on nested compacts are compatible under the
canonical restriction. Only their actual convergence is needed here. -/
theorem restrictTriple_chartReadings_limit
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (hLU : L ⊆ WeakW22Atlas.testDomain I A n)
    {u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE}
    {vK : Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K)}
    {vL : Lp ℝ 2 (μ.restrict L) × Lp ℝ 2 (μ.restrict L) × Lp ℝ 2 (μ.restrict L)}
    (hlimK : Tendsto (fun k ↦ chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK
      (hKL.trans hLU) (u k)) atTop (𝓝 vK))
    (hlimL : Tendsto (fun k ↦ chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hL
      hLU (u k)) atTop (𝓝 vL)) :
    restrictTriple μ hKL vL = vK := by
  have h := (restrictTriple μ hKL).continuous.continuousAt.tendsto.comp hlimL
  have h' : Tendsto (fun k ↦ chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK
      (hKL.trans hLU) (u k)) atTop (𝓝 (restrictTriple μ hKL vL)) := by
    simpa only [Function.comp_def, restrictTriple_chartReadings I μ b F rho δ hE hrho hpos
      A n i j hK hL hKL hLU] using h
  exact tendsto_nhds_unique h' hlimK

/-- info: 'SteklovLean.ChartLimitConsistency.restrictL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restrictL2

/-- info: 'SteklovLean.ChartLimitConsistency.restrictL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restrictL2_coe_ae

/-- info: 'SteklovLean.ChartLimitConsistency.restrictTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restrictTriple

/-- info: 'SteklovLean.ChartLimitConsistency.restrictTriple_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restrictTriple_coe_ae

/-- info: 'SteklovLean.ChartLimitConsistency.triple_eq_of_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triple_eq_of_coe_ae

/-- info: 'SteklovLean.ChartLimitConsistency.restrictTriple_chartReadings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restrictTriple_chartReadings

/-- info: 'SteklovLean.ChartLimitConsistency.restrictTriple_chartReadings_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restrictTriple_chartReadings_limit

end SteklovLean.ChartLimitConsistency
