module

public import SteklovLean.FinitePoissonCircleJetIdentification
public import SteklovLean.PeriodicWindowEnergy

@[expose] public section

/-!
# Compact physical-window energy of the genuine finite Poisson jet

The six slotwise finite-period estimates are combined into one complete scaled jet estimate on an
arbitrary compact tangential chart range.  The result is then specialized to the actual classical
finite Poisson scalar identified with the controlled product-collar jet.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SteklovLean.FinitePoissonCompactWindowEnergy

open BoundaryInverseParameter BoundaryRealL2
open ProductCollarFullH2Parseval ScaledPeriodicJetEnergy PeriodicWindowEnergy
open FinitePoissonCircleJetIdentification FinitePoissonClassicalJet
open ProductCollarFiniteCutoffPhysicalEnergy
open SmoothPeriodicCircleJet SmoothPeriodicPlaneJet FiniteCircleSobolevSynthesis
open FullChartPhysicalSobolevSpace

/-- Full scale-correct physical energy of a circle jet over an arbitrary tangential set. -/
def compactScaledSliceEnergy (scale : ℝ) (K : Set ℝ) (J : ActualCircleH2Jet) : ℝ :=
  (∫ t in K, ‖J.value (angleParameter scale t)‖ ^ 2) +
    2 * scale⁻¹ ^ 2 * (∫ t in K, ‖J.tangential (angleParameter scale t)‖ ^ 2) +
    scale⁻¹ ^ 4 * (∫ t in K, ‖J.tangential₂ (angleParameter scale t)‖ ^ 2) +
    (∫ t in K, ‖J.normal (angleParameter scale t)‖ ^ 2) +
    scale⁻¹ ^ 2 * (∫ t in K, ‖J.mixed (angleParameter scale t)‖ ^ 2) +
    (∫ t in K, ‖J.normal₂ (angleParameter scale t)‖ ^ 2)

/-- A compact range contained in `n` physical periods costs at most `n` copies of the normalized
circle energy, with every affine chain-rule factor included. -/
theorem compactScaledSliceEnergy_le {scale : ℝ} (hscale : 0 < scale)
    (K : Set ℝ) (J : ActualCircleH2Jet) (n : ℕ)
    (hsub : K ⊆ Icc (-(n * (scale * Real.pi))) (n * (scale * Real.pi))) :
    compactScaledSliceEnergy scale K J ≤
      n * ((2 * Real.pi * scale) * scaledCircleSliceEnergy scale J) := by
  have hv := integral_norm_sq_comp_angleParameter_le_n hscale J.value n hsub
  have ht := integral_norm_sq_comp_angleParameter_le_n hscale J.tangential n hsub
  have ht₂ := integral_norm_sq_comp_angleParameter_le_n hscale J.tangential₂ n hsub
  have hn := integral_norm_sq_comp_angleParameter_le_n hscale J.normal n hsub
  have hm := integral_norm_sq_comp_angleParameter_le_n hscale J.mixed n hsub
  have hn₂ := integral_norm_sq_comp_angleParameter_le_n hscale J.normal₂ n hsub
  have hq : 0 ≤ scale⁻¹ ^ 2 := sq_nonneg _
  have hq₂ : 0 ≤ scale⁻¹ ^ 4 := by positivity
  have hD : 0 ≤ 2 * Real.pi * scale := by positivity
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold compactScaledSliceEnergy scaledCircleSliceEnergy
  nlinarith

/-- Every compact tangential range admits such a complete scaled-jet estimate. -/
theorem exists_compactScaledSliceEnergy_le {scale : ℝ} (hscale : 0 < scale)
    {K : Set ℝ} (hK : IsCompact K) (J : ActualCircleH2Jet) :
    ∃ n : ℕ, 0 < n ∧ compactScaledSliceEnergy scale K J ≤
      n * ((2 * Real.pi * scale) * scaledCircleSliceEnergy scale J) := by
  obtain ⟨n, hn, hsub⟩ := exists_nat_window_cover hK (mul_pos hscale Real.pi_pos)
  exact ⟨n, hn, compactScaledSliceEnergy_le hscale K J n hsub⟩

/-- For the genuine finite Poisson scalar, the compact physical range is controlled by the
unscaled product-collar energy of its actual classical jet. -/
theorem exists_compactScaledFinitePoissonSliceEnergy_le
    {r : ℕ} {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ n : ℕ, 0 < n ∧
      compactScaledSliceEnergy scale K
        (actualJet (unscaledFinitePoisson_smooth ha g N i)
          (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s) ≤
      n * ((2 * Real.pi * scale) *
        ((1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4) *
          fullPhysicalSliceEnergy
            ((finiteCutoffPoissonJet ha (g i) () N).slice s))) := by
  let J := actualJet (unscaledFinitePoisson_smooth ha g N i)
    (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s
  obtain ⟨n, hn, hcompact⟩ := exists_compactScaledSliceEnergy_le hscale hK J
  refine ⟨n, hn, hcompact.trans ?_⟩
  have hcircle := scaledCircleSliceEnergy_le scale J
  have hfactor : 0 ≤ n * (2 * Real.pi * scale) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcircle hfactor
  have henergy : fullPhysicalSliceEnergy J =
      fullPhysicalSliceEnergy ((finiteCutoffPoissonJet ha (g i) () N).slice s) :=
    congrArg fullPhysicalSliceEnergy (actualJet_eq_finiteCutoffPoissonJet ha g N i s)
  rw [henergy] at hmul
  simpa only [Nat.cast_ofNat, mul_assoc] using hmul

/-- The same finite window count works uniformly for every normal slice and every Fourier
truncation, because it depends only on the fixed compact tangential range. -/
theorem exists_uniform_compactScaledFinitePoissonSliceEnergy_le
    {r : ℕ} {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    (g : Data r (3 / 2)) (i : Fin r) {K : Set ℝ} (hK : IsCompact K) :
    ∃ n : ℕ, 0 < n ∧ ∀ (N : ℕ) (s : ℝ),
      compactScaledSliceEnergy scale K
        (actualJet (unscaledFinitePoisson_smooth ha g N i)
          (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s) ≤
      n * ((2 * Real.pi * scale) *
        ((1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4) *
          fullPhysicalSliceEnergy
            ((finiteCutoffPoissonJet ha (g i) () N).slice s))) := by
  obtain ⟨n, hn, hsub⟩ := exists_nat_window_cover hK (mul_pos hscale Real.pi_pos)
  refine ⟨n, hn, fun N s ↦ ?_⟩
  let J := actualJet (unscaledFinitePoisson_smooth ha g N i)
    (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s
  have hcompact := compactScaledSliceEnergy_le hscale K J n hsub
  refine hcompact.trans ?_
  have hcircle := scaledCircleSliceEnergy_le scale J
  have hfactor : 0 ≤ n * (2 * Real.pi * scale) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcircle hfactor
  have henergy : fullPhysicalSliceEnergy J =
      fullPhysicalSliceEnergy ((finiteCutoffPoissonJet ha (g i) () N).slice s) :=
    congrArg fullPhysicalSliceEnergy (actualJet_eq_finiteCutoffPoissonJet ha g N i s)
  rw [henergy] at hmul
  simpa only [Nat.cast_ofNat, mul_assoc] using hmul

end SteklovLean.FinitePoissonCompactWindowEnergy

section AxiomCheck

/-- info: 'SteklovLean.FinitePoissonCompactWindowEnergy.compactScaledSliceEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCompactWindowEnergy.compactScaledSliceEnergy_le

/-- info: 'SteklovLean.FinitePoissonCompactWindowEnergy.exists_compactScaledFinitePoissonSliceEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCompactWindowEnergy.exists_compactScaledFinitePoissonSliceEnergy_le

/-- info: 'SteklovLean.FinitePoissonCompactWindowEnergy.exists_uniform_compactScaledFinitePoissonSliceEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCompactWindowEnergy.exists_uniform_compactScaledFinitePoissonSliceEnergy_le

end AxiomCheck
