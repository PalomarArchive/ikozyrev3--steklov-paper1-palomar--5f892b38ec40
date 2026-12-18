module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.InvariantWeakW22CompactCollarTrace

@[expose] public section

/-!
# The `H² -> H^(3/2)` trace on a product collar

This file proves the Fourier estimate which is actually needed for the Dirichlet trace in
Paper 1.  It upgrades the existing `H¹ -> H^(1/2)` flat-collar estimate by applying it to one
tangential derivative.  The source energy is the trace-controlling part of the product `H²`
energy; it is bounded by the full `H²` norm in every ordinary collar chart.

The last construction isolates the remaining curved-collar obligation in one source-shaped
package: a linear family of Fourier coefficients together with its chart energy bound.  It does
not assume a boundary trace operator.  From those data it constructs the actual continuous
linear trace into the complete real Fourier carrier `B32`.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace SteklovLean.BoundaryCircle

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- The trace-controlling part of the flat product-collar `H²` energy of one Fourier mode. -/
def productCollarH2ModeEnergy (a : ℝ) (c : ℤ → ℝ → ℂ) (n : ℤ) : ℝ :=
  (1 + (n : ℝ) ^ 2) ^ 2 * (∫ t in (0 : ℝ)..a, ‖c n t‖ ^ 2) +
    (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2)

/-- The corresponding energy on a finite disjoint union of product collars. -/
def productCollarH2Energy (a : ℝ) (c : κ → ℤ → ℝ → ℂ) : ℝ :=
  ∑' p : κ × ℤ, productCollarH2ModeEnergy a (c p.1) p.2

/-- Summability of weighted Fourier squares gives an actual element of the finite-component
coefficient Sobolev space. -/
theorem finiteHs_memLp_of_summable (s : ℝ) (b : κ × ℤ → ℂ)
    (hsum : Summable fun p : κ × ℤ =>
      (1 + (p.2 : ℝ) ^ 2) ^ s * ‖b p‖ ^ 2) :
    MemLp b 2 (finiteHsMeasure κ s) := by
  have hbmeas : Measurable b :=
    measurable_zero.measurable_of_countable_ne (Set.to_countable _)
  apply (memLp_two_iff_integrable_sq_norm hbmeas.aestronglyMeasurable).2
  rw [finiteHsMeasure, integrable_withDensity_iff]
  · rw [integrable_count_iff]
    have hw : ∀ p : κ × ℤ,
        (ENNReal.ofReal ((1 + (p.2 : ℝ) ^ 2) ^ s)).toReal =
          (1 + (p.2 : ℝ) ^ 2) ^ s := fun p ↦
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)
    simp_rw [finiteJapDensity, hw]
    refine hsum.congr (fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · ring
    · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  · exact measurable_zero.measurable_of_countable_ne (Set.to_countable _)
  · filter_upwards [] with p
    simp [finiteJapDensity]

/-- The exact atomic formula for the real mass of one finite Fourier coefficient. -/
theorem finiteHsMeasure_real_singleton (s : ℝ) (p : κ × ℤ) :
    (finiteHsMeasure κ s).real {p} = (1 + (p.2 : ℝ) ^ 2) ^ s := by
  rw [Measure.real, finiteHsMeasure, withDensity_apply _ (measurableSet_singleton p),
    lintegral_singleton]
  simp only [finiteJapDensity, Measure.count_singleton, mul_one]
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)

/-- The norm of the actual finite Fourier `L²` class is the displayed weighted coefficient sum. -/
theorem finiteHs_norm_sq_eq_tsum (s : ℝ) (f : FiniteHs κ s) :
    ‖f‖ ^ 2 = ∑' p : κ × ℤ, (1 + (p.2 : ℝ) ^ 2) ^ s * ‖f p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  have hint : Integrable (fun p : κ × ℤ ↦ ‖f p‖ ^ 2) (finiteHsMeasure κ s) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [integral_countable hint]
  apply tsum_congr
  intro p
  rw [finiteHsMeasure_real_singleton]
  simp

private def tangentiallyWeighted (c : ℤ → ℝ → ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) • c n t

private theorem tangentiallyWeighted_contDiff (c : ℤ → ℝ → ℂ)
    (hc : ∀ n, ContDiff ℝ 1 (c n)) (n : ℤ) :
    ContDiff ℝ 1 (tangentiallyWeighted c n) := by
  exact (hc n).const_smul ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2))

private theorem tangentiallyWeighted_energy (a : ℝ) (c : ℤ → ℝ → ℂ)
    (hc : ∀ n, ContDiff ℝ 1 (c n)) (n : ℤ) :
    (1 + (n : ℝ) ^ 2) *
          (∫ t in (0 : ℝ)..a, ‖tangentiallyWeighted c n t‖ ^ 2) +
        ∫ t in (0 : ℝ)..a, ‖deriv (tangentiallyWeighted c n) t‖ ^ 2 =
      productCollarH2ModeEnergy a c n := by
  have hq (n : ℤ) : 0 ≤ 1 + (n : ℝ) ^ 2 := by positivity
  have hjnonneg (n : ℤ) :
      0 ≤ (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg (hq n) _
  have hj2 (n : ℤ) :
      ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hq n)]
    norm_num
  have hderiv : deriv (tangentiallyWeighted c n) = fun t ↦
      (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) • deriv (c n) t := by
    funext t
    exact HasDerivAt.deriv
      (((hc n).differentiable (by norm_num)).differentiableAt.hasDerivAt.const_smul
        ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)))
  rw [hderiv]
  simp only [tangentiallyWeighted, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (hjnonneg n), mul_pow]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hj2 n]
  unfold productCollarH2ModeEnergy
  ring

/-- The flat product-collar `H² -> H^(3/2)` Fourier trace inequality for one circle. -/
theorem trace_collar_fourier_complex_three_halves {a : ℝ} (ha : 0 < a)
    (c : ℤ → ℝ → ℂ) (hc : ∀ n, ContDiff ℝ 1 (c n))
    (hsum : Summable fun n : ℤ ↦ productCollarH2ModeEnergy a c n) :
    ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖c n 0‖ ^ 2 ≤
      (1 + a⁻¹) * ∑' n : ℤ, productCollarH2ModeEnergy a c n := by
  let d := tangentiallyWeighted c
  have hsumd : Summable fun n : ℤ ↦
      (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖d n t‖ ^ 2) +
        ∫ t in (0 : ℝ)..a, ‖deriv (d n) t‖ ^ 2 := by
    exact hsum.congr (fun n ↦ (tangentiallyWeighted_energy a c hc n).symm)
  have h := trace_collar_fourier_complex ha d
    (tangentiallyWeighted_contDiff c hc) hsumd
  have hleft :
      (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖d n 0‖ ^ 2) =
        ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖c n 0‖ ^ 2 := by
    apply tsum_congr
    intro n
    have hq : 0 < 1 + (n : ℝ) ^ 2 := by positivity
    simp only [d, tangentiallyWeighted, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hq.le _), mul_pow]
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.rpow_add hq, Real.rpow_one]
    rw [show ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
      1 + (n : ℝ) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
        norm_num]
    ring
  have hright :
      (∑' n : ℤ, ((1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖d n t‖ ^ 2) +
        ∫ t in (0 : ℝ)..a, ‖deriv (d n) t‖ ^ 2)) =
      ∑' n : ℤ, productCollarH2ModeEnergy a c n := by
    apply tsum_congr
    exact fun n ↦ tangentiallyWeighted_energy a c hc n
  rwa [hleft, hright] at h

/-- The same hypothesis also proves genuine summability of the boundary `H^(3/2)` energy. -/
theorem summable_trace_collar_fourier_complex_three_halves {a : ℝ} (ha : 0 < a)
    (c : ℤ → ℝ → ℂ) (hc : ∀ n, ContDiff ℝ 1 (c n))
    (hsum : Summable fun n : ℤ ↦ productCollarH2ModeEnergy a c n) :
    Summable fun n : ℤ ↦
      (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖c n 0‖ ^ 2 := by
  let d := tangentiallyWeighted c
  have hsumd : Summable fun n : ℤ ↦
      (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖d n t‖ ^ 2) +
        ∫ t in (0 : ℝ)..a, ‖deriv (d n) t‖ ^ 2 := by
    exact hsum.congr (fun n ↦ (tangentiallyWeighted_energy a c hc n).symm)
  have h := summable_trace_collar_fourier_complex ha d
    (tangentiallyWeighted_contDiff c hc) hsumd
  refine h.congr (fun n ↦ ?_)
  have hq : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  simp only [d, tangentiallyWeighted, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hq.le _), mul_pow]
  rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
    Real.rpow_add hq, Real.rpow_one]
  rw [show ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
    1 + (n : ℝ) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      norm_num]
  ring

/-- Finite-component `H² -> H^(3/2)` summability on a disjoint union of product collars. -/
theorem summable_finite_trace_collar_three_halves {a : ℝ} (ha : 0 < a)
    (c : κ → ℤ → ℝ → ℂ) (hc : ∀ k n, ContDiff ℝ 1 (c k n))
    (hsum : Summable fun p : κ × ℤ ↦ productCollarH2ModeEnergy a (c p.1) p.2) :
    Summable fun p : κ × ℤ ↦
      (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖c p.1 p.2 0‖ ^ 2 := by
  rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
  constructor
  · intro k
    exact summable_trace_collar_fourier_complex_three_halves ha (c k) (hc k)
      (hsum.prod_factor k)
  · exact summable_of_hasFiniteSupport (Set.toFinite _)

/-- Finite-component `H² -> H^(3/2)` estimate. -/
theorem finite_trace_collar_three_halves {a : ℝ} (ha : 0 < a)
    (c : κ → ℤ → ℝ → ℂ) (hc : ∀ k n, ContDiff ℝ 1 (c k n))
    (hsum : Summable fun p : κ × ℤ ↦ productCollarH2ModeEnergy a (c p.1) p.2) :
    ∑' p : κ × ℤ,
        (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖c p.1 p.2 0‖ ^ 2 ≤
      (1 + a⁻¹) * productCollarH2Energy a c := by
  have hb := summable_finite_trace_collar_three_halves ha c hc hsum
  rw [hb.tsum_prod, productCollarH2Energy, hsum.tsum_prod]
  rw [← tsum_mul_left]
  have hfinite (f : κ → ℝ) : Summable f :=
    summable_of_hasFiniteSupport (Set.toFinite _)
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (hfinite _) (hfinite _)
  exact trace_collar_fourier_complex_three_halves ha (c k) (hc k) (hsum.prod_factor k)

/-- Honest source data for transferring the explicit product-collar estimate to a normed local
collar carrier.  `energy_bound` is precisely where chart norm-equivalence and Jacobian estimates
belong; no trace map or boundary norm estimate is a field. -/
structure ProductCollarFourierTraceData (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (κ : Type*) [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ] (a : ℝ) where
  width_pos : 0 < a
  coeff : X →ₗ[ℝ] κ → ℤ → ℝ → ℂ
  coeff_contDiff : ∀ u k n, ContDiff ℝ 1 (coeff u k n)
  coeff_reality : ∀ u k n t, coeff u k (-n) t = conj (coeff u k n t)
  energy_summable : ∀ u, Summable fun p : κ × ℤ ↦
    productCollarH2ModeEnergy a (coeff u p.1) p.2
  energyConstant : ℝ
  energyConstant_nonneg : 0 ≤ energyConstant
  energy_bound : ∀ u,
    productCollarH2Energy a (coeff u) ≤ energyConstant ^ 2 * ‖u‖ ^ 2

namespace ProductCollarFourierTraceData

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {a : ℝ} (D : ProductCollarFourierTraceData X κ a)

/-- The actual weighted `L²` Fourier class of the boundary values. -/
noncomputable def boundaryFiniteHs (u : X) : FiniteHs κ (3 / 2 : ℝ) :=
  (finiteHs_memLp_of_summable (3 / 2 : ℝ)
    (fun p ↦ D.coeff u p.1 p.2 0)
    (summable_finite_trace_collar_three_halves D.width_pos
      (D.coeff u) (D.coeff_contDiff u) (D.energy_summable u))).toLp
    (fun p ↦ D.coeff u p.1 p.2 0)

theorem boundaryFiniteHs_apply (u : X) (p : κ × ℤ) :
    D.boundaryFiniteHs u p = D.coeff u p.1 p.2 0 := by
  unfold boundaryFiniteHs
  exact finiteHs_ae_eq_pointwise_functions
    (MemLp.coeFn_toLp
      (finiteHs_memLp_of_summable (3 / 2 : ℝ)
        (fun q ↦ D.coeff u q.1 q.2 0)
        (summable_finite_trace_collar_three_halves D.width_pos
          (D.coeff u) (D.coeff_contDiff u) (D.energy_summable u)))) p

/-- The actual conjugate-symmetric `B32` boundary value constructed from collar coefficients. -/
noncomputable def boundaryB32 (u : X) : ActualBoundarySobolevScale.B32 κ :=
  ⟨D.boundaryFiniteHs u, by
    intro p
    rw [D.boundaryFiniteHs_apply u (p.1, -p.2), D.boundaryFiniteHs_apply u p]
    exact D.coeff_reality u p.1 p.2 0⟩

theorem boundaryB32_apply (u : X) (p : κ × ℤ) :
    (D.boundaryB32 u).1 p = D.coeff u p.1 p.2 0 :=
  D.boundaryFiniteHs_apply u p

/-- The squared boundary norm is exactly the finite-component weighted Fourier sum. -/
theorem norm_boundaryB32_sq (u : X) :
    ‖D.boundaryB32 u‖ ^ 2 = ∑' p : κ × ℤ,
      (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖D.coeff u p.1 p.2 0‖ ^ 2 := by
  change ‖D.boundaryFiniteHs u‖ ^ 2 = _
  rw [finiteHs_norm_sq_eq_tsum]
  apply tsum_congr
  intro p
  rw [D.boundaryFiniteHs_apply]

/-- The source-shaped collar data imply the exact squared `H^(3/2)` trace bound. -/
theorem norm_boundaryB32_sq_le (u : X) :
    ‖D.boundaryB32 u‖ ^ 2 ≤
      (1 + a⁻¹) * productCollarH2Energy a (D.coeff u) := by
  rw [D.norm_boundaryB32_sq]
  exact finite_trace_collar_three_halves D.width_pos (D.coeff u)
    (D.coeff_contDiff u) (D.energy_summable u)

/-- The boundary-value construction is genuinely real-linear. -/
noncomputable def boundaryLinearMap : X →ₗ[ℝ] ActualBoundarySobolevScale.B32 κ where
  toFun := D.boundaryB32
  map_add' u v := by
    apply Subtype.ext
    change D.boundaryFiniteHs (u + v) = D.boundaryFiniteHs u + D.boundaryFiniteHs v
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (D.boundaryFiniteHs u) (D.boundaryFiniteHs v)] with p hp
    rw [D.boundaryFiniteHs_apply, hp]
    simp only [Pi.add_apply]
    rw [D.boundaryFiniteHs_apply, D.boundaryFiniteHs_apply]
    change (D.coeff (u + v)) p.1 p.2 0 =
      (D.coeff u) p.1 p.2 0 + (D.coeff v) p.1 p.2 0
    simp
  map_smul' r u := by
    apply Subtype.ext
    change D.boundaryFiniteHs (r • u) = r • D.boundaryFiniteHs u
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul r (D.boundaryFiniteHs u)] with p hp
    rw [D.boundaryFiniteHs_apply, hp]
    simp only [Pi.smul_apply]
    rw [D.boundaryFiniteHs_apply]
    change (D.coeff (r • u)) p.1 p.2 0 = r • (D.coeff u) p.1 p.2 0
    simp

/-- The explicit product-collar trace bound before bundling the continuous map. -/
theorem norm_boundaryB32_le (u : X) :
    ‖D.boundaryB32 u‖ ≤
      (Real.sqrt (1 + a⁻¹) * D.energyConstant) * ‖u‖ := by
      have hfactor : 0 ≤ 1 + a⁻¹ := by
        have : 0 < a⁻¹ := inv_pos.mpr D.width_pos
        linarith
      have hC : 0 ≤ Real.sqrt (1 + a⁻¹) * D.energyConstant :=
        mul_nonneg (Real.sqrt_nonneg _) D.energyConstant_nonneg
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
      calc
        ‖D.boundaryLinearMap u‖ ^ 2 = ‖D.boundaryB32 u‖ ^ 2 := rfl
        _ ≤ (1 + a⁻¹) * productCollarH2Energy a (D.coeff u) :=
          D.norm_boundaryB32_sq_le u
        _ ≤ (1 + a⁻¹) * (D.energyConstant ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (D.energy_bound u) hfactor
        _ = (Real.sqrt (1 + a⁻¹) * D.energyConstant * ‖u‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hfactor]
          ring

/-- The product-collar data construct, rather than assume, the local `H² -> B32` trace CLM. -/
noncomputable def boundaryTrace :
    X →L[ℝ] ActualBoundarySobolevScale.B32 κ :=
  D.boundaryLinearMap.mkContinuous
    (Real.sqrt (1 + a⁻¹) * D.energyConstant) D.norm_boundaryB32_le

@[simp] theorem boundaryTrace_apply (u : X) :
    D.boundaryTrace u = D.boundaryB32 u := rfl

theorem norm_boundaryTrace_le (u : X) :
    ‖D.boundaryTrace u‖ ≤
      (Real.sqrt (1 + a⁻¹) * D.energyConstant) * ‖u‖ := by
  exact D.norm_boundaryB32_le u

end ProductCollarFourierTraceData

/-! ## Paper-1-facing compact-collar consumer -/

section Paper1Consumer

open Bundle Manifold
open scoped Manifold Topology
open SteklovLean.InvariantWeakW22
open SteklovLean.InvariantWeakW22CollarRestriction
open SteklovLean.GenuineWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable [Nonempty κ]

/-- The completed Paper-1 trace obtained from explicit product-collar Fourier coefficients and
their chart energy bound.  Unlike `invariantCompletedTraceOfCompactCollar`, this theorem has no
local trace map among its inputs. -/
noncomputable def invariantCompletedTraceOfProductCollar
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    {a : ℝ}
    (D : ProductCollarFourierTraceData
      (InvariantCompactCollarT I μ b rho δ hE A C) κ a) :
    InvariantWeakW22Completion I μ b rho δ hE A →L[ℝ]
      ActualBoundarySobolevScale.B32 κ :=
  InvariantWeakW22CompactCollarTrace.invariantCompletedTraceOfCompactCollar
    I μ b rho δ hE A C D.boundaryTrace

/-- On a dense raw representative, the constructed completed trace is evaluation at the boundary
of the collar Fourier coefficients after the proved compact-collar restriction. -/
theorem invariantCompletedTraceOfProductCollar_coe
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    {a : ℝ}
    (D : ProductCollarFourierTraceData
      (InvariantCompactCollarT I μ b rho δ hE A C) κ a)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    invariantCompletedTraceOfProductCollar I μ b rho δ hE A C D
        (u : InvariantWeakW22Completion I μ b rho δ hE A) =
      D.boundaryB32
        (invariantCompactCollarRestriction I μ b rho δ hE A C u) := by
  exact InvariantWeakW22CompactCollarTrace.invariantCompletedTraceOfCompactCollar_coe
    I μ b rho δ hE A C D.boundaryTrace u

end Paper1Consumer

end SteklovLean.BoundaryCircle

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.trace_collar_fourier_complex_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.trace_collar_fourier_complex_three_halves

/-- info: 'SteklovLean.BoundaryCircle.finite_trace_collar_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.finite_trace_collar_three_halves

/-- info: 'SteklovLean.BoundaryCircle.ProductCollarFourierTraceData.boundaryTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.ProductCollarFourierTraceData.boundaryTrace

/-- info: 'SteklovLean.BoundaryCircle.invariantCompletedTraceOfProductCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.invariantCompletedTraceOfProductCollar

/-- info: 'SteklovLean.BoundaryCircle.invariantCompletedTraceOfProductCollar_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.invariantCompletedTraceOfProductCollar_coe

end AxiomCheck
