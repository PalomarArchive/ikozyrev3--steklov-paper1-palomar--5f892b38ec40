module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.FiniteCurvedProductCollarConormal
public import SteklovLean.FiniteCollarW22ContractConstructor
public import SteklovLean.AdaptedHalfSpaceBoundaryAtlas

@[expose] public section

/-!
# From full collar H2 energy to the curved conormal operator

This file removes the two conormal-specific analytic fields from
`FiniteCurvedProductCollarConormalData`.  A single full Fourier H2 energy contains the value,
first, and second longitudinal derivative slots.  Its summability and comparison with the actual
curved chart energy imply both conormal-mode summability and the required conormal subenergy
estimate.

The file deliberately does not assert that an arbitrary weak W22 representative is C2.  Such a
statement is false.  C2 regularity belongs to a smooth dense core; passing the operator to the
weak carrier is done by the already constructed bounded completion mechanism.  The remaining
geometric-analytic seam is therefore the usual Parseval identification of the full Fourier energy
with the finite curved-chart W22 energy, not a supplied conormal endpoint.

The final section also proves the orientation sign in the actual adapted half-space atlas.  The
positive collar coordinate is inward, so the intrinsic outward conormal reading is the negative
longitudinal derivative.  This sign is derived from the chart differential and is not assumed.
-/

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate Manifold Topology

noncomputable section

namespace SteklovLean.BoundaryCircle

open SteklovLean.FlatCollarConormal
open SteklovLean.AdaptedHalfSpaceBoundaryAtlas
open SteklovLean.HalfSpaceBoundaryChartGeometry
open SteklovLean.InvariantWeakW22ProductCollarConormal
open SteklovLean.ImmersionCoordinates

/-- The complete modewise H2 energy on a flat product collar.  It contains the value and first
derivative terms used by the H32 trace, together with the second longitudinal derivative term
needed by the H12 conormal trace. -/
def fullProductCollarH2ModeEnergy (a : ℝ) (c : ℤ → ℝ → ℂ) (n : ℤ) : ℝ :=
  productCollarH2ModeEnergy a c n +
    ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c n)) t‖ ^ 2

theorem fullProductCollarH2ModeEnergy_nonneg {a : ℝ} (ha : 0 ≤ a)
    (c : ℤ → ℝ → ℂ) (n : ℤ) :
    0 ≤ fullProductCollarH2ModeEnergy a c n := by
  unfold fullProductCollarH2ModeEnergy productCollarH2ModeEnergy
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..a, ‖c n t‖ ^ 2 :=
    intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, ‖deriv (c n) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c n)) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)
  positivity

/-- The longitudinal conormal energy is literally a subenergy of the full product H2 energy. -/
theorem collarH2ModeEnergy_le_fullProductCollarH2ModeEnergy {a : ℝ} (ha : 0 ≤ a)
    (c : ℤ → ℝ → ℂ) (n : ℤ) :
    collarH2ModeEnergy a (c n) n ≤ fullProductCollarH2ModeEnergy a c n := by
  unfold collarH2ModeEnergy fullProductCollarH2ModeEnergy productCollarH2ModeEnergy
  have hvalue : 0 ≤ (1 + (n : ℝ) ^ 2) ^ 2 *
      (∫ t in (0 : ℝ)..a, ‖c n t‖ ^ 2) := by
    apply mul_nonneg (sq_nonneg _)
    exact intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)
  linarith

variable {κ X : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Source-shaped full-H2 Fourier data on a finite curved collar.

Unlike `FiniteCurvedProductCollarConormalData`, this record contains no conormal-mode
summability or conormal subenergy endpoint.  Both are derived below from the single full H2
Parseval comparison.  The C2 field is the regularity of the smooth collar core, not a claim about
arbitrary weak W22 representatives. -/
structure FiniteCurvedProductCollarFullH2Data (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (κ : Type*) [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]
    (a : ℝ) where
  traceData : FiniteCurvedProductCollarTraceData X κ a
  pullbackCoeff_contDiff_two :
    ∀ u k n, ContDiff ℝ 2 (traceData.pullbackCoeff u k n)
  fullModeEnergy_summable :
    ∀ u k, Summable fun n : ℤ =>
      fullProductCollarH2ModeEnergy a (traceData.pullbackCoeff u k) n
  fullFourierEnergy_le :
    ∀ u k,
      (∑' n : ℤ,
        fullProductCollarH2ModeEnergy a (traceData.pullbackCoeff u k) n) ≤
          traceData.chartEnergy u k

namespace FiniteCurvedProductCollarFullH2Data

variable {a : ℝ} (G : FiniteCurvedProductCollarFullH2Data X κ a)

theorem conormalModeEnergy_summable (u : X) (k : κ) :
    Summable fun n : ℤ =>
      collarH2ModeEnergy a (G.traceData.pullbackCoeff u k n) n := by
  exact (G.fullModeEnergy_summable u k).of_nonneg_of_le
    (fun n => by
      unfold collarH2ModeEnergy
      have h1 : 0 ≤ ∫ t in (0 : ℝ)..a,
          ‖deriv (G.traceData.pullbackCoeff u k n) t‖ ^ 2 :=
        intervalIntegral.integral_nonneg G.traceData.width_pos.le
          (fun _ _ => sq_nonneg _)
      have h2 : 0 ≤ ∫ t in (0 : ℝ)..a,
          ‖deriv (deriv (G.traceData.pullbackCoeff u k n)) t‖ ^ 2 :=
        intervalIntegral.integral_nonneg G.traceData.width_pos.le
          (fun _ _ => sq_nonneg _)
      positivity)
    (fun n => collarH2ModeEnergy_le_fullProductCollarH2ModeEnergy
      G.traceData.width_pos.le (G.traceData.pullbackCoeff u k) n)

theorem conormalFourier_subenergy_le (u : X) (k : κ) :
    (∑' n : ℤ,
      collarH2ModeEnergy a (G.traceData.pullbackCoeff u k n) n) ≤
        G.traceData.chartEnergy u k := by
  calc
    (∑' n : ℤ, collarH2ModeEnergy a (G.traceData.pullbackCoeff u k n) n) ≤
        ∑' n : ℤ,
          fullProductCollarH2ModeEnergy a (G.traceData.pullbackCoeff u k) n :=
      Summable.tsum_le_tsum
        (fun n => collarH2ModeEnergy_le_fullProductCollarH2ModeEnergy
          G.traceData.width_pos.le (G.traceData.pullbackCoeff u k) n)
        (G.conormalModeEnergy_summable u k)
        (G.fullModeEnergy_summable u k)
    _ ≤ G.traceData.chartEnergy u k := G.fullFourierEnergy_le u k

/-- The old conormal input is constructed from a single full-H2 Parseval comparison.  In
particular neither of its two conormal-energy fields is repeated as an input. -/
noncomputable def toFiniteCurvedProductCollarConormalData :
    FiniteCurvedProductCollarConormalData X κ a where
  traceData := G.traceData
  pullbackCoeff_contDiff_two := G.pullbackCoeff_contDiff_two
  conormalModeEnergy_summable := G.conormalModeEnergy_summable
  conormalFourier_subenergy_le := G.conormalFourier_subenergy_le

/-- Direct construction of the actual bounded conormal operator from the full H2 chart energy. -/
noncomputable def boundaryConormal : X →L[ℝ]
    ActualBoundarySobolevScale.B12 κ :=
  G.toFiniteCurvedProductCollarConormalData.boundaryConormal

@[simp] theorem boundaryConormal_apply_coeff (u : X) (p : κ × ℤ) :
    (G.boundaryConormal u).1 p =
      -deriv (G.traceData.pullbackCoeff u p.1 p.2) 0 := by
  exact G.toFiniteCurvedProductCollarConormalData.boundaryConormal_apply_coeff u p

end FiniteCurvedProductCollarFullH2Data

/-! ## The outward sign from an actual adapted half-space atlas -/

section Orientation

open Bundle Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  {F : C2Immersion (M := M) (𝓡∂ n)} {p : M}

/-- For an actual adapted boundary chart, the positive collar line has the normalized inward
velocity.  Therefore any intrinsic covector compatible with the chart differential reads the
outward conormal as minus the derivative along that line. -/
theorem outwardDifferential_eq_neg_deriv_adaptedInward
    (G : ExteriorFreeBoundaryAtlasData F p)
    (v : HalfSpaceAmbient n → ℝ) (dv : HalfSpaceAmbient n →L[ℝ] ℝ)
    (hv : HasFDerivAt v dv 0)
    (du : TangentSpace (𝓡∂ n) p →L[ℝ] ℝ)
    (hcompat : ∀ w, dv w = du (G.atlas.tangentLift w)) :
    du G.outwardConormal =
      -deriv (fun t : ℝ => v (t • G.inwardVelocity)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • G.inwardVelocity) G.inwardVelocity 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const G.inwardVelocity)
  have hcurve : HasDerivAt (fun t : ℝ => v (t • G.inwardVelocity))
      (dv G.inwardVelocity) 0 :=
    hv.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [hcurve.deriv, hcompat]
  simp [ExteriorFreeBoundaryAtlasData.outwardConormal]

end Orientation

end SteklovLean.BoundaryCircle

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.FiniteCurvedProductCollarFullH2Data.toFiniteCurvedProductCollarConormalData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.FiniteCurvedProductCollarFullH2Data.toFiniteCurvedProductCollarConormalData

/-- info: 'SteklovLean.BoundaryCircle.outwardDifferential_eq_neg_deriv_adaptedInward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.outwardDifferential_eq_neg_deriv_adaptedInward

end AxiomCheck
