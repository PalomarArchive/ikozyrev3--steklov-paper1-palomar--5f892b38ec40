module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ConformalHarmonicTaylorTail
public import SteklovLean.PunctureCylinderWronskianConservation

@[expose] public section

/-!
# Conservation of the physical conformal-end cut flux

This file connects the general punctured-disk Wronskian theorem to the
article's literal harmonic space.  Intrinsic harmonicity and the genuine
conformal puncture chart produce flat harmonic chart readings.  Therefore the
physical cylinder cut flux is constant on the entire chart, and its far-tail
Taylor value extends to every admissible cut.
-/

open Bundle InnerProductSpace Manifold MeasureTheory Metric Set
open scoped ContDiff Laplacian Manifold Real

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace SteklovLean.ConformalCylinderWronskianConservation

open SteklovLean.CatenoidCutFlux
open SteklovLean.ConformalArticleAsymptoticExtraction
open SteklovLean.ConformalGlobalAdmissibleSpace
open SteklovLean.ConformalHarmonicTaylorTail
open SteklovLean.ConformalPunctureReadingHarmonicity
open SteklovLean.ConformalSmoothHarmonicSpace
open SteklovLean.ConformalVariableOrderAsymptoticData
open SteklovLean.FinitePunctureConformalHarmonicity
open SteklovLean.FinitePunctureConformalMetricOverlap
open SteklovLean.FinitePunctureCutoffFamily
open SteklovLean.PunctureCylinderWronskianConservation

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

private theorem physicalCylinderReading_eq_coord
    {p : J → OpenPartialHomeomorph M ℂ} (w : M → ℝ) (l : J) :
    physicalCylinderReading p w l =
      fun t θ ↦ chartReadings p w l (HuberOssermanBridge.cylinderPunctureCoord t θ) := by
  funext t θ
  unfold physicalCylinderReading HuberOssermanBridge.cylinderPunctureCoord
  ring

/-- Every literal article harmonic function has a genuinely flat-harmonic
reading on each complete punctured disk.  The auxiliary cutoff radii and
`EndPatchData` required by the coordinate Laplacian theorem are constructed
from `Geometry`; they are not additional hypotheses. -/
theorem harmonicOnNhd_chartReadings
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G) (l : J) :
    HarmonicOnNhd (chartReadings p u.1 l)
      (ball (0 : ℂ) (R l) \ {0}) := by
  let r : J → ℝ := fun k ↦ R k / 4
  let rho : J → ℝ := fun k ↦ R k / 2
  have hr : ∀ k, 0 < r k := fun k ↦
    div_pos (G.standing.radius_pos k) (by norm_num)
  have hrrho : ∀ k, r k < rho k := by
    intro k
    dsimp only [r, rho]
    linarith [G.standing.radius_pos k]
  have hrhoR : ∀ k, rho k < R k := by
    intro k
    dsimp only [rho]
    linarith [G.standing.radius_pos k]
  obtain ⟨data⟩ := exists_endPatchData_family G.factor R r rho
    (fun k ↦ (hr k).le) hrrho hrhoR G.factor_smooth G.factor_pos
  exact harmonicOnNhd_chartReadings_of_intrinsic R r rho p
    G.standing.target_eq G.chart_smooth G.chart_inverse_smooth G.metric
    G.factor G.conformal data u.1 u.property.2.1 u.property.2.2 l

/-- The actual physical cut flux of two literal article harmonics is
independent of the cut throughout the whole puncture chart. -/
theorem catenoidCutFlux_physicalCylinderReading_eq
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J)
    {a b : ℝ} (ha : -Real.log (R l) < a) (hb : -Real.log (R l) < b) :
    catenoidCutFlux (physicalCylinderReading p u.1 l)
        (physicalCylinderReading p v.1 l) b =
      catenoidCutFlux (physicalCylinderReading p u.1 l)
        (physicalCylinderReading p v.1 l) a := by
  have h := integral_punctureCylinder_wronskian_eq
    (G.standing.radius_pos l)
    (harmonicOnNhd_chartReadings order G u l)
    (harmonicOnNhd_chartReadings order G v l) ha hb
  rw [physicalCylinderReading_eq_coord u.1 l,
    physicalCylinderReading_eq_coord v.1 l]
  exact h

/-- The far-tail Taylor computation therefore gives the coefficient pairing
at every cut in the actual puncture chart. -/
theorem physicalCylinderCutFlux_eq_coefficients
    {order : J → ℕ} {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G)
    (l : J) (horder : 1 ≤ order l) (S : ℝ)
    (hS : -Real.log (R l) < S) :
    catenoidCutFlux (physicalCylinderReading p u.1 l)
        (physicalCylinderReading p v.1 l) S =
      2 * Real.pi *
        (dotProduct (principalCoefficientMap order G u l)
            (regularCoefficientMap order G v l) -
          dotProduct (regularCoefficientMap order G u l)
            (principalCoefficientMap order G v l)) := by
  obtain ⟨T, T', _, _, hfar⟩ :=
    exists_physicalCylinderCutFlux_eq G u v l horder
  let Sfar : ℝ := max (max T.σ₀ T'.σ₀) (-Real.log (R l)) + 1
  have htail : max T.σ₀ T'.σ₀ < Sfar := by
    dsimp only [Sfar]
    linarith [le_max_left (max T.σ₀ T'.σ₀) (-Real.log (R l))]
  have hchart : -Real.log (R l) < Sfar := by
    dsimp only [Sfar]
    linarith [le_max_right (max T.σ₀ T'.σ₀) (-Real.log (R l))]
  calc
    catenoidCutFlux (physicalCylinderReading p u.1 l)
        (physicalCylinderReading p v.1 l) S =
        catenoidCutFlux (physicalCylinderReading p u.1 l)
          (physicalCylinderReading p v.1 l) Sfar :=
      (catenoidCutFlux_physicalCylinderReading_eq order G u v l hS hchart).symm
    _ = _ := hfar Sfar htail

/-- Endwise conservation summed over the finite set of ends: every family of
cuts inside the genuine charts realizes the article's symplectic pairing. -/
theorem totalPhysicalCylinderCutFlux_eq_omega
    (order : J → ℕ) (horder : ∀ l, 1 ≤ order l)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G)
    (S : J → ℝ) (hS : ∀ l, -Real.log (R l) < S l) :
    totalPhysicalCylinderCutFlux p u.1 v.1 S =
      omega J order (asymptoticDataMap order G u)
        (asymptoticDataMap order G v) := by
  calc
    totalPhysicalCylinderCutFlux p u.1 v.1 S =
        ∑ l, 2 * Real.pi *
          (dotProduct (principalCoefficientMap order G u l)
              (regularCoefficientMap order G v l) -
            dotProduct (regularCoefficientMap order G u l)
              (principalCoefficientMap order G v l)) := by
      unfold totalPhysicalCylinderCutFlux
      apply Finset.sum_congr rfl
      intro l _
      exact physicalCylinderCutFlux_eq_coefficients G u v l (horder l) (S l) (hS l)
    _ = omega J order (asymptoticDataMap order G u)
          (asymptoticDataMap order G v) := by
      simp only [omega_apply, pairing, asymptoticDataMap_fst,
        asymptoticDataMap_snd]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]

end SteklovLean.ConformalCylinderWronskianConservation

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalCylinderWronskianConservation.catenoidCutFlux_physicalCylinderReading_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCylinderWronskianConservation.catenoidCutFlux_physicalCylinderReading_eq

/-- info: 'SteklovLean.ConformalCylinderWronskianConservation.physicalCylinderCutFlux_eq_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCylinderWronskianConservation.physicalCylinderCutFlux_eq_coefficients

/-- info: 'SteklovLean.ConformalCylinderWronskianConservation.totalPhysicalCylinderCutFlux_eq_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCylinderWronskianConservation.totalPhysicalCylinderCutFlux_eq_omega
