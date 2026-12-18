module

public import SteklovLean.BoundaryTangentialDerivative
public import SteklovLean.HalfSpaceFractionalTraceIdentification

@[expose] public section

/-!
# The actual tangential H¹/² boundary trace

The rescaled derivative of the H³/² value trace is identified with the
previously constructed line L² trace of coordinate derivative 1. The proof
uses actual smooth Fourier derivative identities and convergence of both
constructions; no tangential trace compatibility is supplied.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff

namespace SteklovLean.HalfSpaceTangentialTrace

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceBoundaryLimits HalfSpaceFractionalTraceLimits BoundaryCircle
open BoundaryLinePeriodization BoundaryLineFourierReading SmoothBoundaryFourierJet
open BoundaryTangentialDerivative BoundaryFourierGraphEstimate

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (A : InteriorApprox f g h)

/-- Either previously derived first-derivative line trace as an actual L² class. -/
def firstL2 (i : Fin 2) : LineL2 :=
  (exists_firstTrace A i).choose_spec.1.toLp (firstTrace A i)

theorem firstL2_coe_ae (i : Fin 2) : (firstL2 A i : ℝ → ℝ) =ᵐ[volume] firstTrace A i :=
  (exists_firstTrace A i).choose_spec.1.coeFn_toLp

def firstLineSeq (i : Fin 2) (k : ℕ) : LineL2 :=
  smoothBoundaryL2 (coordDeriv (A.seq k) i) (coordDeriv_contDiff (A.seq_contDiff k) i).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport k) (coordinateAxis i))

private theorem tendsto_toLp {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : ∀ k, MemLp (u k) 2 volume) (hv : MemLp v 2 volume)
    (H : Tendsto (fun k ↦ (eLpNorm (fun t ↦ u k t - v t) 2 volume).toReal) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (hu k).toLp (u k)) atTop (𝓝 (hv.toLp v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  exact H

theorem firstLineSeq_tendsto (i : Fin 2) :
    Tendsto (firstLineSeq A i) atTop (𝓝 (firstL2 A i)) := by
  exact tendsto_toLp
    (fun k ↦ HalfSpaceSmoothGreenWitness.memLp_boundaryComp
      (coordDeriv_contDiff (A.seq_contDiff k) i).continuous
      (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport k) (coordinateAxis i)))
    (exists_firstTrace A i).choose_spec.1 (exists_firstTrace A i).choose_spec.2

variable {R scale : ℝ} (hs : ∀ k, tsupport (A.seq k) ⊆ {x | |x 1| ≤ R})
  (hfit : R < scale * Real.pi) (hscale : 0 < scale)

def tangentialApprox (k : ℕ) : ActualBoundarySobolevScale.B12 Unit :=
  tangentialDerivative scale (valueApprox A hs hfit hscale k)

/-- The scaled angular derivative reads exactly the original smooth
coordinate derivative 1, including its zero Fourier mode. -/
theorem tangentialApprox_coeff (k : ℕ) (p : Unit × ℤ) :
    (tangentialApprox A hs hfit hscale k).1 p = coeff (coordDeriv (A.seq k) 1) scale p.2 0 := by
  change (tangentialDerivative scale (valueApprox A hs hfit hscale k)).1 p = _
  rw [tangentialDerivative_coeff, valueApprox_apply]
  have hnz : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
  rw [← coeff_tangential (A.seq_contDiff k) (hs k) hfit 0 p.2]
  simp only [Complex.real_smul, Complex.ofReal_inv,
    ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]

theorem tangentialApprox_zero_eq (k : ℕ) :
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (tangentialApprox A hs hfit hscale k) = lineFourier hscale (firstLineSeq A 1 k) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [] with p
  rw [conjugateSymmetricFiniteHsInclusion_apply_coeff, tangentialApprox_coeff]
  exact (lineFourier_boundary_coeff hscale (firstLineSeq A 1 k)
    (smoothBoundaryL2_coe_ae _ _ _) p).symm

/-- The candidate tangential trace is the actual rescaled derivative
of the already constructed fractional value trace. -/
def tangentialLimit : ActualBoundarySobolevScale.B12 Unit :=
  tangentialDerivative scale (valueLimit A hs hfit hscale)

theorem tangentialApprox_tendsto : Tendsto (tangentialApprox A hs hfit hscale) atTop
    (𝓝 (tangentialLimit A hs hfit hscale)) :=
  ((tangentialDerivative scale).continuous.tendsto _).comp (valueApprox_tendsto A hs hfit hscale)

/-- Identification with the true L² trace of the tangential derivative,
derived by uniqueness of limits at the same angular scale. -/
theorem tangentialLimit_zero_eq :
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (tangentialLimit A hs hfit hscale) = lineFourier hscale (firstL2 A 1) := by
  let J := conjugateSymmetricFiniteHsInclusion (κ := Unit) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have H₁ := (J.continuous.tendsto _).comp (tangentialApprox_tendsto A hs hfit hscale)
  have H₂ := ((lineFourier hscale).continuous.tendsto _).comp (firstLineSeq_tendsto A 1)
  have H₂' : Tendsto (fun k ↦ J (tangentialApprox A hs hfit hscale k)) atTop
      (𝓝 (lineFourier hscale (firstL2 A 1))) :=
    H₂.congr (fun k ↦ (tangentialApprox_zero_eq A hs hfit hscale k).symm)
  exact tendsto_nhds_unique H₁ H₂'

theorem tangentialLimit_synthesis_eq :
    (boundaryFourierRealEquiv (κ := Unit)).symm
      (conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (tangentialLimit A hs hfit hscale)) = singleCircle (periodize hscale (firstL2 A 1)) := by
  rw [tangentialLimit_zero_eq, synthesis_lineFourier]

/-- The original seven-slot energy controls the tangential fractional trace. -/
theorem norm_tangentialLimit_sq_le : ‖tangentialLimit A hs hfit hscale‖ ^ 2 ≤
    scale⁻¹ ^ 2 * (graphTraceConstant scale 1 * sourceEnergy f g h) := by
  have H := norm_tangentialDerivative_le hscale (valueLimit A hs hfit hscale)
  calc
    _ ≤ (scale⁻¹ * ‖valueLimit A hs hfit hscale‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) H 2
    _ = scale⁻¹ ^ 2 * ‖valueLimit A hs hfit hscale‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_valueLimit_sq_le A hs hfit hscale) (sq_nonneg _)

variable {f' : CoordinatePlane → ℝ} {g' : Fin 2 → CoordinatePlane → ℝ}
  {h' : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (B : InteriorApprox f' g' h')

theorem firstL2_eq_of_ae (i : Fin 2)
    (hv : g i =ᵐ[volume.restrict upperHalfPlane] g' i)
    (hd : h i 0 =ᵐ[volume.restrict upperHalfPlane] h' i 0) : firstL2 A i = firstL2 B i := by
  apply Lp.ext
  exact (firstL2_coe_ae A i).trans
    ((firstTrace_ae_eq_of_ae A B i hv hd).trans (firstL2_coe_ae B i).symm)

theorem tangentialLimit_eq_of_ae {S : ℝ}
    (hbs : ∀ k, tsupport (B.seq k) ⊆ {x | |x 1| ≤ S}) (hbfit : S < scale * Real.pi)
    (hv : g 1 =ᵐ[volume.restrict upperHalfPlane] g' 1)
    (hd : h 1 0 =ᵐ[volume.restrict upperHalfPlane] h' 1 0) :
    tangentialLimit A hs hfit hscale = tangentialLimit B hbs hbfit hscale := by
  apply conjugateSymmetricFiniteHsInclusion_injective (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [tangentialLimit_zero_eq, tangentialLimit_zero_eq, firstL2_eq_of_ae A B 1 hv hd]

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.firstL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstL2

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.firstL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstL2_coe_ae

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.firstLineSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstLineSeq

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.firstLineSeq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstLineSeq_tendsto

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.tangentialApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentialApprox

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.tangentialApprox_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentialApprox_coeff

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.tangentialApprox_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentialApprox_zero_eq

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.tangentialLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentialLimit

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.tangentialApprox_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentialApprox_tendsto

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.tangentialLimit_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentialLimit_zero_eq

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.tangentialLimit_synthesis_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentialLimit_synthesis_eq

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.norm_tangentialLimit_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_tangentialLimit_sq_le

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.firstL2_eq_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstL2_eq_of_ae

/-- info: 'SteklovLean.HalfSpaceTangentialTrace.tangentialLimit_eq_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentialLimit_eq_of_ae

end SteklovLean.HalfSpaceTangentialTrace
