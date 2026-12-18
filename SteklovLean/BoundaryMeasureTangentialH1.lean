module

public import SteklovLean.BoundaryMeasurePhysicalH1
public import SteklovLean.FullChartGlobalZeroTraceLocal
public import SteklovLean.HalfSpaceGreenTangentialTrace

@[expose] public section

/-!
# Tangential H¹ energy for an arbitrary physical boundary measure

This file isolates the measure-independent analytic part of the boundary
Rellich argument.  Once a geometric tangential trace agrees on the chart
window with the weak derivative supplied by a physical H¹ localization and
vanishes off the chart core, its global line energy is exactly the localized
H¹ derivative energy.  No immersion or ambient Euclidean metric is used.
-/

noncomputable section
set_option autoImplicit false

open Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace SteklovLean.BoundaryMeasureTangentialH1

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartGlobalBoundaryMeasure FullChartBoundaryParameter
open FullChartBoundaryTransition
open BoundaryInverseParameter BoundaryRealL2
open BoundaryWeakParameter
open FullChartGlobalZeroTraceLocal
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open BoundaryMeasureSobolevSpace

/-- Exact line energy of the inverse-scale derivative of a real circle L²
field. The normalized circle Haar measure contributes the factor `2π`. -/
theorem integral_inverseScaleDerivative_sq {scale : ℝ} (hs : 0 < scale)
    (v : CircleL2) :
    (∫ t in Ioo (-scale * Real.pi) (scale * Real.pi),
      (scale⁻¹ * v (angleParameter scale t)) ^ 2) =
      (2 * Real.pi / scale) * ‖v‖ ^ 2 := by
  have hv : (∫ θ, v θ ^ 2 ∂CircleMeasure) = ‖v‖ ^ 2 := by
    rw [← MS.eLpNorm_toReal_sq (Lp.memLp v), Lp.norm_def]
  simp_rw [mul_pow]
  rw [integral_const_mul, restrict_Ioo_eq_restrict_Ioc,
    integral_angleParameter_window hs (fun θ ↦ v θ ^ 2)
      ((Lp.stronglyMeasurable v).measurable.pow_const 2), hv]
  field_simp [hs.ne']

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {ν : Measure M} {r : ℕ}
  {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C ν P Q scale)

include A in
/-- Every compact parameter core lies strictly in the localization's
fundamental line window. -/
theorem coreParameters_subset_window (i : Fin r) :
    coreParameters e C (P i) ⊆ Ioo (-scale * Real.pi) (scale * Real.pi) := by
  intro t ht
  have ht' : t ∈ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
      coreBoundary e C (P i) := by
    simpa only [coreParameters] using ht
  have H := abs_lt.mp
    (BoundaryMeasureSobolevSpace.Localization.support_margin A i t ht')
  have hs := mul_pos A.positive_scale Real.pi_pos
  constructor <;> nlinarith [H.1, H.2]

/-- Weak derivative uniqueness identifies any geometric line derivative of
the actual localized boundary value with the inverse-scale derivative carried
by the physical H¹ graph.  This is the interface needed to plug a Green first
trace into the measure-independent tangential energy estimate. -/
theorem lineDerivative_eq_localDerivativeOne
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) (i : Fin r)
    (q d : ℝ → ℝ)
    (hvalue : (fun t ↦ A.localize (A.physical (by norm_num) u) i
        (angleParameter scale t)) =ᵐ[
          volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi))] q)
    (hweak : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume q d 1
      (Ioo (-scale * Real.pi) (scale * Real.pi))) :
    d =ᵐ[volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi))]
      fun t ↦ scale⁻¹ * A.localDerivativeOne u i (angleParameter scale t) := by
  have H := A.localDerivativeOne_weakLine u i
  have H' := H.congr_ae_on ((ae_restrict_iff' measurableSet_Ioo).mp hvalue)
    (.of_forall fun _ _ ↦ rfl)
  exact (ae_restrict_iff' measurableSet_Ioo).mpr
    (hweak.unique_on isOpen_Ioo H')

/-- A line field supported on the geometric chart core and equal on the
fundamental window to the inverse-scale weak derivative of a physical H¹
localization has exactly the expected global L² energy. -/
theorem integral_sq_eq_localDerivativeOne
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) (i : Fin r) (f : ℝ → ℝ)
    (hzero : ∀ᵐ t ∂volume, t ∉ coreParameters e C (P i) → f t = 0)
    (heq : f =ᵐ[volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi))]
      fun t ↦ scale⁻¹ * A.localDerivativeOne u i (angleParameter scale t)) :
    (∫ t, f t ^ 2) = (2 * Real.pi / scale) * ‖A.localDerivativeOne u i‖ ^ 2 := by
  have hcore := coreParameters_subset_window A i
  calc
    _ = ∫ t in Ioo (-scale * Real.pi) (scale * Real.pi), f t ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hzero] with t ht htI
      rw [ht (fun htK ↦ htI (hcore htK)), zero_pow (by decide : 2 ≠ 0)]
    _ = ∫ t in Ioo (-scale * Real.pi) (scale * Real.pi),
        (scale⁻¹ * A.localDerivativeOne u i (angleParameter scale t)) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [heq] with t ht
      rw [ht]
    _ = _ := integral_inverseScaleDerivative_sq A.positive_scale (A.localDerivativeOne u i)

/-- Consequently, a supported geometric derivative trace has the exact H¹
energy as soon as its value trace is the actual physical localization. -/
theorem integral_lineDerivative_sq_eq_localDerivativeOne
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) (i : Fin r)
    (q d : ℝ → ℝ)
    (hzero : ∀ᵐ t ∂volume, t ∉ coreParameters e C (P i) → d t = 0)
    (hvalue : (fun t ↦ A.localize (A.physical (by norm_num) u) i
        (angleParameter scale t)) =ᵐ[
          volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi))] q)
    (hweak : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume q d 1
      (Ioo (-scale * Real.pi) (scale * Real.pi))) :
    (∫ t, d t ^ 2) = (2 * Real.pi / scale) * ‖A.localDerivativeOne u i‖ ^ 2 :=
  integral_sq_eq_localDerivativeOne A u i d hzero
    (lineDerivative_eq_localDerivativeOne A u i q d hvalue hweak)

/-- Specialization to a genuine upper-half-plane Green witness.  Its first
tangential trace is already proved to be the global weak derivative of its
value trace, so only the physical value identification and core support remain
for the geometric layer. -/
theorem integral_greenFirstTrace_one_sq_eq_localDerivativeOne
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) (i : Fin r)
    {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H)
    (hzero : ∀ᵐ t ∂volume,
      t ∉ coreParameters e C (P i) → G.firstTrace 1 t = 0)
    (hvalue : (fun t ↦ A.localize (A.physical (by norm_num) u) i
        (angleParameter scale t)) =ᵐ[
          volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi))]
        G.valueTrace) :
    (∫ t, G.firstTrace 1 t ^ 2) =
      (2 * Real.pi / scale) * ‖A.localDerivativeOne u i‖ ^ 2 :=
  integral_lineDerivative_sq_eq_localDerivativeOne A u i G.valueTrace
    (G.firstTrace 1) hzero hvalue
      ((HalfSpaceGreenTangentialTrace.weakLine G).restrict (subset_univ _))

set_option maxHeartbeats 500000 in
/-- The sum of any such geometric tangential energies and the physical L²
energy is bounded by the genuine physical H¹ norm. -/
theorem sum_tangential_physical_sq_le_h1
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)) (f : Fin r → ℝ → ℝ)
    (hzero : ∀ i, ∀ᵐ t ∂volume, t ∉ coreParameters e C (P i) → f i t = 0)
    (heq : ∀ i, f i =ᵐ[volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi))]
      fun t ↦ scale⁻¹ * A.localDerivativeOne u i (angleParameter scale t)) :
    (∑ i, ∫ t, f i t ^ 2) + ‖A.physical (by norm_num) u‖ ^ 2 ≤
      (1 + 2 * Real.pi / scale) * ‖u‖ ^ 2 := by
  have hderiv : (∑ i, ‖A.localDerivativeOne u i‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [A.norm_one_sq_eq_weak_energy]
    apply le_trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      le_add_of_nonneg_left (sq_nonneg ‖A.localize (A.physical (by norm_num) u) i‖)))
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hphysical : ‖A.physical (by norm_num) u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (A.norm_physical_le (by norm_num) u) 2
  have hfactor : 0 ≤ 2 * Real.pi / scale :=
    div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) A.positive_scale.le
  simp_rw [integral_sq_eq_localDerivativeOne A u _ _ (hzero _) (heq _)]
  rw [← Finset.mul_sum]
  have H := add_le_add (mul_le_mul_of_nonneg_left hderiv hfactor) hphysical
  simpa only [add_mul, one_mul, add_comm] using H

/-- A finite family of genuine Green line traces is therefore controlled by
the physical H¹ norm once each value trace and weak tangential derivative
has been identified.  The geometric Rellich layer only has to provide these
three local facts. -/
theorem sum_lineDerivative_physical_sq_le_h1
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1))
    (q d : Fin r → ℝ → ℝ)
    (hzero : ∀ i, ∀ᵐ t ∂volume,
      t ∉ coreParameters e C (P i) → d i t = 0)
    (hvalue : ∀ i,
      (fun t ↦ A.localize (A.physical (by norm_num) u) i
        (angleParameter scale t)) =ᵐ[
          volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi))] q i)
    (hweak : ∀ i, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (q i) (d i) 1 (Ioo (-scale * Real.pi) (scale * Real.pi))) :
    (∑ i, ∫ t, d i t ^ 2) + ‖A.physical (by norm_num) u‖ ^ 2 ≤
      (1 + 2 * Real.pi / scale) * ‖u‖ ^ 2 :=
  sum_tangential_physical_sq_le_h1 A u d hzero
    (fun i ↦ lineDerivative_eq_localDerivativeOne A u i (q i) (d i)
      (hvalue i) (hweak i))

/-- Finite Green witnesses with the actual localized boundary values have
their total tangential trace energy controlled by physical H¹. -/
theorem sum_greenFirstTrace_one_physical_sq_le_h1
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1))
    {f : Fin r → CoordinatePlane → ℝ}
    {J : Fin r → Fin 2 → CoordinatePlane → ℝ}
    {H : Fin r → Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : ∀ i, UpperGreenW22Data (f i) (J i) (H i))
    (hzero : ∀ i, ∀ᵐ t ∂volume,
      t ∉ coreParameters e C (P i) → (G i).firstTrace 1 t = 0)
    (hvalue : ∀ i,
      (fun t ↦ A.localize (A.physical (by norm_num) u) i
        (angleParameter scale t)) =ᵐ[
          volume.restrict (Ioo (-scale * Real.pi) (scale * Real.pi))]
        (G i).valueTrace) :
    (∑ i, ∫ t, (G i).firstTrace 1 t ^ 2) +
        ‖A.physical (by norm_num) u‖ ^ 2 ≤
      (1 + 2 * Real.pi / scale) * ‖u‖ ^ 2 :=
  sum_lineDerivative_physical_sq_le_h1 A u
    (fun i ↦ (G i).valueTrace) (fun i ↦ (G i).firstTrace 1) hzero hvalue
      (fun i ↦ (HalfSpaceGreenTangentialTrace.weakLine (G i)).restrict (subset_univ _))

end SteklovLean.BoundaryMeasureTangentialH1

section AxiomCheck

/-- info: 'SteklovLean.BoundaryMeasureTangentialH1.integral_inverseScaleDerivative_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureTangentialH1.integral_inverseScaleDerivative_sq

/-- info: 'SteklovLean.BoundaryMeasureTangentialH1.coreParameters_subset_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureTangentialH1.coreParameters_subset_window

/-- info: 'SteklovLean.BoundaryMeasureTangentialH1.integral_sq_eq_localDerivativeOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureTangentialH1.integral_sq_eq_localDerivativeOne

/-- info: 'SteklovLean.BoundaryMeasureTangentialH1.lineDerivative_eq_localDerivativeOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureTangentialH1.lineDerivative_eq_localDerivativeOne

/-- info: 'SteklovLean.BoundaryMeasureTangentialH1.integral_lineDerivative_sq_eq_localDerivativeOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureTangentialH1.integral_lineDerivative_sq_eq_localDerivativeOne

/-- info: 'SteklovLean.BoundaryMeasureTangentialH1.integral_greenFirstTrace_one_sq_eq_localDerivativeOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureTangentialH1.integral_greenFirstTrace_one_sq_eq_localDerivativeOne

/-- info: 'SteklovLean.BoundaryMeasureTangentialH1.sum_tangential_physical_sq_le_h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureTangentialH1.sum_tangential_physical_sq_le_h1

/-- info: 'SteklovLean.BoundaryMeasureTangentialH1.sum_lineDerivative_physical_sq_le_h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureTangentialH1.sum_lineDerivative_physical_sq_le_h1

/-- info: 'SteklovLean.BoundaryMeasureTangentialH1.sum_greenFirstTrace_one_physical_sq_le_h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureTangentialH1.sum_greenFirstTrace_one_physical_sq_le_h1

end AxiomCheck
