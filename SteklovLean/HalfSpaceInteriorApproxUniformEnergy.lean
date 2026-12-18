module

public import SteklovLean.HalfSpaceTotalSourceEnergy
public import SteklovLean.HalfSpaceInwardMollifier
public import SteklovLean.HalfSpaceWeakTraceInequality
public import SteklovLean.HalfSpaceDifferenceSupport
public import SteklovLean.EnergyBoundaryC2Tests
public import SteklovLean.HalfSpaceWeakFirstApprox

@[expose] public section

/-!
# Uniform boundary energy from an interior H² approximation

This file isolates the analytic tail of the half-space difference-quotient
argument.  Once the localized weak equation and ellipticity comparison have
produced the displayed source-energy inequality, an arbitrary genuine
`InteriorApprox` supplies every approximation and convergence hypothesis
needed to absorb the undifferentiated `L²` source.  No reference to the
original global physical solution remains.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators

namespace SteklovLean.HalfSpaceInteriorApproxUniformEnergy

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceDirichletDifference
open HalfSpaceInwardMollifier HalfSpaceWeakTraceInequality HalfSpaceWeakFirstApprox

local notation "ν" => volume.restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}

/-- The uniform-estimate part of the boundary difference argument, stated for
an arbitrary half-space `W²,²` approximation.  The input inequality is exactly
the output of the localized weak equation plus the coefficient comparison;
the conclusion is uniform in every sufficiently small signed tangential step.
-/
theorem uniform_of_source_energy
    (data : HalfSpaceWeakFirstApprox.Approx f J)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (R : CoordinatePlane → ℝ) (hR : MemLp R 2 ν)
    (δ κ B C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (henergy : ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      let Q := difference (fun x ↦ (η x) ^ 2 * difference f a x) (-a)
      κ ^ 2 * (∫ x, (η x) ^ 2 *
          ∑ i : Fin 2, (difference (J i) a x) ^ 2 ∂ν) ≤
        -(2 * κ) * (∫ x, R x * Q x ∂ν) +
          B * (∫ x, ∑ i : Fin 2, (J i x) ^ 2 ∂ν) +
          C * D * (∫ x, (difference f a x) ^ 2 ∂ν)) :
    ∃ N : ℝ, 0 < N ∧ ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      Integrable (fun x ↦ (η x) ^ 2 *
        ∑ i : Fin 2, (difference (J i) a x) ^ 2) ν ∧
      (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
        (difference (J i) a x) ^ 2 ∂ν) ≤ N := by
  have hseqL (n : ℕ) : MemLp (data.seq n) 2 ν :=
    memLp_restrict_of_smooth (data.seq_contDiff n).continuous
      (data.seq_hasCompactSupport n)
  have hseqD2 (n : ℕ) : ContDiffOn ℝ 2 (data.seq n) upperHalfPlane :=
    (data.seq_contDiff n).contDiffOn.of_le (by norm_num)
  have hseqD1 (n : ℕ) : ContDiffOn ℝ 1 (data.seq n) upperHalfPlane :=
    (hseqD2 n).of_le (by norm_num)
  have hseqFirst (n : ℕ) : MemLp (withinPartial (data.seq n) 1) 2 ν :=
    memLp_withinPartial (hseqD1 n) (data.seq_hasCompactSupport n) 1 2
  have htendstoFirst : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ withinPartial (data.seq n) 1 x - J 1 x) 2 ν).toReal)
      atTop (𝓝 0) := by
    apply (data.tendsto_first 1).congr
    intro n
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [withinPartial, ((data.seq_contDiff n).differentiable (by simp) x).fderivWithin
      (uniqueDiffOn_upper x hx)]
  let N := ((2 * B + 4 * κ ^ 2 * D + 2 * C * D) *
      (∫ x, ∑ i : Fin 2, (J i x) ^ 2 ∂ν) +
      8 * (∫ x, (R x) ^ 2 ∂ν)) / κ ^ 2
  refine ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hscalar : (∫ x, (difference f a x) ^ 2 ∂ν) ≤
      ∫ x, ∑ i : Fin 2, (J i x) ^ 2 ∂ν := by
    have hs := (HalfSpaceWeakDifferenceBound.integral_sq hseqD1 hseqL
      data.value_memLp data.tendsto_value hseqFirst (data.first_memLp 1)
      htendstoFirst a).2
    have hm := (HalfSpaceTotalSourceEnergy.directional η
      (hη.of_le (by norm_num)) hηc J data.first_memLp a (tsupport η)).2
    exact hs.trans hm
  have hsource : ∀ ε : ℝ, 0 < ε →
      |∫ x, R x * difference (fun y ↦ (η y) ^ 2 * difference f a y) (-a) x ∂ν| ≤
        ε * (2 * (∫ x, (η x) ^ 2 *
          ∑ i : Fin 2, (difference (J i) a x) ^ 2 ∂ν) +
          8 * D * (∫ x, ∑ i : Fin 2, (J i x) ^ 2 ∂ν)) +
        (4 * ε)⁻¹ * (∫ x, (R x) ^ 2 ∂ν) := by
    intro ε hε
    exact (HalfSpaceTotalSourceEnergy.source_bound η hη hηc J hseqD2
      hseqL data.value_memLp data.tendsto_value hseqFirst data.first_memLp
      htendstoFirst a D ε hD hε hR hηsq hηderiv).2
  have hb := HalfSpaceTotalSourceEnergy.absorb hκ hC hD hscalar
    (henergy a ha) hsource
  refine ⟨(HalfSpaceEnergyIntegration.terms η (hη.of_le (by norm_num)) hηc
    J J f data.first_memLp data.first_memLp data.value_memLp a).1, ?_⟩
  exact hb.trans (le_max_left N 1)

/-- Complete generic half-space energy cycle.  A fixed-step weak equation for
the smooth compact approximants and the pointwise coefficient comparison are
enough to produce a step-uniform tangential gradient estimate for the weak
`W²,²` limit.  This is the reusable form needed when the scalar is itself a
derivative of an earlier solution. -/
theorem uniform_of_approximant_equation
    (data : HalfSpaceWeakFirstApprox.Approx f J)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (A : Fin 2 → CoordinatePlane → ℝ) (R : CoordinatePlane → ℝ)
    (hA : ∀ i, MemLp (A i) 2 ν) (hR : MemLp R 2 ν)
    (δ κ B C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hequation : ∀ (n : ℕ) (a : ℝ), ‖boundaryPoint (-a)‖ < δ →
      let φ := difference
        (fun x ↦ (η x) ^ 2 * difference (data.seq n) a x) (-a)
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, A i x * withinPartial φ i x) =
        ∫ x in upperHalfPlane, R x * φ x)
    (hcompare : ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      ∀ᵐ x ∂ν,
        κ ^ 2 * ((η x) ^ 2 *
          ∑ i : Fin 2, (difference (J i) a x) ^ 2) ≤
        2 * κ * (∑ i : Fin 2, difference (A i) a x *
          ((η x) ^ 2 * difference (J i) a x +
            fderiv ℝ (fun y ↦ (η y) ^ 2) x (coordinateAxis i) *
              difference f a x)) +
        B * (∑ i : Fin 2, (J i x) ^ 2) +
          C * D * (difference f a x) ^ 2) :
    ∃ N : ℝ, 0 < N ∧ ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      Integrable (fun x ↦ (η x) ^ 2 *
        ∑ i : Fin 2, (difference (J i) a x) ^ 2) ν ∧
      (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
        (difference (J i) a x) ^ 2 ∂ν) ≤ N := by
  have hseqL (n : ℕ) : MemLp (data.seq n) 2 ν :=
    memLp_restrict_of_smooth (data.seq_contDiff n).continuous
      (data.seq_hasCompactSupport n)
  have hseqD2 (n : ℕ) : ContDiffOn ℝ 2 (data.seq n) upperHalfPlane :=
    (data.seq_contDiff n).contDiffOn.of_le (by norm_num)
  have hseqD1 (n : ℕ) : ContDiffOn ℝ 1 (data.seq n) upperHalfPlane :=
    (hseqD2 n).of_le (by norm_num)
  have hseqFirst (n : ℕ) (i : Fin 2) :
      MemLp (withinPartial (data.seq n) i) 2 ν :=
    memLp_withinPartial (hseqD1 n) (data.seq_hasCompactSupport n) i 2
  have htendstoFirst (i : Fin 2) : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ withinPartial (data.seq n) i x - J i x) 2 ν).toReal)
      atTop (𝓝 0) := by
    apply (data.tendsto_first i).congr
    intro n
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [withinPartial, ((data.seq_contDiff n).differentiable (by simp) x).fderivWithin
      (uniqueDiffOn_upper x hx)]
  apply uniform_of_source_energy data η hη hηc D hD hηsq hηderiv R hR
    δ κ B C hκ hC
  intro a ha
  have hneg : ‖boundaryPoint (-a)‖ < δ := by
    have hn : boundaryPoint (-a) = -boundaryPoint a := by
      ext i
      fin_cases i <;> simp [boundaryPoint]
    simpa only [hn, norm_neg] using ha
  have hlim := HalfSpaceDoubleDifferenceLimit.equation A R hA hR η
    (hη.of_le (by norm_num)) hηc hseqD2 data.seq_hasCompactSupport hseqL
    data.value_memLp data.first_memLp data.tendsto_value htendstoFirst a
    (fun n ↦ hequation n a hneg)
  have hηsqSupport : HasCompactSupport (fun x ↦ (η x) ^ 2) := by
    have hh := hηc.mul_left (f := η)
    change HasCompactSupport (fun x ↦ η x * η x) at hh
    simpa only [pow_two] using hh
  have hflux := HalfSpaceDifferenceFluxEquation.cutoff A R f J hA hR
    data.value_memLp data.first_memLp (fun x ↦ (η x) ^ 2)
    ((hη.pow 2).of_le (by norm_num)) hηsqSupport a hlim.2.2
  have hb := HalfSpaceEnergyIntegration.bound η (hη.of_le (by norm_num))
    hηc J A f data.first_memLp hA data.value_memLp a κ B (C * D)
    (hcompare a ha)
  rw [hflux.2.2] at hb
  simpa only [mul_neg, neg_mul] using hb

/-- Generic boundary difference estimate directly from a localized weak
equation.  The supplied approximation sequence is required to vanish
pointwise on the flat boundary.  A single cutoff allowance then makes every
double-difference member an admissible compact Dirichlet test, while the
coefficient comparison supplies coercivity. -/
theorem uniform_of_weak_equation
    (data : HalfSpaceWeakFirstApprox.Approx f J)
    (hboundary : ∀ n t, data.seq n (boundaryPoint t) = 0)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (U : Set CoordinatePlane) (hU : IsOpen U)
    (hηU : tsupport η ∩ upperHalfPlane ⊆ U)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (A : Fin 2 → CoordinatePlane → ℝ) (R : CoordinatePlane → ℝ)
    (hA : ∀ i, MemLp (A i) 2 ν) (hR : MemLp R 2 ν)
    (hweak : ∀ φ : CoordinatePlane → ℝ,
      ContDiffOn ℝ 2 φ upperHalfPlane → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, A i x * withinPartial φ i x) =
        ∫ x in upperHalfPlane, R x * φ x)
    (δ₀ κ B C : ℝ) (hδ₀ : 0 < δ₀) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hcompare : ∀ a : ℝ, ‖boundaryPoint a‖ < δ₀ →
      ∀ᵐ x ∂ν,
        κ ^ 2 * ((η x) ^ 2 *
          ∑ i : Fin 2, (difference (J i) a x) ^ 2) ≤
        2 * κ * (∑ i : Fin 2, difference (A i) a x *
          ((η x) ^ 2 * difference (J i) a x +
            fderiv ℝ (fun y ↦ (η y) ^ 2) x (coordinateAxis i) *
              difference f a x)) +
        B * (∑ i : Fin 2, (J i x) ^ 2) +
          C * D * (difference f a x) ^ 2) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (J i) a x) ^ 2) ν ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (J i) a x) ^ 2 ∂ν) ≤ N := by
  obtain ⟨δ₁, hδ₁, hsupport⟩ :=
    HalfSpaceDifferenceSupport.small_cutoff hηc hU hηU
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hcycle := uniform_of_approximant_equation data η hη hηc D hD
    hηsq hηderiv A R hA hR δ κ B C hκ hC
    (fun n a ha ↦ by
      let φ := difference
        (fun x ↦ (η x) ^ 2 * difference (data.seq n) a x) (-a)
      have htest := test_admissible
        ((data.seq_contDiff n).contDiffOn.of_le (by norm_num))
        (data.seq_hasCompactSupport n) (hboundary n) η
        (hη.of_le (by norm_num)) a
      have htest' : ContDiffOn ℝ 1 φ upperHalfPlane ∧
          HasCompactSupport φ ∧ ∀ t, φ (boundaryPoint t) = 0 := by
        simpa only [φ] using htest
      have hreg := EnergyBoundaryC2Tests.difference_c2
        (((hη.of_le (by norm_num)).contDiffOn.pow 2).mul
          (EnergyBoundaryC2Tests.difference_c2
            ((data.seq_contDiff n).contDiffOn.of_le (by norm_num)) a)) (-a)
      apply hweak φ hreg htest'.2.1 htest'.2.2
      exact hsupport (data.seq n) a
        (ha.trans_le (min_le_right δ₀ δ₁)))
    (fun a ha ↦ hcompare a (ha.trans_le (min_le_left δ₀ δ₁)))
  obtain ⟨N, hN, hbound⟩ := hcycle
  exact ⟨δ, N, hδ, hN, min_le_left _ _, hbound⟩

/-- Smooth-test version of `uniform_of_weak_equation`.  This is the natural
interface for a weak equation obtained by tangentially differentiating
another half-space equation.  The actual double-difference tests generated
by the energy argument are globally smooth, so no density enlargement of the
differentiated equation is required. -/
theorem uniform_of_smooth_weak_equation
    (data : HalfSpaceWeakFirstApprox.Approx f J)
    (hboundary : ∀ n t, data.seq n (boundaryPoint t) = 0)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (U : Set CoordinatePlane) (hU : IsOpen U)
    (hηU : tsupport η ∩ upperHalfPlane ⊆ U)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (A : Fin 2 → CoordinatePlane → ℝ) (R : CoordinatePlane → ℝ)
    (hA : ∀ i, MemLp (A i) 2 ν) (hR : MemLp R 2 ν)
    (hweak : ∀ φ : CoordinatePlane → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, A i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, R x * φ x)
    (δ₀ κ B C : ℝ) (hδ₀ : 0 < δ₀) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hcompare : ∀ a : ℝ, ‖boundaryPoint a‖ < δ₀ →
      ∀ᵐ x ∂ν,
        κ ^ 2 * ((η x) ^ 2 *
          ∑ i : Fin 2, (difference (J i) a x) ^ 2) ≤
        2 * κ * (∑ i : Fin 2, difference (A i) a x *
          ((η x) ^ 2 * difference (J i) a x +
            fderiv ℝ (fun y ↦ (η y) ^ 2) x (coordinateAxis i) *
              difference f a x)) +
        B * (∑ i : Fin 2, (J i x) ^ 2) +
          C * D * (difference f a x) ^ 2) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (J i) a x) ^ 2) ν ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (J i) a x) ^ 2 ∂ν) ≤ N := by
  obtain ⟨δ₁, hδ₁, hsupport⟩ :=
    HalfSpaceDifferenceSupport.small_cutoff hηc hU hηU
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hcycle := uniform_of_approximant_equation data η hη hηc D hD
    hηsq hηderiv A R hA hR δ κ B C hκ hC
    (fun n a ha ↦ by
      let φ := difference
        (fun x ↦ (η x) ^ 2 * difference (data.seq n) a x) (-a)
      have htest := test_admissible
        ((data.seq_contDiff n).contDiffOn.of_le (by norm_num))
        (data.seq_hasCompactSupport n) (hboundary n) η
        (hη.of_le (by norm_num)) a
      have htest' : HasCompactSupport φ ∧
          ∀ t, φ (boundaryPoint t) = 0 := by
        simpa only [φ] using htest.2
      have hreg : ContDiff ℝ ∞ φ := by
        simpa only [φ] using difference_contDiff
          ((hη.pow 2).mul (difference_contDiff (data.seq_contDiff n) a)) (-a)
      calc
        (∫ x in upperHalfPlane,
            ∑ i : Fin 2, A i x * withinPartial φ i x) =
            ∫ x in upperHalfPlane,
              ∑ i : Fin 2, A i x *
                fderiv ℝ φ x (coordinateAxis i) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
          apply Finset.sum_congr rfl
          intro i hi
          rw [withinPartial,
            (hreg.differentiable (by simp) x).fderivWithin
              (uniqueDiffOn_upper x hx)]
        _ = ∫ x in upperHalfPlane, R x * φ x :=
          hweak φ hreg htest'.1 htest'.2
            (hsupport (data.seq n) a
              (ha.trans_le (min_le_right δ₀ δ₁))))
    (fun a ha ↦ hcompare a (ha.trans_le (min_le_left δ₀ δ₁)))
  obtain ⟨N, hN, hbound⟩ := hcycle
  exact ⟨δ, N, hδ, hN, min_le_left _ _, hbound⟩

end SteklovLean.HalfSpaceInteriorApproxUniformEnergy

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceInteriorApproxUniformEnergy.uniform_of_source_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxUniformEnergy.uniform_of_source_energy

/-- info: 'SteklovLean.HalfSpaceInteriorApproxUniformEnergy.uniform_of_approximant_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxUniformEnergy.uniform_of_approximant_equation

/-- info: 'SteklovLean.HalfSpaceInteriorApproxUniformEnergy.uniform_of_weak_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxUniformEnergy.uniform_of_weak_equation

/-- info: 'SteklovLean.HalfSpaceInteriorApproxUniformEnergy.uniform_of_smooth_weak_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxUniformEnergy.uniform_of_smooth_weak_equation

end AxiomCheck
