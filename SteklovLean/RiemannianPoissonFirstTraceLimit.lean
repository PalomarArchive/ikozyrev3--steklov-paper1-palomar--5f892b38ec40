module

public import SteklovLean.FullChartH32PoissonPlateauPush
public import SteklovLean.HalfSpaceTangentialTrace
public import SteklovLean.HalfSpaceWeakTraceInequality
public import SteklovLean.FiniteDataPoissonTruncation
public import SteklovLean.FinitePoissonFieldAlgebra
public import SteklovLean.RiemannianBoundaryConormalReturn
public import SteklovLean.RiemannianPoissonFiniteFamilyEstimate

@[expose] public section

/-!
# Coordinate first traces of the intrinsic Poisson collar

This file packages the two literal boundary derivatives of each finite
plateau Poisson field as line `L²` classes.  Their norm is controlled by the
complete one-sided seven-slot energy, without using an immersion.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonFirstTraceLimit

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartH32PoissonPlateauPush
open FullChartH32PoissonApproximation FullChartAffineWeakJet
open FiniteCircleSobolevSynthesis FinitePoissonClassicalJet
open FinitePoissonPlateauCompactEnergy HalfSpacePlateauJetMultiplier
open ScaledClassicalJet GenuineWeakW22 BoundaryLinePeriodization
open HalfSpaceSmoothGreenWitness
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWithinGreen HalfSpaceWithinApprox
open HalfSpaceBoundaryLimits HalfSpaceTangentialTrace
open HalfSpaceWeakTraceInequality HalfSpaceMollifierApprox
open FiniteDataPoissonTruncation FinitePoissonFieldAlgebra
open RiemannianBoundaryConormalReturn FullChartGlobalBoundaryMeasure
open RiemannianPoissonFiniteFamilyEstimate

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch
    ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- The actual one-sided coordinate scalar of one finite plateau Poisson
field. -/
def localCoordinatePoisson {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) : CoordinatePlane → ℝ :=
  scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
    (unscaledFinitePoisson ha g N i)

theorem localCoordinatePoisson_contDiffOn {a : ℝ} (ha : 0 < a)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContDiffOn ℝ 2 (localCoordinatePoisson e C P Q R ha scale g N i)
      upperHalfPlane := by
  let φ := coordinatePlateauMultiplier e C P Q R i
  let f := unscaledFinitePoisson ha g N i
  have hmap : ContDiff ℝ ∞ (ScaledClassicalJet.physicalAngleMap scale) := by
    unfold ScaledClassicalJet.physicalAngleMap
    exact cle.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).div_const scale).add contDiff_const))
  exact (coordinatePlateauMultiplier_contDiffOn e C P Q R i).mul
    (((unscaledFinitePoisson_smooth ha g N i).comp hmap).of_le
      (by norm_num)).contDiffOn

theorem localCoordinatePoisson_compactSupport {a : ℝ} (ha : 0 < a)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    HasCompactSupport (localCoordinatePoisson e C P Q R ha scale g N i) :=
  (coordinatePlateauMultiplier_compactSupport e C P Q R i).mul_right

/-- The canonical line `L²` class of either coordinate first derivative. -/
def localFirstTrace {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (j : Fin 2) : LineL2 :=
  firstL2 (interiorApprox
    (localCoordinatePoisson_contDiffOn e C P Q R ha scale g N i)
    (localCoordinatePoisson_compactSupport e C P Q R ha scale g N i)) j

/-- The packaged class is represented by the literal one-sided boundary
derivative of the finite coordinate Poisson field. -/
theorem localFirstTrace_coe_ae {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (j : Fin 2) :
    (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ withinPartial
        (localCoordinatePoisson e C P Q R ha scale g N i) j
        (boundaryPoint t) := by
  let A := interiorApprox
    (localCoordinatePoisson_contDiffOn e C P Q R ha scale g N i)
    (localCoordinatePoisson_compactSupport e C P Q R ha scale g N i)
  exact (firstL2_coe_ae A j).trans
    (firstTrace_interiorApprox
      (localCoordinatePoisson_contDiffOn e C P Q R ha scale g N i)
      (localCoordinatePoisson_compactSupport e C P Q R ha scale g N i) j)

private theorem first_sq_le_energy (q : CoordinatePlane → ℝ) (j : Fin 2) :
    weakLpTerm (withinPartial q j) (volume.restrict upperHalfPlane) ^ 2 ≤
      upperWithinJetLpEnergy q := by
  have hvalue : 0 ≤ weakLpTerm q (volume.restrict upperHalfPlane) ^ 2 :=
    sq_nonneg _
  have hsecond : 0 ≤ ∑ k : Fin 2, ∑ l : Fin 2,
      weakLpTerm (withinPartial (withinPartial q k) l)
        (volume.restrict upperHalfPlane) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hj : weakLpTerm (withinPartial q j)
      (volume.restrict upperHalfPlane) ^ 2 ≤
      ∑ k : Fin 2, weakLpTerm (withinPartial q k)
        (volume.restrict upperHalfPlane) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg
      (weakLpTerm (withinPartial q k)
        (volume.restrict upperHalfPlane))) (Finset.mem_univ j)
  unfold upperWithinJetLpEnergy
  change weakLpTerm (withinPartial q j) (volume.restrict upperHalfPlane) ^ 2 ≤
    weakLpTerm q (volume.restrict upperHalfPlane) ^ 2 +
      (∑ k : Fin 2, weakLpTerm (withinPartial q k)
        (volume.restrict upperHalfPlane) ^ 2) +
      ∑ k : Fin 2, ∑ l : Fin 2,
        weakLpTerm (withinPartial (withinPartial q k) l)
          (volume.restrict upperHalfPlane) ^ 2
  linarith

private theorem second_sq_le_energy (q : CoordinatePlane → ℝ)
    (i j : Fin 2) :
    weakLpTerm (withinPartial (withinPartial q i) j)
        (volume.restrict upperHalfPlane) ^ 2 ≤
      upperWithinJetLpEnergy q := by
  have hvalue : 0 ≤ weakLpTerm q (volume.restrict upperHalfPlane) ^ 2 :=
    sq_nonneg _
  have hfirst : 0 ≤ ∑ k : Fin 2,
      weakLpTerm (withinPartial q k)
        (volume.restrict upperHalfPlane) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinner : weakLpTerm (withinPartial (withinPartial q i) j)
      (volume.restrict upperHalfPlane) ^ 2 ≤
      ∑ l : Fin 2, weakLpTerm (withinPartial (withinPartial q i) l)
        (volume.restrict upperHalfPlane) ^ 2 :=
    Finset.single_le_sum (fun l _ ↦ sq_nonneg
      (weakLpTerm (withinPartial (withinPartial q i) l)
        (volume.restrict upperHalfPlane))) (Finset.mem_univ j)
  have hinner_nonneg (k : Fin 2) : 0 ≤ ∑ l : Fin 2,
      weakLpTerm (withinPartial (withinPartial q k) l)
        (volume.restrict upperHalfPlane) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsecond : weakLpTerm (withinPartial (withinPartial q i) j)
      (volume.restrict upperHalfPlane) ^ 2 ≤
      ∑ k : Fin 2, ∑ l : Fin 2,
        weakLpTerm (withinPartial (withinPartial q k) l)
          (volume.restrict upperHalfPlane) ^ 2 :=
    hinner.trans (Finset.single_le_sum
      (fun k _ ↦ hinner_nonneg k) (Finset.mem_univ i))
  unfold upperWithinJetLpEnergy
  change weakLpTerm (withinPartial (withinPartial q i) j)
      (volume.restrict upperHalfPlane) ^ 2 ≤
    weakLpTerm q (volume.restrict upperHalfPlane) ^ 2 +
      (∑ k : Fin 2, weakLpTerm (withinPartial q k)
        (volume.restrict upperHalfPlane) ^ 2) +
      ∑ k : Fin 2, ∑ l : Fin 2,
        weakLpTerm (withinPartial (withinPartial q k) l)
          (volume.restrict upperHalfPlane) ^ 2
  linarith

/-- Either boundary first derivative has squared line-`L²` norm controlled
by twice the complete one-sided coordinate-jet energy. -/
theorem norm_localFirstTrace_sq_le_two_mul_energy {a : ℝ} (ha : 0 < a)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (j : Fin 2) :
    ‖localFirstTrace e C P Q R ha scale g N i j‖ ^ 2 ≤
      2 * upperWithinJetLpEnergy
        (localCoordinatePoisson e C P Q R ha scale g N i) := by
  let q := localCoordinatePoisson e C P Q R ha scale g N i
  let hq := localCoordinatePoisson_contDiffOn e C P Q R ha scale g N i
  let hqc := localCoordinatePoisson_compactSupport e C P Q R ha scale g N i
  let A := interiorApprox hq hqc
  have ht := weak_l2_firstTrace_sq_le (toUpperHalfW22Approx A) j
  have hfirst := first_sq_le_energy q j
  have hsecond := second_sq_le_energy q j 0
  change ‖firstL2 A j‖ ^ 2 ≤ 2 * upperWithinJetLpEnergy q
  have hnorm : ‖firstL2 A j‖ =
      (eLpNorm (firstTrace A j) 2 volume).toReal := by
    unfold firstL2
    exact Lp.norm_toLp _ _
  have htraceMem : MemLp (firstTrace A j) 2 volume :=
    (exists_firstTrace A j).choose_spec.1
  have htraceSq : (eLpNorm (firstTrace A j) 2 volume).toReal ^ 2 =
      ∫ t, (firstTrace A j t) ^ 2 :=
    toReal_eLpNorm_sq htraceMem
  rw [hnorm, htraceSq]
  change (∫ t, (firstTrace A j t) ^ 2) ≤ _
  change (∫ t, (firstTrace A j t) ^ 2) ≤ _ at ht
  rw [← toReal_eLpNorm_sq (A.first_memLp j),
    ← toReal_eLpNorm_sq (A.second_memLp j 0)] at ht
  unfold weakLpTerm at hfirst hsecond
  exact ht.trans (by linarith)

/-- For one patch, a single collar width and constant control both
coordinate first traces of every Fourier truncation. -/
theorem exists_localFirstTrace_norm_bound {scale : ℝ} (hscale : 0 < scale)
    (i : Fin r) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ) (j : Fin 2),
        ‖localFirstTrace e C P Q R ha scale g N i j‖ ≤ B * ‖g i‖ := by
  obtain ⟨a, ha, D, hD, henergy⟩ :=
    exists_upperWithinJetLpEnergy_coordinatePlateauFinitePoisson_le_boundaryNorm
      e C P Q R hscale i
  let B := Real.sqrt (2 * D)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨a, ha, B, hB, fun g N j ↦ ?_⟩
  have htrace := norm_localFirstTrace_sq_le_two_mul_energy
    e C P Q R ha scale g N i j
  have henergy' : upperWithinJetLpEnergy
      (localCoordinatePoisson e C P Q R ha scale g N i) ≤ D * ‖g i‖ ^ 2 := by
    simpa only [localCoordinatePoisson] using henergy g N
  have hsqB : B ^ 2 = 2 * D := by
    dsimp only [B]
    exact Real.sq_sqrt (mul_nonneg (by norm_num) hD)
  have hright : 0 ≤ B * ‖g i‖ := mul_nonneg hB (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  calc
    ‖localFirstTrace e C P Q R ha scale g N i j‖ ^ 2 ≤
        2 * upperWithinJetLpEnergy
          (localCoordinatePoisson e C P Q R ha scale g N i) := htrace
    _ ≤ 2 * (D * ‖g i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left henergy' (by norm_num)
    _ = (B * ‖g i‖) ^ 2 := by rw [mul_pow, hsqB]; ring

/-- The coordinate plateau scalar is exactly linear in its finite boundary
datum. -/
theorem localCoordinatePoisson_sub {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g d : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    localCoordinatePoisson e C P Q R ha scale (g - d) N i =
      localCoordinatePoisson e C P Q R ha scale g N i -
        localCoordinatePoisson e C P Q R ha scale d N i := by
  funext x
  unfold localCoordinatePoisson scaledPlateauProduct unscaledFinitePoisson
  rw [localFinitePoissonField_sub]
  simp only [Pi.sub_apply]
  ring

/-- A later Fourier window leaves the coordinate plateau scalar of already
truncated data unchanged. -/
theorem localCoordinatePoisson_poissonTruncData_of_le {a : ℝ} (ha : 0 < a)
    (scale : ℝ) (g : Data r (3 / 2)) {N L : ℕ} (hNL : N ≤ L)
    (i : Fin r) :
    localCoordinatePoisson e C P Q R ha scale (poissonTruncData g N) L i =
      localCoordinatePoisson e C P Q R ha scale g N i := by
  funext x
  unfold localCoordinatePoisson scaledPlateauProduct unscaledFinitePoisson
  rw [localFinitePoissonField_poissonTruncData_of_le _ _ hNL]

/-- Linearity persists for each literal `L²` boundary first trace. -/
theorem localFirstTrace_sub {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g d : Data r (3 / 2)) (N : ℕ) (i : Fin r) (j : Fin 2) :
    localFirstTrace e C P Q R ha scale (g - d) N i j =
      localFirstTrace e C P Q R ha scale g N i j -
        localFirstTrace e C P Q R ha scale d N i j := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_sub
      (localFirstTrace e C P Q R ha scale g N i j)
      (localFirstTrace e C P Q R ha scale d N i j),
    localFirstTrace_coe_ae e C P Q R ha scale (g - d) N i j,
    localFirstTrace_coe_ae e C P Q R ha scale g N i j,
    localFirstTrace_coe_ae e C P Q R ha scale d N i j] with t hsub ht hg hd
  rw [hsub, ht]
  simp only [Pi.sub_apply]
  rw [hg, hd, localCoordinatePoisson_sub e C P Q R ha scale g d N i]
  have hx : boundaryPoint t ∈ upperHalfPlane := by
    change 0 ≤ boundaryPoint t 0
    simp [boundaryPoint]
  unfold withinPartial
  rw [fderivWithin_sub (uniqueDiffOn_upper _ hx)
    ((localCoordinatePoisson_contDiffOn e C P Q R ha scale g N i).differentiableOn
      (by norm_num) _ hx)
    ((localCoordinatePoisson_contDiffOn e C P Q R ha scale d N i).differentiableOn
      (by norm_num) _ hx)]
  exact sub_apply _ _ _

/-- The line trace inherits exact nesting of the Fourier windows. -/
theorem localFirstTrace_poissonTruncData_of_le {a : ℝ} (ha : 0 < a)
    (scale : ℝ) (g : Data r (3 / 2)) {N L : ℕ} (hNL : N ≤ L)
    (i : Fin r) (j : Fin 2) :
    localFirstTrace e C P Q R ha scale (poissonTruncData g N) L i j =
      localFirstTrace e C P Q R ha scale g N i j := by
  apply Lp.ext
  filter_upwards [
    localFirstTrace_coe_ae e C P Q R ha scale (poissonTruncData g N) L i j,
    localFirstTrace_coe_ae e C P Q R ha scale g N i j] with t ht hg
  rw [ht, hg, localCoordinatePoisson_poissonTruncData_of_le
    e C P Q R ha scale g hNL i]

/-- Exact Fourier-tail identity for either local coordinate first trace. -/
theorem localFirstTrace_sub_eq_tail {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) {N L : ℕ} (hNL : N ≤ L)
    (i : Fin r) (j : Fin 2) :
    localFirstTrace e C P Q R ha scale g L i j -
        localFirstTrace e C P Q R ha scale g N i j =
      localFirstTrace e C P Q R ha scale
        (g - poissonTruncData g N) L i j := by
  rw [← localFirstTrace_poissonTruncData_of_le
    e C P Q R ha scale g hNL i j]
  exact (localFirstTrace_sub e C P Q R ha scale
    g (poissonTruncData g N) L i j).symm

private theorem local_norm_le_data_norm (d : Data r (3 / 2)) (i : Fin r) :
    ‖d i‖ ≤ ‖d‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_data_sq r d]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖d k‖) (Finset.mem_univ i)

/-- A single collar choice makes the intrinsic second-order family and both
local boundary first traces Cauchy at once.  This prevents the trace limit
from being attached to a different existential collar than the harmonic
Poisson lift. -/
theorem exists_joint_cauchy_familyCarrier_localFirstTrace
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
      ∀ g : Data r (3 / 2),
        CauchySeq (familyCarrier e mu C rho delta hE hrho hpos
          P Q R a ha scale g) ∧
        ∀ i j, CauchySeq (fun N ↦
          localFirstTrace e C P Q R (ha i) scale g N i j) := by
  obtain ⟨a, ha, B, hB, KE, hKE, hbound⟩ :=
    exists_familyCarrier_norm_and_energy_bound
      e mu C rho delta hE hrho hpos P Q R hscale
  refine ⟨a, ha, fun g ↦ ?_⟩
  constructor
  · rw [Metric.cauchySeq_iff]
    intro eps heps
    have ht : Tendsto (fun N ↦ B * ‖g - poissonTruncData g N‖)
        atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_norm_sub_poissonTruncData g).const_mul B
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (eps / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have htail {L : ℕ} (hNL : N ≤ L) :
        dist (familyCarrier e mu C rho delta hE hrho hpos
            P Q R a ha scale g L)
          (familyCarrier e mu C rho delta hE hrho hpos
            P Q R a ha scale g N) ≤
          B * ‖g - poissonTruncData g N‖ := by
      rw [dist_eq_norm,
        familyCarrier_sub_eq_tail e mu C rho delta hE hrho hpos
          P Q R a ha scale g hNL]
      exact (hbound _ L).1
    have hm' := htail hm
    have hn' := htail hn
    have hsmall := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hB (norm_nonneg _))] at hsmall
    calc
      dist (familyCarrier e mu C rho delta hE hrho hpos
          P Q R a ha scale g m)
          (familyCarrier e mu C rho delta hE hrho hpos
            P Q R a ha scale g n) ≤
        dist (familyCarrier e mu C rho delta hE hrho hpos
            P Q R a ha scale g m)
            (familyCarrier e mu C rho delta hE hrho hpos
              P Q R a ha scale g N) +
          dist (familyCarrier e mu C rho delta hE hrho hpos
            P Q R a ha scale g N)
            (familyCarrier e mu C rho delta hE hrho hpos
              P Q R a ha scale g n) := dist_triangle _ _ _
      _ ≤ B * ‖g - poissonTruncData g N‖ +
          B * ‖g - poissonTruncData g N‖ := by
        gcongr
        simpa only [dist_comm] using hn'
      _ < eps := by linarith

  · intro i j
    let BT := Real.sqrt (2 * KE i)
    have hBT : 0 ≤ BT := Real.sqrt_nonneg _
    have htrace (d : Data r (3 / 2)) (L : ℕ) :
        ‖localFirstTrace e C P Q R (ha i) scale d L i j‖ ≤
          BT * ‖d i‖ := by
      have ht := norm_localFirstTrace_sq_le_two_mul_energy
        e C P Q R (ha i) scale d L i j
      have he : upperWithinJetLpEnergy
          (localCoordinatePoisson e C P Q R (ha i) scale d L i) ≤
          KE i * ‖d i‖ ^ 2 := by
        simpa only [localCoordinatePoisson] using (hbound d L).2 i
      have hsquare : BT ^ 2 = 2 * KE i := by
        dsimp only [BT]
        exact Real.sq_sqrt (mul_nonneg (by norm_num) (hKE i))
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hBT (norm_nonneg _))).mp
      calc
        ‖localFirstTrace e C P Q R (ha i) scale d L i j‖ ^ 2 ≤
            2 * upperWithinJetLpEnergy
              (localCoordinatePoisson e C P Q R (ha i) scale d L i) := ht
        _ ≤ 2 * (KE i * ‖d i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left he (by norm_num)
        _ = (BT * ‖d i‖) ^ 2 := by rw [mul_pow, hsquare]; ring
    rw [Metric.cauchySeq_iff]
    intro eps heps
    have ht : Tendsto (fun N ↦ BT * ‖g - poissonTruncData g N‖)
        atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_norm_sub_poissonTruncData g).const_mul BT
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (eps / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have htail {L : ℕ} (hNL : N ≤ L) :
        dist (localFirstTrace e C P Q R (ha i) scale g L i j)
          (localFirstTrace e C P Q R (ha i) scale g N i j) ≤
          BT * ‖g - poissonTruncData g N‖ := by
      rw [dist_eq_norm, localFirstTrace_sub_eq_tail
        e C P Q R (ha i) scale g hNL i j]
      exact (htrace (g - poissonTruncData g N) L).trans
        (mul_le_mul_of_nonneg_left
          (local_norm_le_data_norm (g - poissonTruncData g N) i) hBT)
    have hm' := htail hm
    have hn' := htail hn
    have hsmall := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hBT (norm_nonneg _))] at hsmall
    calc
      dist (localFirstTrace e C P Q R (ha i) scale g m i j)
          (localFirstTrace e C P Q R (ha i) scale g n i j) ≤
        dist (localFirstTrace e C P Q R (ha i) scale g m i j)
            (localFirstTrace e C P Q R (ha i) scale g N i j) +
          dist (localFirstTrace e C P Q R (ha i) scale g N i j)
            (localFirstTrace e C P Q R (ha i) scale g n i j) :=
        dist_triangle _ _ _
      _ ≤ BT * ‖g - poissonTruncData g N‖ +
          BT * ‖g - poissonTruncData g N‖ := by
        gcongr
        simpa only [dist_comm] using hn'
      _ < eps := by linarith

/-- Completeness turns the same-collar joint Cauchy package into an actual
intrinsic `W²˒²` completion limit together with both local first-trace
limits. -/
theorem exists_joint_familyCompletion_localFirstTrace_limits
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
      ∀ g : Data r (3 / 2),
        ∃ u : UniformSpace.Completion
            (RiemannianCompatibleWeakW22.CompatibleWeakW22
              (I e) mu (b e) rho delta hE (C.fullAtlas (I e))),
        ∃ v : Fin r → Fin 2 → LineL2,
          Tendsto (familyCompletion e mu C rho delta hE hrho hpos
            P Q R a ha scale g) atTop (nhds u) ∧
          ∀ i j, Tendsto (fun N ↦
            localFirstTrace e C P Q R (ha i) scale g N i j)
            atTop (nhds (v i j)) := by
  obtain ⟨a, ha, hcauchy⟩ :=
    exists_joint_cauchy_familyCarrier_localFirstTrace
      e C P Q R mu rho delta hE hrho hpos hscale
  refine ⟨a, ha, fun g ↦ ?_⟩
  have hcompletion : CauchySeq
      (familyCompletion e mu C rho delta hE hrho hpos
        P Q R a ha scale g) :=
    (UniformSpace.Completion.uniformContinuous_coe
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e)))).comp_cauchySeq
      (hcauchy g).1
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcompletion
  choose v hv using fun i j ↦
    cauchySeq_tendsto_of_complete ((hcauchy g).2 i j)
  exact ⟨u, v, hu, hv⟩

/-- One simultaneous choice of collar widths makes both local first traces
Cauchy for every complete finite `H³/²` datum. -/
theorem exists_cauchy_localFirstTrace {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
      ∃ B : Fin r → ℝ, (∀ i, 0 ≤ B i) ∧
        ∀ (g : Data r (3 / 2)) (i : Fin r) (j : Fin 2),
          CauchySeq (fun N ↦
            localFirstTrace e C P Q R (ha i) scale g N i j) := by
  choose a ha B hB hbound using fun i ↦
    exists_localFirstTrace_norm_bound e C P Q R hscale i
  refine ⟨a, ha, B, hB, fun g i j ↦ ?_⟩
  rw [Metric.cauchySeq_iff]
  intro eps heps
  have ht : Tendsto (fun N ↦ B i * ‖g - poissonTruncData g N‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_norm_sub_poissonTruncData g).const_mul (B i)
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (eps / 2) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have htail {L : ℕ} (hNL : N ≤ L) :
      dist (localFirstTrace e C P Q R (ha i) scale g L i j)
        (localFirstTrace e C P Q R (ha i) scale g N i j) ≤
        B i * ‖g - poissonTruncData g N‖ := by
    rw [dist_eq_norm, localFirstTrace_sub_eq_tail
      e C P Q R (ha i) scale g hNL i j]
    exact (hbound i (g - poissonTruncData g N) L j).trans
      (mul_le_mul_of_nonneg_left
        (local_norm_le_data_norm (g - poissonTruncData g N) i) (hB i))
  have hm' := htail hm
  have hn' := htail hn
  have hsmall := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (hB i) (norm_nonneg _))] at hsmall
  calc
    dist (localFirstTrace e C P Q R (ha i) scale g m i j)
        (localFirstTrace e C P Q R (ha i) scale g n i j) ≤
      dist (localFirstTrace e C P Q R (ha i) scale g m i j)
          (localFirstTrace e C P Q R (ha i) scale g N i j) +
        dist (localFirstTrace e C P Q R (ha i) scale g N i j)
          (localFirstTrace e C P Q R (ha i) scale g n i j) :=
      dist_triangle _ _ _
    _ ≤ B i * ‖g - poissonTruncData g N‖ +
        B i * ‖g - poissonTruncData g N‖ := by
      gcongr
      simpa only [dist_comm] using hn'
    _ < eps := by linarith

/-- Completeness of line `L²` supplies the two actual local first-trace
limits simultaneously over the finite collar family. -/
theorem exists_localFirstTrace_limits {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
      ∀ g : Data r (3 / 2),
        ∃ v : Fin r → Fin 2 → LineL2,
          ∀ i j, Tendsto (fun N ↦
            localFirstTrace e C P Q R (ha i) scale g N i j)
            atTop (𝓝 (v i j)) := by
  obtain ⟨a, ha, B, hB, hcauchy⟩ :=
    exists_cauchy_localFirstTrace e C P Q R hscale
  refine ⟨a, ha, fun g ↦ ?_⟩
  choose v hv using fun i j ↦
    cauchySeq_tendsto_of_complete (hcauchy g i j)
  exact ⟨v, hv⟩

/-- The local two-slot limits pass through the already constructed intrinsic
conormal return map.  Thus the finite Poisson conormals have one actual limit
in the canonical physical `L²(ds_g)`, with the exact unit-conormal
contraction displayed on every patch core. -/
def conormalFamilyReading
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (w : Fin r → Fin 2 → LineL2) : M → ℝ :=
  fun p ↦ ∑ i, (coreBoundary e C (P i)).indicator
    (fun x ↦ ∑ j,
      RiemannianChartConormal.conormalCoeff
        (I e) (b e) (C.centres (P i).chartIndex) j x *
      (w i j : ℝ → ℝ)
        (FullChartBoundaryTransition.boundaryCoordinate
          e (P i).modelPoint (C.centres (P i).chartIndex) x)) p

theorem exists_physicalConormalLimit
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (metric : ContMDiffRiemannianMetric
      ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
      (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) p))
    (hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    {scale : ℝ} (hscale : 0 < scale) :
    let _ : RiemannianBundle
        (fun p : M ↦ TangentSpace
          ((𝓡∂ 2).transContinuousLinearEquiv e) p) :=
      ⟨metric.toRiemannianMetric⟩
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
      ∀ g : Data r (3 / 2),
          ∃ T : (Fin r → Fin 2 → LineL2) →L[ℝ]
            RiemannianGlobalBoundaryMeasure.BoundaryL2
              e C metric hboundary,
          ∃ v : Fin r → Fin 2 → LineL2,
            Tendsto (fun N ↦ T (fun i j ↦
              localFirstTrace e C P Q R (ha i) scale g N i j))
              atTop (𝓝 (T v)) ∧
            (T v : M → ℝ) =ᵐ[
              RiemannianGlobalBoundaryMeasure.boundaryMeasure
                e C metric hboundary]
              fun p ↦ ∑ i,
                (coreBoundary e C (P i)).indicator
                  (fun x ↦ ∑ j,
                    RiemannianChartConormal.conormalCoeff
                      ((𝓡∂ 2).transContinuousLinearEquiv e)
                      (halfSpaceBasis e) (C.centres (P i).chartIndex) j x *
                    (v i j : ℝ → ℝ)
                      (FullChartBoundaryTransition.boundaryCoordinate
                        e (P i).modelPoint
                        (C.centres (P i).chartIndex) x)) p := by
  intro instMetric
  obtain ⟨a, ha, hlimits⟩ :=
    exists_localFirstTrace_limits e C P Q R hscale
  obtain ⟨T, hT⟩ := exists_conormalFamilyReturn
    e C metric hboundary P
  refine ⟨a, ha, fun g ↦ ?_⟩
  obtain ⟨v, hv⟩ := hlimits g
  refine ⟨T, v, ?_, ?_⟩
  · apply T.continuous.continuousAt.tendsto.comp
    exact tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ hv i j
  · exact hT v (fun i j ↦ (v i j : ℝ → ℝ))
      (fun _ _ ↦ Filter.EventuallyEq.rfl)

/-- The physical conormal limit and the intrinsic `W²˒²` completion
limit are obtained from literally the same finite Poisson family and the
same collar widths. -/
theorem exists_joint_completion_physicalConormalLimit
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (hboundary : IsCompact ((I e).boundary M))
    (hE : Module.finrank ℝ E = 2)
    {scale : ℝ} (hscale : 0 < scale) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
      ∀ g : Data r (3 / 2),
        ∃ u : UniformSpace.Completion
            (RiemannianCompatibleWeakW22.CompatibleWeakW22
              (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
                (C.fullAtlas (I e))),
        ∃ T : (Fin r → Fin 2 → LineL2) →L[ℝ]
            RiemannianGlobalBoundaryMeasure.BoundaryL2
              e C metric hboundary,
        ∃ v : Fin r → Fin 2 → LineL2,
          Tendsto (familyCompletion e (b e).addHaar C
            (fun _ : M ↦ 1) 0 hE continuous_const (fun _ ↦ zero_lt_one)
            P Q R a ha scale g) atTop (nhds u) ∧
          Tendsto (fun N ↦ T (fun i j ↦
            localFirstTrace e C P Q R (ha i) scale g N i j))
              atTop (nhds (T v)) ∧
          (∀ w : Fin r → Fin 2 → LineL2,
            (T w : M → ℝ) =ᵐ[
                RiemannianGlobalBoundaryMeasure.boundaryMeasure
                  e C metric hboundary]
              conormalFamilyReading e C P metric w) ∧
          (T v : M → ℝ) =ᵐ[
              RiemannianGlobalBoundaryMeasure.boundaryMeasure
                e C metric hboundary]
            fun p ↦ ∑ i,
              (coreBoundary e C (P i)).indicator
                (fun x ↦ ∑ j,
                  RiemannianChartConormal.conormalCoeff
                    (I e) (b e) (C.centres (P i).chartIndex) j x *
                  (v i j : ℝ → ℝ)
                    (FullChartBoundaryTransition.boundaryCoordinate
                      e (P i).modelPoint
                      (C.centres (P i).chartIndex) x)) p := by
  intro instMetric instContinuous instContDiff
  obtain ⟨a, ha, hlimits⟩ :=
    exists_joint_familyCompletion_localFirstTrace_limits
      e C P Q R (b e).addHaar (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) hscale
  obtain ⟨T, hT⟩ := exists_conormalFamilyReturn
    e C metric hboundary P
  refine ⟨a, ha, fun g ↦ ?_⟩
  obtain ⟨u, v, hu, hv⟩ := hlimits g
  refine ⟨u, T, v, hu, ?_, ?_, ?_⟩
  · apply T.continuous.continuousAt.tendsto.comp
    exact tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ hv i j
  · intro w
    change (T w : M → ℝ) =ᵐ[
        RiemannianGlobalBoundaryMeasure.boundaryMeasure
          e C metric hboundary]
      (fun p ↦ ∑ i, (coreBoundary e C (P i)).indicator
        (fun x ↦ ∑ j,
          RiemannianChartConormal.conormalCoeff
            (I e) (b e) (C.centres (P i).chartIndex) j x *
          (w i j : ℝ → ℝ)
            (FullChartBoundaryTransition.boundaryCoordinate
              e (P i).modelPoint (C.centres (P i).chartIndex) x)) p)
    exact hT w (fun i j ↦ (w i j : ℝ → ℝ))
      (fun _ _ ↦ Filter.EventuallyEq.rfl)
  · exact hT v (fun i j ↦ (v i j : ℝ → ℝ))
      (fun _ _ ↦ Filter.EventuallyEq.rfl)

end SteklovLean.RiemannianPoissonFirstTraceLimit

section AxiomCheck

open SteklovLean.RiemannianPoissonFirstTraceLimit

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.localFirstTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.localFirstTrace

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.localFirstTrace_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.localFirstTrace_coe_ae

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.norm_localFirstTrace_sq_le_two_mul_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.norm_localFirstTrace_sq_le_two_mul_energy

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.exists_localFirstTrace_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.exists_localFirstTrace_norm_bound

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.localFirstTrace_sub_eq_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.localFirstTrace_sub_eq_tail

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.exists_cauchy_localFirstTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.exists_cauchy_localFirstTrace

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.exists_localFirstTrace_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.exists_localFirstTrace_limits

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.exists_joint_cauchy_familyCarrier_localFirstTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.exists_joint_cauchy_familyCarrier_localFirstTrace

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.exists_joint_familyCompletion_localFirstTrace_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.exists_joint_familyCompletion_localFirstTrace_limits

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.exists_physicalConormalLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.exists_physicalConormalLimit

/-- info: 'SteklovLean.RiemannianPoissonFirstTraceLimit.exists_joint_completion_physicalConormalLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFirstTraceLimit.exists_joint_completion_physicalConormalLimit

end AxiomCheck
