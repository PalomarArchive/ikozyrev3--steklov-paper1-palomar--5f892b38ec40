module

public import SteklovLean.FullChartH32PoissonChartPush
public import SteklovLean.FullChartFinitePatchAdapter
public import SteklovLean.FullChartBoundaryPlateau
public import SteklovLean.FullChartSmoothBoundaryScalar
public import SteklovLean.FinitePoissonClassicalJet
public import SteklovLean.HalfSpacePlateauJetMultiplier

@[expose] public section

/-!
# Plateau-supported finite Poisson chart pushes

The boundary partition already supplies smooth plateaus whose supports lie in the finite covering
regions.  Multiplying the chart-pushed Poisson fields by these fixed plateaus gives a common compact
physical support on which the complete boundary-chart W22 estimate applies.
-/

noncomputable section

open Manifold Set Function MeasureTheory
open scoped Manifold Topology ContDiff BigOperators ENNReal

namespace SteklovLean.FullChartH32PoissonPlateauPush

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter
open FullChartH32PoissonApproximation FullChartH32PoissonChartPush
open FullChartFinitePatchAdapter FiniteCircleSobolevSynthesis
open FullChartSmoothBoundaryScalar HalfSpaceW22Extension
open HalfSpaceSmoothGreenWitness FinitePoissonClassicalJet
open FullChartAffineWeakJet
open AffineHaarWeakTransport
open FullChartPlateauJetMultiplier
open HalfSpacePlateauJetMultiplier FinitePoissonClassicalCompactEnergy
open FinitePoissonPlateauCompactEnergy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : FullChartBoundaryPartition.Plateau Q)

/-- One chart-pushed finite Poisson field with the fixed subordinate plateau inserted. -/
def surfacePlateauLocalPoisson {a : ℝ} (ha : 0 < a) (scale : ℝ) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) : M → ℝ :=
  fun p ↦ R.cutoff i p * surfaceScaledLocalPoisson e C P ha scale g N i p

/-- The two fixed cutoff factors seen in the centered physical coordinates of one patch. -/
def coordinatePlateauMultiplier (i : Fin r) (x : CoordinatePlane) : ℝ :=
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let y := T.symm x
  (P i).cutoff y ^ 2 *
    R.cutoff i ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
      (C.centres (P i).chartIndex)).symm y)

/-- The coordinate multiplier has compact support because its first factor is the square of the
compactly supported patch cutoff pulled back by the centering affine homeomorphism. -/
theorem coordinatePlateauMultiplier_compactSupport (i : Fin r) :
    HasCompactSupport (coordinatePlateauMultiplier e C P Q R i) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  have hc : HasCompactSupport (fun x ↦ (P i).cutoff (T.symm x)) :=
    (P i).compact_cutoff.comp_homeomorph T.symm
  have hc2 : HasCompactSupport (fun x ↦ (P i).cutoff (T.symm x) ^ 2) := by
    rw [show (fun x ↦ (P i).cutoff (T.symm x) ^ 2) =
        fun x ↦ (P i).cutoff (T.symm x) * (P i).cutoff (T.symm x) by
      funext x; rw [pow_two]]
    exact hc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
  exact hc2.mul_right

/-- A single positive compact collar rectangle contains the part of the multiplier support in the
physical half-plane.  Its dimensions depend only on the fixed patch geometry. -/
theorem exists_coordinatePlateauMultiplier_support_rectangle (i : Fin r) :
    ∃ a R0 : ℝ, 0 < a ∧ 0 < R0 ∧
      tsupport (coordinatePlateauMultiplier e C P Q R i) ∩ upperHalfPlane ⊆
        cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-R0) R0) := by
  let S := tsupport (coordinatePlateauMultiplier e C P Q R i)
  have hS : IsCompact S := coordinatePlateauMultiplier_compactSupport e C P Q R i
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn
    ((continuous_apply (0 : Fin 2)).abs.continuousOn)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
    ((continuous_apply (1 : Fin 2)).abs.continuousOn)
  let a := max 1 A
  let R0 := max 1 B
  refine ⟨a, R0, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  rintro x ⟨hxS, hxU⟩
  have hx0 : (cle x).1 = x 0 := by
    rw [← cle_symm_apply_zero (cle x), cle.symm_apply_apply]
  have hx1 : (cle x).2 = x 1 := by
    rw [← cle_symm_apply_one (cle x), cle.symm_apply_apply]
  refine ⟨cle x, ⟨?_, ?_⟩, cle.symm_apply_apply x⟩
  · rw [hx0]
    refine ⟨hxU, ?_⟩
    have ha0 := hA x hxS
    simp only [Real.norm_eq_abs, abs_abs] at ha0
    exact (le_abs_self (x 0)).trans (ha0.trans (le_max_right _ _))
  · rw [hx1]
    have hb0 := hB x hxS
    simp only [Real.norm_eq_abs, abs_abs] at hb0
    have hb : |x 1| ≤ R0 := hb0.trans (le_max_right _ _)
    exact (abs_le.mp hb)

/-- The concrete two-cutoff coordinate multiplier is `C²` on the closed physical half-plane.
Regularity outside the chart target is obtained from the vanishing patch cutoff. -/
theorem coordinatePlateauMultiplier_contDiffOn (i : Fin r) :
    ContDiffOn ℝ 2 (coordinatePlateauMultiplier e C P Q R i) upperHalfPlane := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  have hT : ContDiff ℝ ∞ T.symm := by
    change ContDiff ℝ ∞ (fun y ↦ (coordinateFrame e).symm
      (y - (-coordinateFrame e (P i).modelPoint)))
    exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  intro x hx
  have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e (P i).modelPoint
    (P i).modelPoint_mem_frontier hx
  by_cases hS : T.symm x ∈ tsupport (P i).cutoff
  · have htarget := (P i).buffer_subset_target ((P i).support_range ⟨hS, hr⟩)
    have hR : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2
        (R.cutoff i) := (R.cutoff i).contMDiff.of_le (by norm_num)
    have hi := hR.contMDiffAt.comp_contMDiffWithinAt (T.symm x)
      (contMDiffWithinAt_extChartAt_symm_range (n := 2)
        (C.centres (P i).chartIndex) htarget)
    have hc := hi.contDiffWithinAt.comp x
      (hT.of_le (by norm_num)).contDiffAt.contDiffWithinAt
      (fun y hy ↦ FullChartBoundaryPullbackApprox.uncenter_mem_range e (P i).modelPoint
        (P i).modelPoint_mem_frontier hy)
    have hP : ContDiff ℝ 2 (P i).cutoff := (P i).smooth_cutoff.of_le (by norm_num)
    have hp : ContDiffWithinAt ℝ 2 ((P i).cutoff ∘ T.symm) upperHalfPlane x :=
      (hP.comp (hT.of_le (by norm_num))).contDiffAt.contDiffWithinAt
    exact (hp.pow 2).mul hc
  · have he := (notMem_tsupport_iff_eventuallyEq.mp hS).comp_tendsto
      hT.continuous.continuousAt
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    change (P i).cutoff (T.symm y) = 0 at hy
    simp [coordinatePlateauMultiplier, T, hy]

/-- On the genuine closed half-plane, the standard localized chart reading of the surface lift is
literally the fixed coordinate multiplier times the controlled scaled finite Poisson scalar. -/
theorem scalar_surfacePlateauLocalPoisson_eq_coordinate_product
    {a : ℝ} (ha : 0 < a) (scale : ℝ) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    scalar e C (P i) (surfacePlateauLocalPoisson e C P Q R ha scale g N i) x =
      coordinatePlateauMultiplier e C P Q R i x *
        scaledFinitePoisson ha scale g N i x := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let y := T.symm x
  have hyr : y ∈ Set.range ((𝓡∂ 2).transContinuousLinearEquiv e) :=
    FullChartBoundaryPullbackApprox.uncenter_mem_range e (P i).modelPoint
      (P i).modelPoint_mem_frontier hx
  by_cases hy0 : (P i).cutoff y = 0
  · simp [scalar, coordinatePlateauMultiplier, T, y, hy0]
  · have hys : y ∈ tsupport (P i).cutoff := subset_tsupport _ hy0
    have hyb : y ∈ (P i).buffer := (P i).support_range ⟨hys, hyr⟩
    have hyt := (P i).buffer_subset_target hyb
    have hyp : (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
        (C.centres (P i).chartIndex)).symm y ∈
        (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source := by
      simpa only [extChartAt_source] using
        (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres (P i).chartIndex)).map_target hyt
    change (P i).cutoff y *
      (R.cutoff i ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
        (C.centres (P i).chartIndex)).symm y) *
        ChartPush.chartPush ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres (P i).chartIndex)
          (ambientScaledLocalPoisson e C P ha scale g N i)
          ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
            (C.centres (P i).chartIndex)).symm y)) = _
    rw [ChartPush.chartPush_eq_of_mem _ _ _ hyp,
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
        (C.centres (P i).chartIndex)).right_inv hyt,
      ambientScaledLocalPoisson_eq_cutoff_mul_scaledFinitePoisson]
    have hcenter : cle.symm (centeredPair e C P i y) = x := by
      unfold centeredPair
      change cle.symm (cle (T y)) = x
      rw [ContinuousLinearEquiv.symm_apply_apply, T.apply_symm_apply]
    rw [hcenter]
    simp only [coordinatePlateauMultiplier, T, y]
    ring

/-- The complete one-sided coordinate two-jet of the actual surface representative is the jet
whose compact collar energy was estimated below.  This identifies all seven readings at once,
including the boundary slice, without extending the chart multiplier across the boundary. -/
theorem withinJet_scalar_surfacePlateauLocalPoisson
    {a : ℝ} (ha : 0 < a) (scale : ℝ) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    withinJet
        (scalar e C (P i) (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) x =
      withinJet
        (scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
          (unscaledFinitePoisson ha g N i)) x := by
  apply withinJet_congr (x := x) _ hx
  intro y hy
  rw [scalar_surfacePlateauLocalPoisson_eq_coordinate_product e C P Q R ha scale g N i hy,
    scaledFinitePoisson_eq_comp]
  rfl

/-- The concrete two-cutoff coordinate representative of one surface patch has a uniform
integrated ordered `W²,²` bound by the local boundary `H³/²` norm. -/
theorem exists_integral_coordinatePlateauFinitePoissonEnergy_le_boundaryNorm
    {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    {K : Set ℝ} (hK : IsCompact K) (i : Fin r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Data r (3 / 2)) (N : ℕ),
      (∫ s in (0 : ℝ)..a,
        compactPlateauScaledSliceEnergy scale K
          (coordinatePlateauMultiplier e C P Q R i)
          (unscaledFinitePoisson ha g N i) s) ≤ B * ‖g i‖ ^ 2 := by
  obtain ⟨A, hA, hplateau⟩ :=
    exists_integral_compactPlateauScaledEnergy_le_of_contDiffOn
      (coordinatePlateauMultiplier_contDiffOn e C P Q R i) ha.le hK
  obtain ⟨D, hD, hpoisson⟩ :=
    exists_integral_compactClassicalFinitePoissonEnergy_le_boundaryNorm
      (r := r) ha hscale hK
  refine ⟨70 * A ^ 2 * D, mul_nonneg (by positivity) hD, fun g N ↦ ?_⟩
  calc
    (∫ s in (0 : ℝ)..a,
        compactPlateauScaledSliceEnergy scale K
          (coordinatePlateauMultiplier e C P Q R i)
          (unscaledFinitePoisson ha g N i) s) ≤
        70 * A ^ 2 * ∫ s in (0 : ℝ)..a,
          compactClassicalScaledSliceEnergy scale K
            (unscaledFinitePoisson ha g N i) s :=
      hplateau _ (unscaledFinitePoisson_smooth ha g N i)
    _ ≤ 70 * A ^ 2 * (D * ‖g i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hpoisson g i N) (by positivity)
    _ = 70 * A ^ 2 * D * ‖g i‖ ^ 2 := by ring

/-- The same estimate written directly for the genuine chart scalar of the surface lift.  Thus
the analytic bound now controls its value, both first derivatives, and all four ordered second
derivatives in the actual one-sided chart coordinates. -/
theorem exists_integral_withinJet_scalar_surfacePlateauLocalPoisson_le_boundaryNorm
    {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    {K : Set ℝ} (hK : IsCompact K) (i : Fin r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Data r (3 / 2)) (N : ℕ),
      (∫ s in (0 : ℝ)..a, ∫ t in K,
        energy (withinJet
          (scalar e C (P i) (surfacePlateauLocalPoisson e C P Q R ha scale g N i))
          (cle.symm (s, t)))) ≤ B * ‖g i‖ ^ 2 := by
  obtain ⟨B, hB, henergy⟩ :=
    exists_integral_coordinatePlateauFinitePoissonEnergy_le_boundaryNorm
      e C P Q R ha hscale hK i
  refine ⟨B, hB, fun g N ↦ ?_⟩
  calc
    (∫ s in (0 : ℝ)..a, ∫ t in K,
        energy (withinJet
          (scalar e C (P i) (surfacePlateauLocalPoisson e C P Q R ha scale g N i))
          (cle.symm (s, t)))) =
        ∫ s in (0 : ℝ)..a,
          compactPlateauScaledSliceEnergy scale K
            (coordinatePlateauMultiplier e C P Q R i)
            (unscaledFinitePoisson ha g N i) s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with s hs
      rw [uIoc_of_le ha.le] at hs
      unfold compactPlateauScaledSliceEnergy
      apply integral_congr_ae
      filter_upwards with t
      have hx : cle.symm (s, t) ∈ upperHalfPlane := by
        change 0 ≤ (cle.symm (s, t)) 0
        simpa only [cle_symm_apply_zero] using hs.1.le
      rw [withinJet_scalar_surfacePlateauLocalPoisson e C P Q R ha scale g N i hx,
        withinJet_eq_classicalJet_of_pos]
      simpa only [cle_symm_apply_zero] using hs.1
    _ ≤ B * ‖g i‖ ^ 2 := henergy g N

/-- All seven genuine upper-half-plane `L²` readings of the concrete coordinate lift are bounded
uniformly by the local boundary `H³/²` norm.  This is the quantitative input expected by the
physical boundary-chart estimate. -/
theorem exists_upperWithinJetLpEnergy_coordinatePlateauFinitePoisson_le_boundaryNorm
    {scale : ℝ} (hscale : 0 < scale) (i : Fin r) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Data r (3 / 2)) (N : ℕ),
      upperWithinJetLpEnergy
        (scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
          (unscaledFinitePoisson ha g N i)) ≤
        B * ‖g i‖ ^ 2 := by
  let φ := coordinatePlateauMultiplier e C P Q R i
  obtain ⟨a, R0, ha, hR0, hrect⟩ :=
    exists_coordinatePlateauMultiplier_support_rectangle e C P Q R i
  obtain ⟨B, hB, hactual⟩ :=
    exists_integral_withinJet_scalar_surfacePlateauLocalPoisson_le_boundaryNorm
      e C P Q R ha hscale (isCompact_Icc : IsCompact (Icc (-R0) R0)) i
  refine ⟨a, ha, 7 * B, mul_nonneg (by norm_num) hB, fun g N ↦ ?_⟩
  let f := unscaledFinitePoisson ha g N i
  let q := scaledPlateauProduct φ scale f
  have hmap : ContDiff ℝ ∞ (ScaledClassicalJet.physicalAngleMap scale) := by
    unfold ScaledClassicalJet.physicalAngleMap
    exact cle.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).div_const scale).add contDiff_const))
  have hf : ContDiff ℝ ∞ f := unscaledFinitePoisson_smooth _ g N i
  have hq : ContDiffOn ℝ 2 q upperHalfPlane := by
    exact (coordinatePlateauMultiplier_contDiffOn e C P Q R i).mul
      ((hf.comp hmap).of_le (by norm_num)).contDiffOn
  have hqc : HasCompactSupport q :=
    (coordinatePlateauMultiplier_compactSupport e C P Q R i).mul_right
  have hqrect : tsupport q ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-R0) R0) := by
    intro x hx
    exact hrect ⟨tsupport_mul_subset_left hx.1, hx.2⟩
  have hLp := upperWithinJetLpEnergy_le_compactWithinJetEnergy hq hqc ha.le hR0.le hqrect
  have hJeq :
      (∫ s in (0 : ℝ)..a, compactWithinJetSliceEnergy (Icc (-R0) R0) q s) =
        ∫ s in (0 : ℝ)..a, ∫ t in Icc (-R0) R0,
        energy (withinJet
            (scalar e C (P i) (surfacePlateauLocalPoisson e C P Q R
              ha scale g N i)) (cle.symm (s, t))) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ha.le] at hs
    unfold compactWithinJetSliceEnergy
    apply integral_congr_ae
    filter_upwards with t
    have hx : cle.symm (s, t) ∈ upperHalfPlane := by
      change 0 ≤ (cle.symm (s, t)) 0
      simpa only [cle_symm_apply_zero] using hs.1
    apply congrArg energy
    exact (withinJet_scalar_surfacePlateauLocalPoisson e C P Q R
      ha scale g N i hx).symm
  calc
    upperWithinJetLpEnergy
        (scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
          (unscaledFinitePoisson ha g N i)) ≤
        7 * ∫ s in (0 : ℝ)..a,
          compactWithinJetSliceEnergy (Icc (-R0) R0) q s := by
      simpa only [q, f, φ] using hLp
    _ = 7 * ∫ s in (0 : ℝ)..a, ∫ t in Icc (-R0) R0,
        energy (withinJet
          (scalar e C (P i) (surfacePlateauLocalPoisson e C P Q R
            ha scale g N i)) (cle.symm (s, t))) := by rw [hJeq]
    _ ≤ 7 * (B * ‖g i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hactual g N) (by norm_num)
    _ = (7 * B) * ‖g i‖ ^ 2 := by ring

theorem surfacePlateauLocalPoisson_contMDiff {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2
      (surfacePlateauLocalPoisson e C P Q R ha scale g N i) := by
  exact (R.cutoff i).contMDiff.of_le (by norm_num) |>.mul
    (surfaceScaledLocalPoisson_contMDiff e C P ha scale g N i)

/-- Inserting the pre-existing smooth plateau preserves full smoothness. -/
theorem surfacePlateauLocalPoisson_smooth {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞
      (surfacePlateauLocalPoisson e C P Q R ha scale g N i) := by
  exact (R.cutoff i).contMDiff.mul
    (surfaceScaledLocalPoisson_smooth e C P ha scale g N i)

/-- Its support is contained in the original finite covering region, uniformly in the Fourier
truncation index. -/
theorem surfacePlateauLocalPoisson_support {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    tsupport (surfacePlateauLocalPoisson e C P Q R ha scale g N i) ⊆ (P i).region := by
  exact tsupport_mul_subset_left.trans (R.support_region i)

theorem surfacePlateauLocalPoisson_compactSupport {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    HasCompactSupport (surfacePlateauLocalPoisson e C P Q R ha scale g N i) :=
  (P i).compact_core.of_isClosed_subset (isClosed_tsupport _)
    ((surfacePlateauLocalPoisson_support e C P Q R ha scale g N i).trans
      (P i).region_subset_core)

/-- The common compact support lies in the precise compact-estimate plateau obtained from the
same finite boundary patch. -/
theorem surfacePlateauLocalPoisson_support_compactRegion {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    tsupport (surfacePlateauLocalPoisson e C P Q R ha scale g N i) ⊆
      (asCompactPatch ((𝓡∂ 2).transContinuousLinearEquiv e) C (P i)).region :=
  (surfacePlateauLocalPoisson_support e C P Q R ha scale g N i).trans
    (region_subset_compactRegion ((𝓡∂ 2).transContinuousLinearEquiv e) C (P i))

/-- At the genuine boundary parameter, inserting the plateau only multiplies the prescribed
finite Poisson boundary field by the fixed physical cutoff. -/
theorem surfacePlateauLocalPoisson_parameter {a : ℝ} (ha : 0 < a) {scale : ℝ}
    (hscale : 0 < scale) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r)
    (theta : AddCircle (2 * Real.pi))
    (ht : BoundaryLinePeriodization.parameter scale theta ∈
      parameterDomain e (P i).modelPoint (C.centres (P i).chartIndex))
    (hp : physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
      (BoundaryLinePeriodization.parameter scale theta) ∈ (P i).core) :
    surfacePlateauLocalPoisson e C P Q R ha scale g N i
        (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
          (BoundaryLinePeriodization.parameter scale theta)) =
      R.cutoff i (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
          (BoundaryLinePeriodization.parameter scale theta)) *
        localFinitePoissonBoundaryField ha g N i theta := by
  unfold surfacePlateauLocalPoisson
  rw [surfaceScaledLocalPoisson_parameter e C P ha hscale g N i theta ht hp]

/-- On the support of the original physical partition weight, the plateau is one, so the
scale-correct chart push has exactly the prescribed finite Poisson boundary value. -/
theorem surfacePlateauLocalPoisson_parameter_of_mem_weightSupport {a : ℝ}
    (ha : 0 < a) {scale : ℝ} (hscale : 0 < scale) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) (theta : AddCircle (2 * Real.pi))
    (ht : BoundaryLinePeriodization.parameter scale theta ∈
      parameterDomain e (P i).modelPoint (C.centres (P i).chartIndex))
    (hw : physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
      (BoundaryLinePeriodization.parameter scale theta) ∈ tsupport (Q.weights i)) :
    surfacePlateauLocalPoisson e C P Q R ha scale g N i
        (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
          (BoundaryLinePeriodization.parameter scale theta)) =
      localFinitePoissonBoundaryField ha g N i theta := by
  let p := physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
    (BoundaryLinePeriodization.parameter scale theta)
  have hp : p ∈ (P i).core := (P i).region_subset_core (Q.subordinate i hw)
  rw [surfacePlateauLocalPoisson_parameter e C P Q R ha hscale g N i theta ht hp]
  rw [(R.one_near i).self_of_nhdsSet p hw, one_mul]

/-- The finite sum of plateau-supported local representatives. -/
def surfacePlateauPoissonSum {a : ℝ} (ha : 0 < a) (scale : ℝ) (g : Data r (3 / 2))
    (N : ℕ) : M → ℝ :=
  ∑ i, surfacePlateauLocalPoisson e C P Q R ha scale g N i

theorem surfacePlateauPoissonSum_contMDiff {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2
      (surfacePlateauPoissonSum e C P Q R ha scale g N) := by
  unfold surfacePlateauPoissonSum
  have h := ContMDiff.sum (t := Finset.univ)
    (fun i _ ↦ surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i)
  have heq : (∑ i, surfacePlateauLocalPoisson e C P Q R ha scale g N i) =
      fun x ↦ ∑ i, surfacePlateauLocalPoisson e C P Q R ha scale g N i x := by
    funext x
    exact Finset.sum_apply x Finset.univ _
  rw [heq]
  exact h

theorem surfacePlateauPoissonSum_compactSupport {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    HasCompactSupport (surfacePlateauPoissonSum e C P Q R ha scale g N) := by
  unfold surfacePlateauPoissonSum
  exact HasCompactSupport.finset_sum (s := Finset.univ)
    (fun i _ ↦ surfacePlateauLocalPoisson_compactSupport e C P Q R ha scale g N i)

end SteklovLean.FullChartH32PoissonPlateauPush

section AxiomCheck

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.coordinatePlateauMultiplier_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.coordinatePlateauMultiplier_contDiffOn

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.coordinatePlateauMultiplier_compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.coordinatePlateauMultiplier_compactSupport

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.exists_coordinatePlateauMultiplier_support_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.exists_coordinatePlateauMultiplier_support_rectangle

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.scalar_surfacePlateauLocalPoisson_eq_coordinate_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.scalar_surfacePlateauLocalPoisson_eq_coordinate_product

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.withinJet_scalar_surfacePlateauLocalPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.withinJet_scalar_surfacePlateauLocalPoisson

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.exists_integral_coordinatePlateauFinitePoissonEnergy_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.exists_integral_coordinatePlateauFinitePoissonEnergy_le_boundaryNorm

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.exists_integral_withinJet_scalar_surfacePlateauLocalPoisson_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.exists_integral_withinJet_scalar_surfacePlateauLocalPoisson_le_boundaryNorm

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.exists_upperWithinJetLpEnergy_coordinatePlateauFinitePoisson_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.exists_upperWithinJetLpEnergy_coordinatePlateauFinitePoisson_le_boundaryNorm

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson_smooth

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson_parameter

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson_parameter_of_mem_weightSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson_parameter_of_mem_weightSupport

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson_support_compactRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson_support_compactRegion

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauPoissonSum_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauPoissonSum_contMDiff

/-- info: 'SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauPoissonSum_compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonPlateauPush.surfacePlateauPoissonSum_compactSupport

end AxiomCheck
