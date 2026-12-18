module

public import SteklovLean.ProductCollarPoissonHalfEnergy
public import SteklovLean.HalfSpacePlateauFirstEnergy
public import SteklovLean.FullChartH32PoissonPlateauPush

@[expose] public section

/-! # Compatible first- and second-order bounds for the same Poisson collar

One geometric choice of collar controls first-order energy at boundary H1/2
scale and retains the existing H3/2 estimate for the complete second jet.
-/

noncomputable section
open Manifold MeasureTheory Set Function Filter
open scoped Manifold ContDiff BigOperators Topology

namespace SteklovLean.FullChartPoissonFirstCoordinateEstimate
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartH32PoissonApproximation FullChartH32PoissonPlateauPush
open HalfSpaceW22Extension HalfSpaceSmoothGreenWitness FinitePoissonClassicalJet
open FiniteCircleSobolevSynthesis FullChartPhysicalSobolevSpace
open HalfSpacePlateauJetMultiplier HalfSpacePlateauFirstEnergy
open FinitePoissonFirstCompactWindowEstimate ScaledClassicalJet
open FinitePoissonPlateauCompactEnergy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

/-- The two bounds use exactly the same collar, cutoff scalar and finite
Fourier approximation. The varying first jet is measured at H1/2 scale. -/
theorem exists_joint_bounds {scale : ℝ} (hscale : 0 < scale) (i : Fin r) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
          (unscaledFinitePoisson ha g N i)
        upperWithinFirstLpEnergy q ≤
          B1 * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2 ∧
        upperWithinJetLpEnergy q ≤ B2 * ‖g i‖ ^ 2 := by
  let φ := coordinatePlateauMultiplier e C P Q R i
  have hφ : ContDiffOn ℝ 2 φ upperHalfPlane :=
    coordinatePlateauMultiplier_contDiffOn e C P Q R i
  obtain ⟨a, R0, ha, hR0, hrect⟩ :=
    exists_coordinatePlateauMultiplier_support_rectangle e C P Q R i
  let K := Icc (-R0) R0
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨A, hA, hplateau⟩ := exists_integral_plateau_firstEnergy_le
    (scale := scale) hφ ha.le hK
  obtain ⟨D, hD, hfirst⟩ :=
    ProductCollarPoissonHalfEnergy.exists_compact_energy_bound
      (r := r) ha hscale hK
  obtain ⟨B, hB, hsecond⟩ :=
    exists_integral_coordinatePlateauFinitePoissonEnergy_le_boundaryNorm
      e C P Q R ha hscale hK i
  refine ⟨a, ha, 3 * (5 * A ^ 2) * D, 7 * B, by positivity, by positivity, ?_⟩
  intro g N q
  have hmap : ContDiff ℝ ∞ (physicalAngleMap scale) := by
    unfold physicalAngleMap
    exact cle.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).div_const scale).add contDiff_const))
  have hf := unscaledFinitePoisson_smooth ha g N i
  have hq : ContDiffOn ℝ 2 q upperHalfPlane :=
    hφ.mul ((hf.comp hmap).of_le (by norm_num)).contDiffOn
  have hqc : HasCompactSupport q :=
    (coordinatePlateauMultiplier_compactSupport e C P Q R i).mul_right
  have hqr : tsupport q ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-R0) R0) := by
    intro x hx
    exact hrect ⟨tsupport_mul_subset_left hx.1, hx.2⟩
  constructor
  · have hn (j : Fin r) : 0 ≤ ∫ s in (0 : ℝ)..a,
        compactClassicalScaledFirstSliceEnergy scale K (unscaledFinitePoisson ha g N j) s := by
      apply intervalIntegral.integral_nonneg ha.le
      intro s hs
      unfold compactClassicalScaledFirstSliceEnergy
      positivity
    have hi : (∫ s in (0 : ℝ)..a,
        compactClassicalScaledFirstSliceEnergy scale K (unscaledFinitePoisson ha g N i) s) ≤
        D * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2 :=
      (Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i)).trans (hfirst g N)
    calc
      upperWithinFirstLpEnergy q ≤ 3 * ∫ s in (0 : ℝ)..a,
          compactWithinFirstSliceEnergy K q s :=
        upperWithinFirstLpEnergy_le_compactWithinFirstEnergy hq hqc ha.le hR0.le hqr
      _ ≤ 3 * (5 * A ^ 2 * ∫ s in (0 : ℝ)..a,
          compactClassicalScaledFirstSliceEnergy scale K (unscaledFinitePoisson ha g N i) s) :=
        mul_le_mul_of_nonneg_left (hplateau _ hf) (by norm_num)
      _ ≤ 3 * (5 * A ^ 2 *
          (D * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2)) := by gcongr
      _ = _ := by ring
  · have heq : (∫ s in (0 : ℝ)..a, compactWithinJetSliceEnergy K q s) =
        ∫ s in (0 : ℝ)..a, compactPlateauScaledSliceEnergy scale K φ
          (unscaledFinitePoisson ha g N i) s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with s hs
      rw [uIoc_of_le ha.le] at hs
      unfold compactWithinJetSliceEnergy compactPlateauScaledSliceEnergy
      apply integral_congr_ae
      filter_upwards with t
      rw [withinJet_eq_classicalJet_of_pos (by simpa only [cle_symm_apply_zero] using hs.1)]
    calc
      upperWithinJetLpEnergy q ≤ 7 * ∫ s in (0 : ℝ)..a,
          compactWithinJetSliceEnergy K q s :=
        upperWithinJetLpEnergy_le_compactWithinJetEnergy hq hqc ha.le hR0.le hqr
      _ ≤ 7 * (B * ‖g i‖ ^ 2) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left (hsecond g N) (by norm_num)
      _ = _ := by ring

end SteklovLean.FullChartPoissonFirstCoordinateEstimate

section AxiomCheck

/-- info: 'SteklovLean.FullChartPoissonFirstCoordinateEstimate.exists_joint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstCoordinateEstimate.exists_joint_bounds

end AxiomCheck
