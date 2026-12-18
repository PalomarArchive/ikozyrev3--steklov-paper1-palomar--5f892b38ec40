module

public import SteklovLean.RiemannianCenteredRawSecondReading
public import SteklovLean.AffineUpperWithinJetLpBound
public import SteklovLean.FullChartPlaneTransitionBounds
public import SteklovLean.RiemannianPoissonW12Estimate
public import SteklovLean.InvariantWeakWeightInclusion

@[expose] public section

/-!
# Local intrinsic second-order estimate for a Poisson collar

The exact intrinsic raw-second chart reading of one compactly supported
plateau Poisson scalar is compared with its already controlled one-sided
upper-half-plane jet.  The physical chart boundary is discarded using its
Haar-nullity, and the remaining affine transport uses the exact Haar
Jacobian.
-/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Module Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonLocalSecondEstimate

open GenuineWeakW22 InvariantWeakW22
open SmoothCompactRiemannianHessianFields
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open FullChartBoundaryPartition FullChartH32PoissonPlateauPush
open FullChartH32PoissonApproximation FiniteCircleSobolevSynthesis
open FullChartPlateauJetMultiplier ClosableManifold
open HalfSpaceW22Extension HalfSpaceWithinGreen HalfSpaceWithinApprox
open HalfSpaceSmoothGreenWitness
open HalfSpacePlateauJetMultiplier FinitePoissonPlateauCompactEnergy
open HalfSpacePlateauFirstEnergy
open FinitePoissonClassicalJet ScaledClassicalJet
open AffineHaarWeakTransport AffineUpperWithinJetLpBound
open FullChartPlaneTransitionBounds
open RiemannianPoissonW12Carrier RiemannianPoissonW12Estimate
open WeakW12Carrier WeakW12PlaneNorm

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

set_option linter.unusedSectionVars false in
/-- The frontier of the half-space model has zero Haar measure, so on a
measurable subset of a full chart target one may restrict to the honest
Euclidean chart domain without changing the measure. -/
theorem restrict_image_to_chartU (c : M) {Z : Set E}
    (hZT : Z ⊆ (extChartAt (I e) c).target) :
    mu.restrict Z = mu.restrict (Z ∩ chartU (I e) c) := by
  apply Measure.restrict_congr_set
  have hfront : ∀ᵐ y ∂mu, y ∉ frontier (range (I e)) := by
    rw [ae_iff]
    apply measure_mono_null
      (show {y : E | ¬y ∉ frontier (range (I e))} ⊆ frontier (range (I e)) by
        intro y hy
        simpa only [mem_ofPred_eq, not_not] using hy)
    exact measure_frontier_range_eq_zero (I e) mu
  filter_upwards [hfront] with y hy
  apply propext
  constructor
  · intro hyZ
    refine ⟨hyZ, hZT hyZ, ?_⟩
    have hyR := extChartAt_target_subset_range c (hZT hyZ)
    by_contra hni
    apply hy
    rw [(I e).isClosed_range.frontier_eq]
    exact ⟨hyR, hni⟩
  · exact And.left

/-- On the chart image of the support of one local plateau Poisson scalar,
each intrinsic raw ordered second coefficient is controlled by the complete
one-sided upper-half-plane jet energy. -/
theorem rawSecondChartReading_localPoisson_le_sqrt_energy
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (k : Fin r) (i j : Fin 2) :
    let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
    let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
      (unscaledFinitePoisson ha g N k)
    let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
      (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
      (intrinsicHessianField (I e) f)
    weakLpTerm (rawSecondChartReading (I e) u (P k).chartIndex i j)
        (mu.restrict (extChartAt (I e) (C.centres (P k).chartIndex) '' (P k).core)) ≤
      (haarFactor mu volume (coordinateFrame e)).toReal ^ (1 / (2 : ℝ)) *
        Real.sqrt (upperWithinJetLpEnergy q) := by
  dsimp only
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
    (unscaledFinitePoisson ha g N k)
  let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
    (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
    (intrinsicHessianField (I e) f)
  let c := C.centres (P k).chartIndex
  let S := (P k).core
  let Z := extChartAt (I e) c '' S
  let T := affine (coordinateFrame e) (-coordinateFrame e (P k).modelPoint)
  let q2 := withinPartial (withinPartial q i) j
  have hS : IsCompact S := (P k).compact_core
  have hSs : S ⊆ (extChartAt (I e) c).source := by
    exact (P k).core_subset_source
  have hZ : IsCompact Z :=
    hS.image_of_continuousOn ((continuousOn_extChartAt c).mono hSs)
  have hZT : Z ⊆ (extChartAt (I e) c).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (extChartAt (I e) c).map_source (hSs hp)
  have hZU : mu.restrict Z = mu.restrict (Z ∩ chartU (I e) c) :=
    restrict_image_to_chartU e mu c hZT
  have heq : rawSecondChartReading (I e) u (P k).chartIndex i j =ᵐ[mu.restrict Z]
      q2 ∘ T := by
    rw [hZU]
    filter_upwards [ae_restrict_mem
      (hZ.measurableSet.inter (isOpen_chartU (I e) c).measurableSet)] with y hy
    rcases hy.1 with ⟨p, hp, rfl⟩
    have hpcore : (extChartAt (I e) c).symm (extChartAt (I e) c p) ∈ S := by
      rw [(extChartAt (I e) c).left_inv (hSs hp)]
      exact hp
    exact RiemannianCenteredRawSecondReading.rawSecondChartReading_localPoisson_eq_withinSecond_of_core
      e C P Q R ha scale g N k hy.2 hpcore i j
  have hweak : weakLpTerm (rawSecondChartReading (I e) u (P k).chartIndex i j)
      (mu.restrict Z) = weakLpTerm (q2 ∘ T) (mu.restrict Z) := by
    unfold weakLpTerm
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae heq)
  have hTZ : T '' Z ⊆ upperHalfPlane := by
    rintro x ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    exact center_mem_upper e (P k).modelPoint (P k).modelPoint_mem_frontier
      (extChartAt_target_subset_range c
        ((extChartAt (I e) c).map_source (hSs hp)))
  have hmap : ContDiff ℝ ∞ (physicalAngleMap scale) := by
    unfold physicalAngleMap
    exact cle.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).div_const scale).add contDiff_const))
  have hq : ContDiffOn ℝ 2 q upperHalfPlane := by
    exact (coordinatePlateauMultiplier_contDiffOn e C P Q R k).mul
      (((unscaledFinitePoisson_smooth ha g N k).comp hmap).of_le (by norm_num)).contDiffOn
  have hqc : HasCompactSupport q :=
    (coordinatePlateauMultiplier_compactSupport e C P Q R k).mul_right
  rw [hweak]
  exact weakLpTerm_affineWithinSecond_le_sqrt_upperWithinJetLpEnergy
    mu (coordinateFrame e) (-coordinateFrame e (P k).modelPoint) q hq hqc hTZ i j

/-- The complete seven-slot energy contains the value and both first-order
slots used by the intrinsic `W¹,²` estimate. -/
theorem upperWithinFirstLpEnergy_le_upperWithinJetLpEnergy
    (q : CoordinatePlane → ℝ) :
    upperWithinFirstLpEnergy q ≤ upperWithinJetLpEnergy q := by
  unfold upperWithinFirstLpEnergy upperWithinJetLpEnergy
  have hsecond : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      (eLpNorm (withinPartial (withinPartial q i) j) 2
        (volume.restrict upperHalfPlane)).toReal ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- The restricted intrinsic gradient slot of a local smooth second-order
carrier is bounded by the norm of the identical first-order weak carrier. -/
theorem gradientTerm_localPoisson_restrict_le_localWeak_norm
    {rho : M → ℝ} {delta : ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (k : Fin r) :
    let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
    let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
      (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
      (intrinsicHessianField (I e) f)
    weakLpTerm (invariantGradientNorm (I e) u)
        ((MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core) ≤
      ‖localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k‖ := by
  dsimp only
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
  let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
    (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
    (intrinsicHessianField (I e) f)
  let w := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k
  have hraw := raw_localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k
  have hfun : invariantGradientNorm (I e) u =
      fun p ↦ ‖(WeakW12Carrier.raw (I e) mu (b e) w).2 p‖ := by
    funext p
    change ‖mvfderiv (I e) f p‖ = _
    rw [hraw]
  rw [hfun]
  have hmono := InvariantWeakWeightInclusion.weakLpTerm_mono
    (ν := (MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core)
    (ν' := MS.mu1 (I e) mu (b e) rho delta)
    (Measure.restrict_le_self) (WeakW12Carrier.data (I e) mu (b e) w).gradient_mem
  apply hmono.trans
  rw [WeakW12Quadratic.norm_eq_energyNorm, WeakW12Quadratic.energyNorm]
  let V := weakLpTerm (WeakW12Carrier.raw (I e) mu (b e) w).1
    (MS.mu0 (I e) mu (b e) rho delta)
  let G := weakLpTerm (fun p ↦ ‖(WeakW12Carrier.raw (I e) mu (b e) w).2 p‖)
    (MS.mu1 (I e) mu (b e) rho delta)
  change G ≤ Real.sqrt (V ^ 2 + G ^ 2)
  have hsum : 0 ≤ V ^ 2 + G ^ 2 := by positivity
  have hsqrt := Real.sq_sqrt hsum
  have hsqrt0 := Real.sqrt_nonneg (V ^ 2 + G ^ 2)
  have hG : 0 ≤ G := weakLpTerm_nonneg _ _
  nlinarith [sq_nonneg V]

omit [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
  (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)] in
/-- For any fixed collar width, the norm of the local first-order carrier is
controlled by the square root of the complete seven-slot energy for the same
collar.  Thus the second-order collar choice can also absorb the gradient
remainder. -/
theorem exists_localWeak_norm_le_sqrt_upperWithinJetLpEnergy
    {rho : M → ℝ} {delta : ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ) (k : Fin r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : Data r (3 / 2)) (N : ℕ),
      let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
        (unscaledFinitePoisson ha g N k)
      ‖localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k‖ ≤
        A * Real.sqrt (upperWithinJetLpEnergy q) := by
  obtain ⟨A, hA, hnorm⟩ := WeakW12PlaneNorm.exists_norm_le_plane e mu
    (C.centres (P k).chartIndex) hrho hpos (P k).compact_buffer
    (P k).buffer_subset_target (P k).modelPoint (P k).modelPoint_mem_frontier delta
  refine ⟨A * Real.sqrt 3, mul_nonneg hA (Real.sqrt_nonneg 3), ?_⟩
  intro g N
  dsimp only
  let w := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
    (unscaledFinitePoisson ha g N k)
  have hp := localWeak_plane_readings e mu C P Q R (delta := delta)
    hrho hpos ha scale g N k
  have hphysical : ‖w‖ ≤ A * planeEnergy e mu
      (C.centres (P k).chartIndex) (P k).modelPoint w :=
    hnorm w
      (fun p hpout ↦ localWeak_zero_off_buffer e mu C P Q R (delta := delta)
        hrho hpos ha scale g N k p hpout) hp.1 hp.2.1
  have hsquare : planeEnergy e mu
      (C.centres (P k).chartIndex) (P k).modelPoint w ^ 2 ≤
      3 * upperWithinJetLpEnergy q := by
    calc
      _ ≤ 3 * upperWithinFirstLpEnergy q :=
        planeEnergy_localWeak_sq_le e mu C P Q R (delta := delta)
          hrho hpos ha scale g N k
      _ ≤ 3 * upperWithinJetLpEnergy q := by
        gcongr
        exact upperWithinFirstLpEnergy_le_upperWithinJetLpEnergy q
  have henergy : 0 ≤ upperWithinJetLpEnergy q := by
    unfold upperWithinJetLpEnergy
    positivity
  have hplane : planeEnergy e mu
      (C.centres (P k).chartIndex) (P k).modelPoint w ≤
      Real.sqrt 3 * Real.sqrt (upperWithinJetLpEnergy q) := by
    have hleft : 0 ≤ planeEnergy e mu
        (C.centres (P k).chartIndex) (P k).modelPoint w := by
      unfold planeEnergy
      exact add_nonneg
        (add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _))
        (weakLpTerm_nonneg _ _)
    have hright : 0 ≤ Real.sqrt 3 * Real.sqrt (upperWithinJetLpEnergy q) := by
      positivity
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt henergy]
  exact hphysical.trans
    ((mul_le_mul_of_nonneg_left hplane hA).trans_eq (by ring))


/-- On the fixed compact core of one boundary patch, the intrinsic Hessian
norm of every local finite Poisson collar is controlled by its complete
one-sided coordinate jet plus the intrinsic first-order slot.  The constants
are independent of the datum and Fourier cutoff. -/
theorem exists_hessianNorm_localPoisson_le_sqrt_energy
    (rho : M → ℝ) (delta : ℝ) (hE : finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {a : ℝ} (ha : 0 < a) (scale : ℝ) (k : Fin r) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ (g : Data r (3 / 2)) (N : ℕ),
      let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
      let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
        (unscaledFinitePoisson ha g N k)
      let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
        (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
        (intrinsicHessianField (I e) f)
      weakLpTerm (invariantHessianNorm (I e) hE u)
          ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
        A * Real.sqrt (upperWithinJetLpEnergy q) +
          D * weakLpTerm (invariantGradientNorm (I e) u)
            ((MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core) := by
  let Aatlas := C.fullAtlas (I e)
  let n := (P k).chartIndex
  let S := (P k).core
  have hS : IsCompact S := (P k).compact_core
  have hSA : S ⊆ Aatlas.patch n := by
    simpa only [Aatlas, n, S, CountableChartCover.fullAtlas] using (P k).core_subset_source
  obtain ⟨CH, DH, hCH, hDH, hH⟩ :=
    RiemannianHessianNormCoefficientBounds.exists_hessianNorm_L2_bound_by_rawSecond_on_compact
      (I e) mu (b e) rho delta hE hrho hpos Aatlas n hS hSA
  obtain ⟨A00, hA00, h00⟩ :=
    RiemannianRawSecondCoordinateTransfer.exists_rawSecondCoeff_le_chartReading
      (I e) mu (b e) rho delta hE hrho hpos Aatlas n 0 0 hS hSA
  obtain ⟨A01, hA01, h01⟩ :=
    RiemannianRawSecondCoordinateTransfer.exists_rawSecondCoeff_le_chartReading
      (I e) mu (b e) rho delta hE hrho hpos Aatlas n 0 1 hS hSA
  obtain ⟨A10, hA10, h10⟩ :=
    RiemannianRawSecondCoordinateTransfer.exists_rawSecondCoeff_le_chartReading
      (I e) mu (b e) rho delta hE hrho hpos Aatlas n 1 0 hS hSA
  obtain ⟨A11, hA11, h11⟩ :=
    RiemannianRawSecondCoordinateTransfer.exists_rawSecondCoeff_le_chartReading
      (I e) mu (b e) rho delta hE hrho hpos Aatlas n 1 1 hS hSA
  let J := (haarFactor mu volume (coordinateFrame e)).toReal ^ (1 / (2 : ℝ))
  let Asum := A00 + A01 + A10 + A11
  let Afinal := CH * Asum * J
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hAsum : 0 ≤ Asum := by dsimp only [Asum]; positivity
  refine ⟨Afinal, DH, by dsimp only [Afinal]; positivity, hDH, ?_⟩
  intro g N
  dsimp only
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
    (unscaledFinitePoisson ha g N k)
  let U := ofSmoothCompact (I e) mu (b e) rho delta hE hrho hpos Aatlas f
    (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N k)
    (surfacePlateauLocalPoisson_compactSupport e C P Q R ha scale g N k)
  let u := InvariantWeakW22T.raw (I e) mu (b e) U.1
  have hu : InvariantWeakW22Data (I e) mu (b e) rho delta hE Aatlas u :=
    InvariantWeakW22T.data (I e) mu (b e) U.1
  have hconn : ConnectionCompatibleWeakW22.HasConnectionHessian (I e) (b e)
      (RiemannianChartHessian.coefficients (I e))
      (MS.mu2 (I e) mu (b e) rho delta) Aatlas u := U.2
  have hbase := hH u hu hconn
  have hc00 := h00 u hu hconn
  have hc01 := h01 u hu hconn
  have hc10 := h10 u hu hconn
  have hc11 := h11 u hu hconn
  have hq00 := rawSecondChartReading_localPoisson_le_sqrt_energy
    e mu C P Q R ha scale g N k 0 0
  have hq01 := rawSecondChartReading_localPoisson_le_sqrt_energy
    e mu C P Q R ha scale g N k 0 1
  have hq10 := rawSecondChartReading_localPoisson_le_sqrt_energy
    e mu C P Q R ha scale g N k 1 0
  have hq11 := rawSecondChartReading_localPoisson_le_sqrt_energy
    e mu C P Q R ha scale g N k 1 1
  have hr00 := hc00.trans (mul_le_mul_of_nonneg_left hq00 hA00)
  have hr01 := hc01.trans (mul_le_mul_of_nonneg_left hq01 hA01)
  have hr10 := hc10.trans (mul_le_mul_of_nonneg_left hq10 hA10)
  have hr11 := hc11.trans (mul_le_mul_of_nonneg_left hq11 hA11)
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
      weakLpTerm (u.rawSecondCoeff n i j)
        ((MS.mu2 (I e) mu (b e) rho delta).restrict S)) ≤
      Asum * J * Real.sqrt (upperWithinJetLpEnergy q) := by
    simp only [Fin.sum_univ_two]
    calc
      _ ≤ A00 * (J * Real.sqrt (upperWithinJetLpEnergy q)) +
          A01 * (J * Real.sqrt (upperWithinJetLpEnergy q)) +
          (A10 * (J * Real.sqrt (upperWithinJetLpEnergy q)) +
            A11 * (J * Real.sqrt (upperWithinJetLpEnergy q))) :=
        add_le_add (add_le_add hr00 hr01) (add_le_add hr10 hr11)
      _ = Asum * J * Real.sqrt (upperWithinJetLpEnergy q) := by
        dsimp only [Asum]
        ring
  calc
    weakLpTerm (invariantHessianNorm (I e) hE u)
        ((MS.mu2 (I e) mu (b e) rho delta).restrict S) ≤
      CH * (∑ i : Fin 2, ∑ j : Fin 2,
        weakLpTerm (u.rawSecondCoeff n i j)
          ((MS.mu2 (I e) mu (b e) rho delta).restrict S)) +
        DH * weakLpTerm (invariantGradientNorm (I e) u)
          ((MS.mu1 (I e) mu (b e) rho delta).restrict S) := hbase
    _ ≤ CH * (Asum * J * Real.sqrt (upperWithinJetLpEnergy q)) +
        DH * weakLpTerm (invariantGradientNorm (I e) u)
          ((MS.mu1 (I e) mu (b e) rho delta).restrict S) := by
      gcongr
    _ = Afinal * Real.sqrt (upperWithinJetLpEnergy q) +
        DH * weakLpTerm (invariantGradientNorm (I e) u)
          ((MS.mu1 (I e) mu (b e) rho delta).restrict S) := by
      dsimp only [Afinal]
      ring

/-- After choosing the fixed collar supplied by the coordinate Poisson
estimate, the local intrinsic Hessian is uniformly bounded linearly by the
local boundary `H³/²` norm, up to the already controlled intrinsic gradient
slot.  All constants are independent of the Fourier cutoff. -/
theorem exists_uniform_hessianNorm_localPoisson_le_boundaryNorm
    (rho : M → ℝ) (delta : ℝ) (hE : finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {scale : ℝ} (hscale : 0 < scale) (k : Fin r) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ K D : ℝ, 0 ≤ K ∧ 0 ≤ D ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
        let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
          (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
          (intrinsicHessianField (I e) f)
        weakLpTerm (invariantHessianNorm (I e) hE u)
            ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
          K * ‖g k‖ + D * weakLpTerm (invariantGradientNorm (I e) u)
            ((MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core) := by
  obtain ⟨a, ha, B, hB, henergy⟩ :=
    exists_upperWithinJetLpEnergy_coordinatePlateauFinitePoisson_le_boundaryNorm
      e C P Q R hscale k
  obtain ⟨A, D, hA, hD, hlocal⟩ :=
    exists_hessianNorm_localPoisson_le_sqrt_energy
      e mu C rho delta hE hrho hpos P Q R ha scale k
  refine ⟨a, ha, A * Real.sqrt B, D, mul_nonneg hA (Real.sqrt_nonneg B), hD, ?_⟩
  intro g N
  dsimp only
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
    (unscaledFinitePoisson ha g N k)
  let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
    (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
    (intrinsicHessianField (I e) f)
  have hsqrt : Real.sqrt (upperWithinJetLpEnergy q) ≤ Real.sqrt B * ‖g k‖ := by
    calc
      Real.sqrt (upperWithinJetLpEnergy q) ≤ Real.sqrt (B * ‖g k‖ ^ 2) :=
        Real.sqrt_le_sqrt (henergy g N)
      _ = Real.sqrt B * ‖g k‖ := by
        rw [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg (g k))]
  calc
    weakLpTerm (invariantHessianNorm (I e) hE u)
        ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
      A * Real.sqrt (upperWithinJetLpEnergy q) +
        D * weakLpTerm (invariantGradientNorm (I e) u)
          ((MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core) := hlocal g N
    _ ≤ A * (Real.sqrt B * ‖g k‖) +
        D * weakLpTerm (invariantGradientNorm (I e) u)
          ((MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core) := by
      gcongr
    _ = (A * Real.sqrt B) * ‖g k‖ +
        D * weakLpTerm (invariantGradientNorm (I e) u)
          ((MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core) := by ring

/-- The gradient remainder can be absorbed using the first-order carrier for
the very same collar.  Consequently one local intrinsic Hessian has a pure
uniform `H³/²` boundary bound. -/
theorem exists_uniform_hessianNorm_localPoisson_le_boundaryNorm_pure
    (rho : M → ℝ) (delta : ℝ) (hE : finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {scale : ℝ} (hscale : 0 < scale) (k : Fin r) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
        let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
          (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
          (intrinsicHessianField (I e) f)
        weakLpTerm (invariantHessianNorm (I e) hE u)
            ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
          K * ‖g k‖ := by
  obtain ⟨a, ha, B, hB, henergy⟩ :=
    exists_upperWithinJetLpEnergy_coordinatePlateauFinitePoisson_le_boundaryNorm
      e C P Q R hscale k
  obtain ⟨AH, D, hAH, hD, hhessian⟩ :=
    exists_hessianNorm_localPoisson_le_sqrt_energy
      e mu C rho delta hE hrho hpos P Q R ha scale k
  obtain ⟨AW, hAW, hweak⟩ :=
    exists_localWeak_norm_le_sqrt_upperWithinJetLpEnergy
      e mu C hrho hpos P Q R ha scale k
  let A := AH + D * AW
  let K := A * Real.sqrt B
  have hA : 0 ≤ A := add_nonneg hAH (mul_nonneg hD hAW)
  have hK : 0 ≤ K := mul_nonneg hA (Real.sqrt_nonneg B)
  refine ⟨a, ha, K, hK, ?_⟩
  intro g N
  dsimp only
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
    (unscaledFinitePoisson ha g N k)
  let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
    (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
    (intrinsicHessianField (I e) f)
  let w := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k
  have hgrad := gradientTerm_localPoisson_restrict_le_localWeak_norm
    e mu C (delta := delta) hrho hpos P Q R ha scale g N k
  have hw := hweak g N
  have hsqrt : Real.sqrt (upperWithinJetLpEnergy q) ≤ Real.sqrt B * ‖g k‖ := by
    calc
      Real.sqrt (upperWithinJetLpEnergy q) ≤ Real.sqrt (B * ‖g k‖ ^ 2) :=
        Real.sqrt_le_sqrt (henergy g N)
      _ = Real.sqrt B * ‖g k‖ := by
        rw [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg (g k))]
  calc
    weakLpTerm (invariantHessianNorm (I e) hE u)
        ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
      AH * Real.sqrt (upperWithinJetLpEnergy q) +
        D * weakLpTerm (invariantGradientNorm (I e) u)
          ((MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core) := hhessian g N
    _ ≤ AH * Real.sqrt (upperWithinJetLpEnergy q) + D * ‖w‖ := by
      gcongr
    _ ≤ AH * Real.sqrt (upperWithinJetLpEnergy q) +
        D * (AW * Real.sqrt (upperWithinJetLpEnergy q)) := by
      gcongr
    _ = A * Real.sqrt (upperWithinJetLpEnergy q) := by
      dsimp only [A]
      ring
    _ ≤ A * (Real.sqrt B * ‖g k‖) := mul_le_mul_of_nonneg_left hsqrt hA
    _ = K * ‖g k‖ := by
      dsimp only [K]
      ring

/-- One collar choice simultaneously controls the first-order carrier and
the restricted intrinsic Hessian.  Keeping the two estimates under the same
existential is the form needed for finite-family assembly. -/
theorem exists_uniform_localWeak_and_hessianNorm_le_boundaryNorm
    (rho : M → ℝ) (delta : ℝ) (hE : finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {scale : ℝ} (hscale : 0 < scale) (k : Fin r) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ KH KW : ℝ, 0 ≤ KH ∧ 0 ≤ KW ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
        let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
          (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
          (intrinsicHessianField (I e) f)
        weakLpTerm (invariantHessianNorm (I e) hE u)
              ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
            KH * ‖g k‖ ∧
          ‖localWeak e mu C P Q R (delta := delta) hrho hpos
              ha scale g N k‖ ≤ KW * ‖g k‖ := by
  obtain ⟨a, ha, B, hB, henergy⟩ :=
    exists_upperWithinJetLpEnergy_coordinatePlateauFinitePoisson_le_boundaryNorm
      e C P Q R hscale k
  obtain ⟨AH, D, hAH, hD, hhessian⟩ :=
    exists_hessianNorm_localPoisson_le_sqrt_energy
      e mu C rho delta hE hrho hpos P Q R ha scale k
  obtain ⟨AW, hAW, hweak⟩ :=
    exists_localWeak_norm_le_sqrt_upperWithinJetLpEnergy
      e mu C hrho hpos P Q R ha scale k
  let A := AH + D * AW
  let KH := A * Real.sqrt B
  let KW := AW * Real.sqrt B
  have hA : 0 ≤ A := add_nonneg hAH (mul_nonneg hD hAW)
  refine ⟨a, ha, KH, KW, mul_nonneg hA (Real.sqrt_nonneg B),
    mul_nonneg hAW (Real.sqrt_nonneg B), ?_⟩
  intro g N
  dsimp only
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
    (unscaledFinitePoisson ha g N k)
  let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
    (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
    (intrinsicHessianField (I e) f)
  let w := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k
  have hgrad := gradientTerm_localPoisson_restrict_le_localWeak_norm
    e mu C (delta := delta) hrho hpos P Q R ha scale g N k
  have hw := hweak g N
  have hsqrt : Real.sqrt (upperWithinJetLpEnergy q) ≤ Real.sqrt B * ‖g k‖ := by
    calc
      Real.sqrt (upperWithinJetLpEnergy q) ≤ Real.sqrt (B * ‖g k‖ ^ 2) :=
        Real.sqrt_le_sqrt (henergy g N)
      _ = Real.sqrt B * ‖g k‖ := by
        rw [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg (g k))]
  constructor
  · calc
      weakLpTerm (invariantHessianNorm (I e) hE u)
          ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
        AH * Real.sqrt (upperWithinJetLpEnergy q) +
          D * weakLpTerm (invariantGradientNorm (I e) u)
            ((MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core) := hhessian g N
      _ ≤ AH * Real.sqrt (upperWithinJetLpEnergy q) + D * ‖w‖ := by
        gcongr
      _ ≤ AH * Real.sqrt (upperWithinJetLpEnergy q) +
          D * (AW * Real.sqrt (upperWithinJetLpEnergy q)) := by
        gcongr
      _ = A * Real.sqrt (upperWithinJetLpEnergy q) := by
        dsimp only [A]
        ring
      _ ≤ A * (Real.sqrt B * ‖g k‖) := mul_le_mul_of_nonneg_left hsqrt hA
      _ = KH * ‖g k‖ := by
        dsimp only [KH]
        ring
  · calc
      ‖w‖ ≤ AW * Real.sqrt (upperWithinJetLpEnergy q) := hw
      _ ≤ AW * (Real.sqrt B * ‖g k‖) := mul_le_mul_of_nonneg_left hsqrt hAW
      _ = KW * ‖g k‖ := by
        dsimp only [KW]
        ring

/-- The same collar witness also retains the coordinate jet-energy bound
from which it was constructed.  This stronger package is the common source
for the intrinsic `W²˒²` limit and both boundary first-trace limits. -/
theorem exists_uniform_localWeak_hessian_and_energy_le_boundaryNorm
    (rho : M → ℝ) (delta : ℝ) (hE : finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {scale : ℝ} (hscale : 0 < scale) (k : Fin r) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ KH KW KE : ℝ,
      0 ≤ KH ∧ 0 ≤ KW ∧ 0 ≤ KE ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
        let q := scaledPlateauProduct
          (coordinatePlateauMultiplier e C P Q R k) scale
          (unscaledFinitePoisson ha g N k)
        let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
          (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
          (intrinsicHessianField (I e) f)
        weakLpTerm (invariantHessianNorm (I e) hE u)
              ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
            KH * ‖g k‖ ∧
          ‖localWeak e mu C P Q R (delta := delta) hrho hpos
              ha scale g N k‖ ≤ KW * ‖g k‖ ∧
          upperWithinJetLpEnergy q ≤ KE * ‖g k‖ ^ 2 := by
  obtain ⟨a, ha, B, hB, henergy⟩ :=
    exists_upperWithinJetLpEnergy_coordinatePlateauFinitePoisson_le_boundaryNorm
      e C P Q R hscale k
  obtain ⟨AH, D, hAH, hD, hhessian⟩ :=
    exists_hessianNorm_localPoisson_le_sqrt_energy
      e mu C rho delta hE hrho hpos P Q R ha scale k
  obtain ⟨AW, hAW, hweak⟩ :=
    exists_localWeak_norm_le_sqrt_upperWithinJetLpEnergy
      e mu C hrho hpos P Q R ha scale k
  let A := AH + D * AW
  let KH := A * Real.sqrt B
  let KW := AW * Real.sqrt B
  have hA : 0 ≤ A := add_nonneg hAH (mul_nonneg hD hAW)
  refine ⟨a, ha, KH, KW, B, mul_nonneg hA (Real.sqrt_nonneg B),
    mul_nonneg hAW (Real.sqrt_nonneg B), hB, ?_⟩
  intro g N
  dsimp only
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k) scale
    (unscaledFinitePoisson ha g N k)
  let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
    (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
    (intrinsicHessianField (I e) f)
  let w := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k
  have hgrad := gradientTerm_localPoisson_restrict_le_localWeak_norm
    e mu C (delta := delta) hrho hpos P Q R ha scale g N k
  have hw := hweak g N
  have hsqrt : Real.sqrt (upperWithinJetLpEnergy q) ≤
      Real.sqrt B * ‖g k‖ := by
    calc
      Real.sqrt (upperWithinJetLpEnergy q) ≤ Real.sqrt (B * ‖g k‖ ^ 2) :=
        Real.sqrt_le_sqrt (henergy g N)
      _ = Real.sqrt B * ‖g k‖ := by
        rw [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg (g k))]
  refine ⟨?_, ?_, henergy g N⟩
  · calc
      weakLpTerm (invariantHessianNorm (I e) hE u)
          ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
        AH * Real.sqrt (upperWithinJetLpEnergy q) +
          D * weakLpTerm (invariantGradientNorm (I e) u)
            ((MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core) := hhessian g N
      _ ≤ AH * Real.sqrt (upperWithinJetLpEnergy q) + D * ‖w‖ := by
        gcongr
      _ ≤ AH * Real.sqrt (upperWithinJetLpEnergy q) +
          D * (AW * Real.sqrt (upperWithinJetLpEnergy q)) := by
        gcongr
      _ = A * Real.sqrt (upperWithinJetLpEnergy q) := by
        dsimp only [A]
        ring
      _ ≤ A * (Real.sqrt B * ‖g k‖) := mul_le_mul_of_nonneg_left hsqrt hA
      _ = KH * ‖g k‖ := by
        dsimp only [KH]
        ring
  · calc
      ‖w‖ ≤ AW * Real.sqrt (upperWithinJetLpEnergy q) := hw
      _ ≤ AW * (Real.sqrt B * ‖g k‖) := mul_le_mul_of_nonneg_left hsqrt hAW
      _ = KW * ‖g k‖ := by
        dsimp only [KW]
        ring

/-- The same-collar local package can be chosen simultaneously on every
member of the finite boundary cover. -/
theorem exists_family_localWeak_and_hessianNorm_le_boundaryNorm
    (rho : M → ℝ) (delta : ℝ) (hE : finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ k, 0 < a k,
      ∃ KH KW : Fin r → ℝ,
        (∀ k, 0 ≤ KH k) ∧ (∀ k, 0 ≤ KW k) ∧
        ∀ k (g : Data r (3 / 2)) (N : ℕ),
          let f := surfacePlateauLocalPoisson e C P Q R (ha k) scale g N k
          let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
            (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
            (intrinsicHessianField (I e) f)
          weakLpTerm (invariantHessianNorm (I e) hE u)
                ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
              KH k * ‖g k‖ ∧
            ‖localWeak e mu C P Q R (delta := delta) hrho hpos
                (ha k) scale g N k‖ ≤ KW k * ‖g k‖ := by
  choose a ha KH KW hKH hKW hlocal using fun k ↦
    exists_uniform_localWeak_and_hessianNorm_le_boundaryNorm
      e mu C rho delta hE hrho hpos P Q R hscale k
  exact ⟨a, ha, KH, KW, hKH, hKW, hlocal⟩

/-- Simultaneous finite-family form of the strengthened same-collar
package, retaining the coordinate energy for every patch. -/
theorem exists_family_localWeak_hessian_and_energy_le_boundaryNorm
    (rho : M → ℝ) (delta : ℝ) (hE : finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ k, 0 < a k,
      ∃ KH KW KE : Fin r → ℝ,
        (∀ k, 0 ≤ KH k) ∧ (∀ k, 0 ≤ KW k) ∧
        (∀ k, 0 ≤ KE k) ∧
        ∀ k (g : Data r (3 / 2)) (N : ℕ),
          let f := surfacePlateauLocalPoisson e C P Q R (ha k) scale g N k
          let q := scaledPlateauProduct
            (coordinatePlateauMultiplier e C P Q R k) scale
            (unscaledFinitePoisson (ha k) g N k)
          let u := SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
            (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e)) f
            (intrinsicHessianField (I e) f)
          weakLpTerm (invariantHessianNorm (I e) hE u)
                ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
              KH k * ‖g k‖ ∧
            ‖localWeak e mu C P Q R (delta := delta) hrho hpos
                (ha k) scale g N k‖ ≤ KW k * ‖g k‖ ∧
            upperWithinJetLpEnergy q ≤ KE k * ‖g k‖ ^ 2 := by
  choose a ha KH KW KE hKH hKW hKE hlocal using fun k ↦
    exists_uniform_localWeak_hessian_and_energy_le_boundaryNorm
      e mu C rho delta hE hrho hpos P Q R hscale k
  exact ⟨a, ha, KH, KW, KE, hKH, hKW, hKE, hlocal⟩

#print axioms restrict_image_to_chartU
#print axioms rawSecondChartReading_localPoisson_le_sqrt_energy
#print axioms exists_hessianNorm_localPoisson_le_sqrt_energy
#print axioms upperWithinFirstLpEnergy_le_upperWithinJetLpEnergy
#print axioms gradientTerm_localPoisson_restrict_le_localWeak_norm
#print axioms exists_localWeak_norm_le_sqrt_upperWithinJetLpEnergy
#print axioms exists_uniform_hessianNorm_localPoisson_le_boundaryNorm
#print axioms exists_uniform_hessianNorm_localPoisson_le_boundaryNorm_pure
#print axioms exists_uniform_localWeak_and_hessianNorm_le_boundaryNorm
#print axioms exists_uniform_localWeak_hessian_and_energy_le_boundaryNorm
#print axioms exists_family_localWeak_and_hessianNorm_le_boundaryNorm
#print axioms exists_family_localWeak_hessian_and_energy_le_boundaryNorm

end SteklovLean.RiemannianPoissonLocalSecondEstimate
