module

public import SteklovLean.RiemannianPoissonW12Carrier
public import SteklovLean.WeakW12PlaneNorm
public import SteklovLean.WeakW12LocalTraceClassical
public import SteklovLean.FullChartPoissonFirstCoordinateEstimate

@[expose] public section

/-! # Intrinsic first-order estimates for the finite Poisson collar

This file connects the metric-neutral half-plane estimate for the finite
Poisson collar to the weak `W¹˒²` norm of an arbitrary continuous
Riemannian metric.  No immersion or induced metric occurs here.
-/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonW12Estimate

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartH32PoissonApproximation
open FullChartH32PoissonPlateauPush FiniteCircleSobolevSynthesis
open FullChartAffineWeakJet FullChartFinitePatchAdapter
open FullChartCompactPartition HalfSpaceW22Extension
open WeakW12Carrier WeakW12Classical WeakW12PlaneNorm
open GenuineWeakW22
open WeakW12BoundaryCoordinates WeakW12SmoothLiftLimit
open WeakW12SmoothChartLift WeakW12LocalTraceClassical
open HalfSpaceWithinGreen HalfSpacePlateauJetMultiplier HalfSpacePlateauFirstEnergy
open FinitePoissonClassicalJet FinitePoissonPlateauCompactEnergy
open RiemannianPoissonW12Carrier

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
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)
  {rho : M → ℝ} {delta : ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- The finite Poisson field is already supported where the adapted patch
cutoff is locally one.  Multiplying its weak carrier by that cutoff therefore
changes neither its scalar nor its genuine differential. -/
theorem cutoffRaw_localWeak {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    WeakW12Cutoff.cutoffRaw (I e) mu (b e)
        ((asCompactPatch (I e) C (P i)).smooth)
        ((asCompactPatch (I e) C (P i)).compact) hrho hpos
        (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i) =
      localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i := by
  let Pc := asCompactPatch (I e) C (P i)
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N i
  apply Subtype.ext
  change raw (I e) mu (b e)
      (WeakW12Cutoff.cutoffRaw (I e) mu (b e) Pc.smooth Pc.compact hrho hpos
        (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i)) =
    raw (I e) mu (b e)
      (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i)
  rw [raw_localWeak]
  apply Prod.ext
  · funext p
    by_cases hp : p ∈ tsupport f
    · have hpreg : p ∈ Pc.region :=
        surfacePlateauLocalPoisson_support_compactRegion e C P Q R ha scale g N i hp
      have he : Pc.physical =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [Pc.open_region.mem_nhds hpreg] with q hq
        exact Pc.one_on_region hq
      have h := congrArg Prod.fst
        (WeakW12Cutoff.cutoffRaw_at_eventually_const (I e) mu (b e)
          Pc.smooth Pc.compact hrho hpos
          (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i) he)
      rw [raw_localWeak] at h
      simpa [Pc, f] using h
    · have hf : f p = 0 := image_eq_zero_of_notMem_tsupport hp
      change Pc.physical p * f p = f p
      rw [hf, mul_zero]
  · funext p
    by_cases hp : p ∈ tsupport f
    · have hpreg : p ∈ Pc.region :=
        surfacePlateauLocalPoisson_support_compactRegion e C P Q R ha scale g N i hp
      have he : Pc.physical =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [Pc.open_region.mem_nhds hpreg] with q hq
        exact Pc.one_on_region hq
      have h := congrArg Prod.snd
        (WeakW12Cutoff.cutoffRaw_at_eventually_const (I e) mu (b e)
          Pc.smooth Pc.compact hrho hpos
          (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i) he)
      rw [raw_localWeak] at h
      simpa [Pc, f] using h
    · have hf : f p = 0 := image_eq_zero_of_notMem_tsupport hp
      have hd : mvfderiv (I e) f p = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        rw [ContGrad.mvfderiv_eq_inner_grad,
          ContGrad.grad_eq_zero_of_notMem_tsupport (I e) hp]
        simp
      change Pc.physical p • mvfderiv (I e) f p +
          f p • mvfderiv (I e) Pc.physical p = mvfderiv (I e) f p
      rw [hf, hd, smul_zero, zero_smul, add_zero]

/-- The three centered plane readings of a local intrinsic carrier are the
value and two first derivatives of the metric-neutral controlled product.
Their `L²` membership comes from the existing bounded coordinate readers. -/
theorem localWeak_plane_readings {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    let u := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i
    let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
      (unscaledFinitePoisson ha g N i)
    MemLp (read e (C.centres (P i).chartIndex) (P i).modelPoint
      (raw (I e) mu (b e) u).1) 2 (volume.restrict upperHalfPlane) ∧
    (∀ k : Fin 2, MemLp (readFirst e (C.centres (P i).chartIndex) (P i).modelPoint
      (raw (I e) mu (b e) u).2 k) 2 (volume.restrict upperHalfPlane)) ∧
    read e (C.centres (P i).chartIndex) (P i).modelPoint
      (raw (I e) mu (b e) u).1 =ᵐ[volume.restrict upperHalfPlane] q ∧
    ∀ k : Fin 2, readFirst e (C.centres (P i).chartIndex) (P i).modelPoint
      (raw (I e) mu (b e) u).2 k =ᵐ[volume.restrict upperHalfPlane]
        withinPartial q k := by
  dsimp only
  let u := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N i
  let c := C.centres (P i).chartIndex
  let z := (P i).modelPoint
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
    (unscaledFinitePoisson ha g N i)
  have hfix : WeakW12SmoothLiftLimit.cutoffRaw e mu c hrho hpos
      (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
      (P i).smooth_cutoff (P i).support_range u = u := by
    exact cutoffRaw_localWeak e mu C P Q R hrho hpos ha scale g N i
  have hreadOn := read_cutoffRaw_value e mu c hrho hpos
    (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
    (P i).smooth_cutoff (P i).support_range z (P i).modelPoint_mem_frontier u
  rw [hfix] at hreadOn
  have hvalueClass := coordinateValue_ae e mu c hrho hpos
    (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
    (P i).smooth_cutoff z u
  have hvalueScalar := WeakW12LocalTraceClassical.coordinateValue_ae_scalar
    e mu c hrho hpos (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff z (P i).support_range
    (P i).modelPoint_mem_frontier u f (by
      rw [raw_localWeak])
  have hscalar (x : CoordinatePlane) (hx : x ∈ upperHalfPlane) :
      WeakW12LocalTraceClassical.scalar e c (P i).cutoff z f x = q x := by
    calc
      _ = coordinatePlateauMultiplier e C P Q R i x *
          scaledFinitePoisson ha scale g N i x := by
        simpa [c, z, f, WeakW12LocalTraceClassical.scalar,
          FullChartSmoothBoundaryScalar.scalar] using
          scalar_surfacePlateauLocalPoisson_eq_coordinate_product
            e C P Q R ha scale g N i hx
      _ = q x := by
        rw [scaledFinitePoisson_eq_comp]
        rfl
  have hreadq : read e c z (raw (I e) mu (b e) u).1
      =ᵐ[volume.restrict upperHalfPlane] q := by
    filter_upwards [hvalueScalar, ae_restrict_mem measurableSet_upperHalfPlane]
      with x hx hxU
    exact (hreadOn hxU).trans (hx.trans (hscalar x hxU))
  have hreadValueClass :
      (coordinateValueClass e mu c hrho hpos (P i).compact_buffer
        (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff z u :
          CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane]
        read e c z (raw (I e) mu (b e) u).1 := by
    have hvc :
        (coordinateValueClass e mu c hrho hpos (P i).compact_buffer
          (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff z u :
            CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane]
          coordinateValue e mu c (K := (P i).buffer) (P i).cutoff z u :=
      ae_restrict_of_ae hvalueClass
    exact hvc.trans
      ((ae_restrict_mem measurableSet_upperHalfPlane).mono fun x hx ↦ (hreadOn hx).symm)
  have hreadMem : MemLp (read e c z (raw (I e) mu (b e) u).1) 2
      (volume.restrict upperHalfPlane) :=
    ((Lp.memLp (coordinateValueClass e mu c hrho hpos (P i).compact_buffer
      (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff z u)).restrict
        upperHalfPlane).ae_eq hreadValueClass
  have hfirst (k : Fin 2) : readFirst e c z (raw (I e) mu (b e) u).2 k
      =ᵐ[volume.restrict upperHalfPlane] withinPartial q k := by
    have hc := coordinateFirstClass_ae_read_cutoffRaw e mu c hrho hpos
      (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
      (P i).smooth_cutoff (P i).support_range z (P i).modelPoint_mem_frontier u k
    rw [hfix] at hc
    have hs := WeakW12LocalTraceClassical.coordinateFirst_ae_scalar
      e mu c hrho hpos (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff z (P i).support_range
      (P i).support_interior (P i).modelPoint_mem_frontier u f (by
        rw [raw_localWeak])
      (P i).compact_cutoff
      ((surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i).of_le
        (by norm_num)) k
    have hpartial : withinPartial
        (WeakW12LocalTraceClassical.scalar e c (P i).cutoff z f) k
          =ᵐ[volume.restrict upperHalfPlane] withinPartial q k := by
      filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
      have hj := withinJet_scalar_surfacePlateauLocalPoisson
        e C P Q R ha scale g N i hx
      exact congrArg (fun J ↦ J.first k) hj
    exact hc.symm.trans (hs.trans hpartial)
  have hfirstMem (k : Fin 2) : MemLp
      (readFirst e c z (raw (I e) mu (b e) u).2 k) 2
        (volume.restrict upperHalfPlane) :=
    ((Lp.memLp (coordinateFirstClass e mu c hrho hpos (P i).compact_buffer
      (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff z k u)).restrict
        upperHalfPlane).ae_eq
      ((coordinateFirstClass_ae_read_cutoffRaw e mu c hrho hpos
        (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
        (P i).smooth_cutoff (P i).support_range z (P i).modelPoint_mem_frontier u k).trans
          (by rw [hfix]))
  exact ⟨hreadMem, hfirstMem, hreadq, hfirst⟩

/-- Both raw fields of a local finite collar vanish off the inverse image of
the fixed compact chart buffer. -/
theorem localWeak_zero_off_buffer {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (p : M)
    (hp : p ∉ (extChartAt (I e) (C.centres (P i).chartIndex)).symm '' (P i).buffer) :
    ((raw (I e) mu (b e)
        (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i)).1 p,
      (raw (I e) mu (b e)
        (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i)).2 p) =
      (0, 0) := by
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N i
  rw [raw_localWeak]
  have hnot : p ∉ tsupport f := by
    intro hpf
    have hpreg : p ∈ (P i).region :=
      surfacePlateauLocalPoisson_support e C P Q R ha scale g N i hpf
    have hpcore : p ∈ (P i).core := (P i).region_subset_core hpreg
    have hps : p ∈ (extChartAt (I e) (C.centres (P i).chartIndex)).source :=
      (P i).core_subset_source hpcore
    have hy : extChartAt (I e) (C.centres (P i).chartIndex) p ∈ (P i).buffer :=
      (P i).model_image_core_subset_buffer ⟨p, hpcore, rfl⟩
    exact hp ⟨extChartAt (I e) (C.centres (P i).chartIndex) p, hy,
      (extChartAt (I e) (C.centres (P i).chartIndex)).left_inv hps⟩
  have hf : f p = 0 := image_eq_zero_of_notMem_tsupport hnot
  have hd : mvfderiv (I e) f p = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContGrad.mvfderiv_eq_inner_grad,
      ContGrad.grad_eq_zero_of_notMem_tsupport (I e) hnot]
    simp
  exact Prod.ext hf hd

/-- The three actual plane readings have the usual Euclidean estimate by
the sum-of-squares first energy of the controlled product. -/
theorem planeEnergy_localWeak_sq_le {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    let u := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i
    let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
      (unscaledFinitePoisson ha g N i)
    planeEnergy e mu (C.centres (P i).chartIndex) (P i).modelPoint u ^ 2 ≤
      3 * upperWithinFirstLpEnergy q := by
  dsimp only
  let u := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
    (unscaledFinitePoisson ha g N i)
  have h := localWeak_plane_readings e mu C P Q R (delta := delta)
    hrho hpos ha scale g N i
  have hv := eLpNorm_congr_ae (p := 2) h.2.2.1
  have h0 := eLpNorm_congr_ae (p := 2) (h.2.2.2 0)
  have h1 := eLpNorm_congr_ae (p := 2) (h.2.2.2 1)
  simp only [planeEnergy, upperWithinFirstLpEnergy, weakLpTerm, Fin.sum_univ_two]
  rw [hv, h0, h1]
  let v := (eLpNorm q 2 (volume.restrict upperHalfPlane)).toReal
  let d0 := (eLpNorm (withinPartial q 0) 2 (volume.restrict upperHalfPlane)).toReal
  let d1 := (eLpNorm (withinPartial q 1) 2 (volume.restrict upperHalfPlane)).toReal
  change (v + d0 + d1) ^ 2 ≤ 3 * (v ^ 2 + (d0 ^ 2 + d1 ^ 2))
  nlinarith [sq_nonneg (v - d0), sq_nonneg (v - d1), sq_nonneg (d0 - d1)]

set_option maxHeartbeats 10000000 in
/-- One local finite Poisson collar has an intrinsic weak `W¹˒²` bound at
boundary `H¹ᐟ²` scale for every continuous Riemannian metric.  The collar
width and the constant are fixed before the datum and Fourier truncation. -/
theorem exists_local_norm_bound {scale : ℝ} (hscale : 0 < scale) (i : Fin r) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        ‖localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i‖ ≤
          B * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ := by
  obtain ⟨a, ha, D1, D2, hD1, hD2, hcoord⟩ :=
    FullChartPoissonFirstCoordinateEstimate.exists_joint_bounds
      e C P Q R hscale i
  obtain ⟨A, hA, hnorm⟩ := exists_norm_le_plane e mu
    (C.centres (P i).chartIndex) hrho hpos (P i).compact_buffer
    (P i).buffer_subset_target (P i).modelPoint (P i).modelPoint_mem_frontier delta
  let c := 3 * D1
  have hc : 0 ≤ c := mul_nonneg (by norm_num) hD1
  refine ⟨a, ha, A * Real.sqrt c, mul_nonneg hA (Real.sqrt_nonneg _), fun g N ↦ ?_⟩
  let u := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
    (unscaledFinitePoisson ha g N i)
  have hp := localWeak_plane_readings e mu C P Q R (delta := delta)
    hrho hpos ha scale g N i
  have hphysical : ‖u‖ ≤ A * planeEnergy e mu
      (C.centres (P i).chartIndex) (P i).modelPoint u :=
    hnorm u
      (fun p hpout ↦ localWeak_zero_off_buffer e mu C P Q R (delta := delta) hrho hpos
        ha scale g N i p hpout) hp.1 hp.2.1
  have hsquare : planeEnergy e mu (C.centres (P i).chartIndex) (P i).modelPoint u ^ 2 ≤
      c * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
    calc
      _ ≤ 3 * upperWithinFirstLpEnergy q :=
        planeEnergy_localWeak_sq_le e mu C P Q R (delta := delta)
          hrho hpos ha scale g N i
      _ ≤ 3 * (D1 * ‖inclusion r
          (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hcoord g N).1 (by norm_num)
      _ = _ := by ring
  have hplane : planeEnergy e mu (C.centres (P i).chartIndex) (P i).modelPoint u ≤
      Real.sqrt c * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ := by
    have hsqrt := Real.sq_sqrt hc
    have hleft : 0 ≤ planeEnergy e mu
        (C.centres (P i).chartIndex) (P i).modelPoint u := by
      unfold planeEnergy
      exact add_nonneg
        (add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _))
        (weakLpTerm_nonneg _ _)
    have hright : 0 ≤ Real.sqrt c *
        ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ := by positivity
    nlinarith
  exact hphysical.trans
    ((mul_le_mul_of_nonneg_left hplane hA).trans_eq (by ring))

/-- The intrinsic finite Poisson family permits an independent positive
collar width on each member of the finite boundary cover. -/
def familySumWeak (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) : Carrier (I e) mu (b e) rho delta :=
  ∑ i, localWeak e mu C P Q R (delta := delta) hrho hpos (ha i) scale g N i

/-- The exact Fourier-tail identity survives finite summation with the
patch-dependent collar widths used by the estimates. -/
theorem familySumWeak_sub_eq_tail (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) {N L : ℕ} (hNL : N ≤ L) :
    familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale g L -
        familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale g N =
      familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale
        (g - FiniteDataPoissonTruncation.poissonTruncData g N) L := by
  rw [familySumWeak, familySumWeak, familySumWeak, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [localWeak_sub]
  rw [localWeak_poissonTruncData_of_le e mu C P Q R hrho hpos
    (ha i) scale g hNL i]

set_option maxHeartbeats 10000000 in
/-- A single finite-family constant controls every intrinsic approximant by
the `H¹ᐟ²` norm of the complete boundary datum. -/
theorem exists_family_norm_bound {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        ‖familySumWeak e mu C P Q R (delta := delta) hrho hpos
          a ha scale g N‖ ≤
            B * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ := by
  choose a ha B hB hlocal using
    fun i ↦ exists_local_norm_bound e mu C P Q R (delta := delta)
      hrho hpos hscale i
  refine ⟨a, ha, ∑ i, B i, Finset.sum_nonneg (fun i _ ↦ hB i), fun g N ↦ ?_⟩
  calc
    ‖familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale g N‖ ≤
        ∑ i, ‖localWeak e mu C P Q R (delta := delta) hrho hpos
          (ha i) scale g N i‖ := norm_sum_le _ _
    _ ≤ ∑ i, B i * ‖inclusion r
        (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ :=
      Finset.sum_le_sum (fun i _ ↦ hlocal i g N)
    _ = _ := (Finset.sum_mul ..).symm

/-- The separated intrinsic weak-space approximants attached to one finite
boundary datum. -/
def familySum (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) : WeakW12.Space (I e) mu (b e) rho delta :=
  SeparationQuotient.mk
    (familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale g N)

set_option maxHeartbeats 10000000 in
/-- The intrinsic finite Poisson family is uniformly bounded and Cauchy in
the actual separated `W¹˒²` Hilbert space.  Keeping the bound in this
interface is essential when the limit is later compared with physical
boundary `H¹`. -/
theorem exists_bounded_cauchy_familySum {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ B : ℝ, 0 ≤ B ∧
      (∀ (g : Data r (3 / 2)) (N : ℕ),
        ‖familySum e mu C P Q R (delta := delta)
          hrho hpos a ha scale g N‖ ≤
            B * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖) ∧
      ∀ g : Data r (3 / 2),
        CauchySeq (familySum e mu C P Q R (delta := delta)
          hrho hpos a ha scale g) := by
  obtain ⟨a, ha, B, hB, hbound⟩ :=
    exists_family_norm_bound e mu C P Q R (delta := delta) hrho hpos hscale
  refine ⟨a, ha, B, hB, hbound, fun g ↦ ?_⟩
  rw [Metric.cauchySeq_iff]
  intro eps heps
  have hc : Tendsto (fun _ : ℕ ↦ g) atTop (𝓝 g) := tendsto_const_nhds
  have htData : Tendsto
      (fun N ↦ g - FiniteDataPoissonTruncation.poissonTruncData g N)
      atTop (𝓝 0) := by
    simpa using (hc.sub
      (FiniteDataPoissonTruncation.tendsto_poissonTruncData g))
  have htIncl := (inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)).continuous.continuousAt.tendsto.comp
    htData
  have ht : Tendsto (fun N ↦ B * ‖inclusion r
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
        (g - FiniteDataPoissonTruncation.poissonTruncData g N)‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, map_zero, norm_zero, mul_zero] using
      htIncl.norm.const_mul B
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (eps / 2) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have htail {L : ℕ} (hNL : N ≤ L) :
      dist (familySum e mu C P Q R (delta := delta) hrho hpos a ha scale g L)
          (familySum e mu C P Q R (delta := delta) hrho hpos a ha scale g N) ≤
        B * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
          (g - FiniteDataPoissonTruncation.poissonTruncData g N)‖ := by
    rw [dist_eq_norm]
    change ‖(SeparationQuotient.mk
        (familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale g L) :
          WeakW12.Space (I e) mu (b e) rho delta) -
        SeparationQuotient.mk
          (familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale g N)‖ ≤ _
    rw [← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk]
    rw [familySumWeak_sub_eq_tail e mu C P Q R hrho hpos a ha scale g hNL]
    exact hbound _ L
  have hm' := htail hm
  have hn' := htail hn
  have hsmall := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg hB (norm_nonneg _))] at hsmall
  calc
    dist (familySum e mu C P Q R (delta := delta) hrho hpos a ha scale g m)
        (familySum e mu C P Q R (delta := delta) hrho hpos a ha scale g n) ≤
      dist (familySum e mu C P Q R (delta := delta) hrho hpos a ha scale g m)
          (familySum e mu C P Q R (delta := delta) hrho hpos a ha scale g N) +
        dist (familySum e mu C P Q R (delta := delta) hrho hpos a ha scale g N)
          (familySum e mu C P Q R (delta := delta) hrho hpos a ha scale g n) :=
      dist_triangle _ _ _
    _ ≤ B * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
          (g - FiniteDataPoissonTruncation.poissonTruncData g N)‖ +
        B * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
          (g - FiniteDataPoissonTruncation.poissonTruncData g N)‖ := by
      gcongr
      simpa only [dist_comm] using hn'
    _ < eps := by linarith

/-- Compatibility wrapper retaining the original Cauchy interface. -/
theorem exists_cauchy_familySum {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ B : ℝ, 0 ≤ B ∧
      ∀ g : Data r (3 / 2),
        CauchySeq (familySum e mu C P Q R (delta := delta)
          hrho hpos a ha scale g) := by
  obtain ⟨a, ha, B, hB, _hbound, hcauchy⟩ :=
    exists_bounded_cauchy_familySum e mu C P Q R (delta := delta)
      hrho hpos hscale
  exact ⟨a, ha, B, hB, hcauchy⟩

/-- Completeness preserves the uniform finite-family estimate in the actual
intrinsic `W¹˒²` Poisson collar limit. -/
theorem exists_bounded_limit_familySum {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ B : ℝ, 0 ≤ B ∧
      ∀ g : Data r (3 / 2), ∃ u : WeakW12.Space (I e) mu (b e) rho delta,
        Tendsto (familySum e mu C P Q R (delta := delta)
          hrho hpos a ha scale g) atTop (𝓝 u) ∧
        ‖u‖ ≤ B * ‖inclusion r
          (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ := by
  letI : CompleteSpace (WeakW12.Space (I e) mu (b e) rho delta) :=
    WeakW12.completeSpace (I e) mu (b e) hrho hpos
  obtain ⟨a, ha, B, hB, hbound, hcauchy⟩ :=
    exists_bounded_cauchy_familySum e mu C P Q R (delta := delta)
      hrho hpos hscale
  refine ⟨a, ha, B, hB, fun g ↦ ?_⟩
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (hcauchy g)
  refine ⟨u, hu, ?_⟩
  exact le_of_tendsto hu.norm (Filter.Eventually.of_forall (hbound g))

/-- Completeness produces the actual intrinsic `W¹˒²` Poisson collar limit. -/
theorem exists_limit_familySum {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i,
      ∀ g : Data r (3 / 2), ∃ u : WeakW12.Space (I e) mu (b e) rho delta,
        Tendsto (familySum e mu C P Q R (delta := delta)
          hrho hpos a ha scale g) atTop (𝓝 u) := by
  obtain ⟨a, ha, _B, _hB, hlimit⟩ :=
    exists_bounded_limit_familySum e mu C P Q R (delta := delta)
      hrho hpos hscale
  exact ⟨a, ha, fun g ↦ by
    obtain ⟨u, hu, _hbound⟩ := hlimit g
    exact ⟨u, hu⟩⟩

end SteklovLean.RiemannianPoissonW12Estimate

/-- info: 'SteklovLean.RiemannianPoissonW12Estimate.exists_local_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12Estimate.exists_local_norm_bound

/-- info: 'SteklovLean.RiemannianPoissonW12Estimate.exists_bounded_cauchy_familySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12Estimate.exists_bounded_cauchy_familySum

/-- info: 'SteklovLean.RiemannianPoissonW12Estimate.exists_cauchy_familySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12Estimate.exists_cauchy_familySum

/-- info: 'SteklovLean.RiemannianPoissonW12Estimate.exists_bounded_limit_familySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12Estimate.exists_bounded_limit_familySum

/-- info: 'SteklovLean.RiemannianPoissonW12Estimate.exists_limit_familySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12Estimate.exists_limit_familySum
