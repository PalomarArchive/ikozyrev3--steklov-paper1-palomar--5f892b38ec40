module

public import SteklovLean.WeakW12SmoothChartLift
public import SteklovLean.WeakW12Cutoff

@[expose] public section

/-! # Physical weak cutoff limits of the original smooth chart lifts
The limiting scalar and first chart components are the actual fields of
the global weak product by the pushed cutoff, including its Leibniz term.
No physical weighted-norm convergence or global density is assumed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12SmoothLiftLimit
open WeakW12Carrier WeakW12BoundaryCoordinates WeakW12SmoothChartLift
open FullChartAffineWeakJet AffineHaarWeakTransport FullChartBoundaryPullbackApprox
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstApprox
open HalfSpaceWithinGreen HalfSpaceWithinApprox InvariantFieldChartLimits ClosableManifold ChartPush

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (c : M) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
  (hsupport : tsupport ψ ∩ range ((𝓡∂ 2).transContinuousLinearEquiv e) ⊆ K)

/-- Multiply the original weak fields by the actual compact smooth chart push. -/
def cutoffRaw (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ :=
  WeakW12Cutoff.cutoffRaw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
    (FullChartCompactPush.smooth_push _ c hK hKT hsupport hψ)
    (FullChartCompactPush.compact_push _ c hK hKT hsupport) hrho hpos u

/-- Both fields of this localization are the original physical Leibniz product. -/
theorem cutoffRaw_fields
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
    let χ := chartPush I c ψ
    raw I μ (halfSpaceBasis e) (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u) =
      (fun p ↦ χ p * (raw I μ (halfSpaceBasis e) u).1 p,
       fun p ↦ χ p • (raw I μ (halfSpaceBasis e) u).2 p +
         (raw I μ (halfSpaceBasis e) u).1 p • mvfderiv I χ p) := rfl

include hK hKT hψ hsupport in
/-- The genuine cutoff differential has exactly the ambient chart derivative
on the honest open chart interior. Its smoothness is constructed here. -/
theorem push_first_reading (i : Fin 2) {y : E}
    (hy : y ∈ chartU ((𝓡∂ 2).transContinuousLinearEquiv e) c) :
    gradientFieldChartReading ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) c
      (mvfderiv ((𝓡∂ 2).transContinuousLinearEquiv e)
        (chartPush ((𝓡∂ 2).transContinuousLinearEquiv e) c ψ)) i y =
      fderiv ℝ ψ y (halfSpaceBasis e i) := by
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  have hχ := FullChartCompactPush.smooth_push I c hK hKT hsupport hψ
  have he : chartRep I c (chartPush I c ψ) =ᶠ[𝓝 y] ψ := by
    filter_upwards [(isOpen_chartU I c).mem_nhds hy] with q hq
    rw [chartRep_eq_of_mem I c _ hq]
    exact FullChartCompactPush.push_inverse I c hq.1
  rw [← WeakW12Classical.classical_chart_reading I (halfSpaceBasis e)
    (hχ.mdifferentiable (by simp)) c i hy, he.fderiv_eq]

/-- Actual first chart readings of the weak localization include f dχ. -/
theorem cutoffRaw_first_reading
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
    (i : Fin 2) {y : E} (hy : y ∈ chartU ((𝓡∂ 2).transContinuousLinearEquiv e) c) :
    let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
    gradientFieldChartReading I (halfSpaceBasis e) c
      (raw I μ (halfSpaceBasis e) (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)).2 i y =
      ψ y * gradientFieldChartReading I (halfSpaceBasis e) c (raw I μ (halfSpaceBasis e) u).2 i y +
        (raw I μ (halfSpaceBasis e) u).1 ((extChartAt I c).symm y) *
          fderiv ℝ ψ y (halfSpaceBasis e i) := by
  dsimp only
  rw [cutoffRaw_fields]
  have hv := FullChartCompactPush.push_inverse ((𝓡∂ 2).transContinuousLinearEquiv e) c
    (w := ψ) hy.1
  have hd := push_first_reading e c hK hKT ψ hψ hsupport i hy
  simp only [gradientFieldChartReading, add_apply, smul_apply, smul_eq_mul] at hd ⊢
  rw [hv, hd]

variable (z : E) (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

include hz hsupport hKT in
/-- The scalar coordinate limit is exactly the reading of the global weak
cutoff product on the entire closed half-plane, including boundary points. -/
theorem read_cutoffRaw_value
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    EqOn (read e c z (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
      (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)).1)
      (coordinateValue e μ c (K := K) ψ z u) upperHalfPlane := by
  intro x hx
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  have hyr : T.symm x ∈ range I := uncenter_mem_range e z hz hx
  change (T.symm ⁻¹' (extChartAt I c).target).indicator
      ((raw I μ (halfSpaceBasis e) (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)).1 ∘
        (extChartAt I c).symm ∘ T.symm) x =
    K.indicator (fun y ↦ ψ y * (raw I μ (halfSpaceBasis e) u).1 ((extChartAt I c).symm y))
      (T.symm x)
  by_cases hKx : T.symm x ∈ K
  · have ht : x ∈ T.symm ⁻¹' (extChartAt I c).target := hKT hKx
    simp only [indicator_of_mem ht, comp_apply, indicator_of_mem hKx]
    change chartPush I c ψ ((extChartAt I c).symm (T.symm x)) * _ = _
    rw [FullChartCompactPush.push_inverse I c ht]
  · have hzero : ψ (T.symm x) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h ↦ hKx (hsupport ⟨h, hyr⟩))
    by_cases ht : x ∈ T.symm ⁻¹' (extChartAt I c).target
    · simp only [indicator_of_mem ht, comp_apply, indicator_of_notMem hKx]
      change chartPush I c ψ ((extChartAt I c).symm (T.symm x)) * _ = 0
      rw [FullChartCompactPush.push_inverse I c ht, hzero, zero_mul]
    · simp only [indicator_of_notMem ht, indicator_of_notMem hKx]

/-- A first covector reading in the actual centered chart, zero outside its
full valid target. The covector is the given physical field itself. -/
def readFirst
    (G : ∀ p : M, TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ)
    (i : Fin 2) : CoordinatePlane → ℝ :=
  ((affine (coordinateFrame e) (-coordinateFrame e z)).symm ⁻¹'
    (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target).indicator
      ((gradientFieldChartReading ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) c G i) ∘
        (affine (coordinateFrame e) (-coordinateFrame e z)).symm)

include hz in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem uncenter_mem_interior {x : CoordinatePlane} (hx : x ∈ openUpperHalfPlane) :
    (affine (coordinateFrame e) (-coordinateFrame e z)).symm x ∈
      interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
  have hx' : x ∈ affine (coordinateFrame e) (-coordinateFrame e z) ''
      interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
    rw [coordinateFrame_image_model_interior e z (coordinate_zero_of_model_boundary e z hz)]
    exact hx
  obtain ⟨y, hy, rfl⟩ := hx'
  simpa using hy

include hz in
/-- The compact first-coordinate class is the literal first reading of the
global weak cutoff product. The physical boundary has zero plane volume. -/
theorem coordinateFirstClass_ae_read_cutoffRaw
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (i : Fin 2) :
    (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u : CoordinatePlane → ℝ) =ᵐ[
      volume.restrict upperHalfPlane]
      readFirst e c z (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)).2 i := by
  have hup : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  filter_upwards [ae_restrict_of_ae (coordinateFirstClass_ae e μ c hrho hpos hK hKT ψ hψ z i u),
    hup] with x hx hxu
  rw [hx]
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  have hy := uncenter_mem_interior e z hz hxu
  change K.indicator (fun y ↦ ψ y * gradientFieldChartReading I (halfSpaceBasis e) c
      (raw I μ (halfSpaceBasis e) u).2 i y +
      (raw I μ (halfSpaceBasis e) u).1 ((extChartAt I c).symm y) *
        fderiv ℝ ψ y (halfSpaceBasis e i)) (T.symm x) =
    (T.symm ⁻¹' (extChartAt I c).target).indicator
      ((gradientFieldChartReading I (halfSpaceBasis e) c
        (raw I μ (halfSpaceBasis e) (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)).2 i) ∘
          T.symm) x
  by_cases hKx : T.symm x ∈ K
  · have ht : x ∈ T.symm ⁻¹' (extChartAt I c).target := hKT hKx
    rw [indicator_of_mem hKx, indicator_of_mem ht]
    exact (cutoffRaw_first_reading e μ c hrho hpos hK hKT ψ hψ hsupport u i ⟨ht, hy⟩).symm
  · rw [indicator_of_notMem hKx]
    by_cases ht : x ∈ T.symm ⁻¹' (extChartAt I c).target
    · rw [indicator_of_mem ht]
      change 0 = gradientFieldChartReading I (halfSpaceBasis e) c
        (raw I μ (halfSpaceBasis e) (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)).2 i
        (T.symm x)
      rw [cutoffRaw_first_reading e μ c hrho hpos hK hKT ψ hψ hsupport u i ⟨ht, hy⟩]
      have hn : T.symm x ∉ tsupport ψ := fun h ↦ hKx (hsupport ⟨h, interior_subset hy⟩)
      rw [image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn]
      simp only [zero_mul, zero_apply, mul_zero, add_zero]
    · rw [indicator_of_notMem ht]

include hz in
omit [T2Space M] in
/-- First readings of the actual lifted differential return the first plane
derivative on the open half-plane, with zero justified outside the chart. -/
theorem readFirst_lift {L : Set CoordinatePlane}
    (hLT : (affine (coordinateFrame e) (-coordinateFrame e z)).symm '' (L ∩ upperHalfPlane) ⊆
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target)
    (v : CoordinatePlane → ℝ) (hv : ContDiff ℝ 1 v) (hs : tsupport v ⊆ L)
    (hf : MDifferentiable ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) (lift e c z v))
    (i : Fin 2) :
    EqOn (readFirst e c z (mvfderiv ((𝓡∂ 2).transContinuousLinearEquiv e) (lift e c z v)) i)
      (fun x ↦ fderiv ℝ v x (coordinateAxis i)) openUpperHalfPlane := by
  intro x hx
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  change (T.symm ⁻¹' (extChartAt I c).target).indicator
    ((gradientFieldChartReading I (halfSpaceBasis e) c (mvfderiv I (lift e c z v)) i) ∘ T.symm) x = _
  by_cases ht : x ∈ T.symm ⁻¹' (extChartAt I c).target
  · rw [indicator_of_mem ht]
    have h := first_lift_reading e c z v hv hf i ⟨ht, uncenter_mem_interior e z hz hx⟩
    simpa only [T, comp_apply, Homeomorph.apply_symm_apply] using h
  · rw [indicator_of_notMem ht]
    have hn : x ∉ tsupport v := fun h ↦ ht (hLT ⟨x, ⟨hs h, open_upper_subset hx⟩, rfl⟩)
    change 0 = fderiv ℝ v x (coordinateAxis i)
    rw [fderiv_of_notMem_tsupport ℝ hn]
    rfl

/-- One physical compact set supports both actual fields of every weak cutoff
product; it is selected independently of the weak input. -/
theorem exists_cutoff_support :
    ∃ S : Set M, IsCompact S ∧ S ⊆ (chartAt (EuclideanHalfSpace 2) c).source ∧
      ∀ (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
        (p : M), p ∉ S →
        let r := raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
          (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)
        (r.1 p, r.2 p) = (0, 0) := by
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  refine ⟨(extChartAt I c).symm '' K,
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
  · intro u p hp
    exact WeakW12Cutoff.cutoffRaw_zero_off_support I μ (halfSpaceBasis e)
      (FullChartCompactPush.smooth_push I c hK hKT hsupport hψ)
      (FullChartCompactPush.compact_push I c hK hKT hsupport) hrho hpos u
      (fun h ↦ hp (FullChartCompactPush.tsupport_push_subset I c hK hKT hsupport h))

variable (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)

/-- The same classical tail has the actual first plane readings, a.e. on the
closed half-plane. Smoothness and support premises are proved for that tail. -/
theorem exists_lift_first_readings :
    ∃ N : ℕ, ∀ (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
      (n : ℕ), N ≤ n → ∀ i : Fin 2,
      readFirst e c z (mvfderiv ((𝓡∂ 2).transContinuousLinearEquiv e)
        (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n)) i =ᵐ[volume.restrict upperHalfPlane]
        fun x ↦ fderiv ℝ ((coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u).seq n)
          x (coordinateAxis i) := by
  obtain ⟨L, B, _, _, hLT, hseq⟩ := exists_lift_buffer e μ c hrho hpos hK hKT ψ hψ z hs hz
  obtain ⟨_, C, _, _, hclass⟩ := exists_classical_lifts e μ c hrho hpos hK hKT ψ hψ z hs hz
  refine ⟨max B C, fun u n hn i ↦ ?_⟩
  have he := readFirst_lift e c z hz hLT _
    (((coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u).seq_contDiff n).of_le (by norm_num))
    (hseq u n ((le_max_left B C).trans hn))
    (((hclass u n ((le_max_right B C).trans hn)).1).mdifferentiable (by simp)) i
  rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
  filter_upwards [ae_restrict_mem measurableSet_openUpperHalfPlane] with x hx
  exact he hx

/-- Scalar readings converge to the actual global weak cutoff scalar. -/
theorem tendsto_value_to_cutoffRaw
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦
      read e c z (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n) x -
        read e c z (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
          (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)).1 x)
      2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  apply (tendsto_read_value e μ c hrho hpos hK hKT ψ hψ z hs hz u).congr
  intro n
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  rw [read_cutoffRaw_value e μ c hrho hpos hK hKT ψ hψ hsupport z hz u hx]

/-- Actual first physical covectors converge in chart readings to the full
Leibniz covector of the global weak cutoff product. -/
theorem tendsto_first_to_cutoffRaw
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (i : Fin 2) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦
      readFirst e c z (mvfderiv ((𝓡∂ 2).transContinuousLinearEquiv e)
        (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n)) i x -
      readFirst e c z (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)).2 i x)
      2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_lift_first_readings e μ c hrho hpos hK hKT ψ hψ z hz hs
  apply ((coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u).tendsto_first i).congr'
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn ↦ ?_⟩
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [hN u n hn i,
    coordinateFirstClass_ae_read_cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport z hz u i]
    with x hl hc
  rw [hl, hc]

/-- All three errors relative to the actual global weak fields have finite
coordinate L2 norms on one uniform tail. -/
theorem exists_physical_errors_memLp :
    ∃ N : ℕ, ∀ (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
      (n : ℕ), N ≤ n →
      MemLp (fun x ↦ read e c z (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n) x -
        read e c z (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
          (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)).1 x)
        2 (volume.restrict upperHalfPlane) ∧
      ∀ i : Fin 2, MemLp (fun x ↦
        readFirst e c z (mvfderiv ((𝓡∂ 2).transContinuousLinearEquiv e)
          (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n)) i x -
        readFirst e c z (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
          (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)).2 i x)
        2 (volume.restrict upperHalfPlane) := by
  obtain ⟨B, hB⟩ := exists_read_errors_memLp e μ c hrho hpos hK hKT ψ hψ z hs hz
  obtain ⟨C, hC⟩ := exists_lift_first_readings e μ c hrho hpos hK hKT ψ hψ z hz hs
  refine ⟨max B C, fun u n hn ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · apply ((hB u n ((le_max_left B C).trans hn)).1).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [read_cutoffRaw_value e μ c hrho hpos hK hKT ψ hψ hsupport z hz u hx]
  · let A := coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u
    apply ((A.seq_first_memLp n i).sub (A.first_memLp i)).ae_eq
    filter_upwards [hC u n ((le_max_right B C).trans hn) i,
      coordinateFirstClass_ae_read_cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport z hz u i]
      with x hl hc
    dsimp only [Pi.sub_apply]
    rw [hl, hc]

/-- A sequence in the original classical weighted carrier is constructed for
every full weak input. The same functions are globally smooth, uniformly
compactly supported, and converge in all three coordinate readings to the
actual global weak cutoff product. This is not yet physical norm convergence. -/
theorem exists_classical_sequence_to_cutoffRaw :
    ∃ (S : Set M) (N : ℕ), IsCompact S ∧ S ⊆ (chartAt (EuclideanHalfSpace 2) c).source ∧
      ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      ∃ s : ℕ → MS.C1dT ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
        let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
        let f := fun n ↦ MS.C1dT.fn I μ (halfSpaceBasis e) rho δ (s n)
        let r := raw I μ (halfSpaceBasis e) (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)
        (∀ n, f n = liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u (n + N) ∧
          ContMDiff I 𝓘(ℝ, ℝ) ∞ (f n) ∧ tsupport (f n) ⊆ S) ∧
        (∀ n, MemLp (fun x ↦ read e c z (f n) x - read e c z r.1 x)
          2 (volume.restrict upperHalfPlane) ∧ ∀ i : Fin 2,
          MemLp (fun x ↦ readFirst e c z (mvfderiv I (f n)) i x - readFirst e c z r.2 i x)
            2 (volume.restrict upperHalfPlane)) ∧
        Tendsto (fun n ↦ (eLpNorm (fun x ↦ read e c z (f n) x - read e c z r.1 x)
          2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) ∧
        ∀ i : Fin 2, Tendsto (fun n ↦ (eLpNorm
          (fun x ↦ readFirst e c z (mvfderiv I (f n)) i x - readFirst e c z r.2 i x)
          2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  obtain ⟨S, B, hS, hSS, hclass⟩ := exists_classical_lifts e μ c hrho hpos hK hKT ψ hψ z hs hz
  obtain ⟨C, hmem⟩ := exists_physical_errors_memLp e μ c hrho hpos hK hKT ψ hψ hsupport z hz hs
  let N := max B C
  refine ⟨S, N, hS, hSS, fun u ↦ ?_⟩
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  let s : ℕ → MS.C1dT I μ (halfSpaceBasis e) rho δ := fun n ↦
    (show ↥(MS.C1d I μ (halfSpaceBasis e) rho δ) from
      ⟨liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u (n + N),
        (hclass u (n + N) ((le_max_left B C).trans (Nat.le_add_left N n))).2.2.1⟩)
  refine ⟨s, fun n ↦ ⟨rfl, (hclass u (n + N) ?_).1, (hclass u (n + N) ?_).2.1⟩,
    fun n ↦ hmem u (n + N) ?_, ?_, fun i ↦ ?_⟩
  · exact (le_max_left B C).trans (Nat.le_add_left N n)
  · exact (le_max_left B C).trans (Nat.le_add_left N n)
  · exact (le_max_right B C).trans (Nat.le_add_left N n)
  · exact (tendsto_value_to_cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport z hz hs u).comp
      (tendsto_add_atTop_nat N)
  · exact (tendsto_first_to_cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport z hz hs u i).comp
      (tendsto_add_atTop_nat N)

end SteklovLean.WeakW12SmoothLiftLimit

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.cutoffRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.cutoffRaw

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.cutoffRaw_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.cutoffRaw_fields

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.push_first_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.push_first_reading

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.cutoffRaw_first_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.cutoffRaw_first_reading

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.read_cutoffRaw_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.read_cutoffRaw_value

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.readFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.readFirst

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.coordinateFirstClass_ae_read_cutoffRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.coordinateFirstClass_ae_read_cutoffRaw

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.readFirst_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.readFirst_lift

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.exists_cutoff_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.exists_cutoff_support

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.exists_lift_first_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.exists_lift_first_readings

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.tendsto_value_to_cutoffRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.tendsto_value_to_cutoffRaw

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.tendsto_first_to_cutoffRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.tendsto_first_to_cutoffRaw

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.exists_physical_errors_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.exists_physical_errors_memLp

/-- info: 'SteklovLean.WeakW12SmoothLiftLimit.exists_classical_sequence_to_cutoffRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothLiftLimit.exists_classical_sequence_to_cutoffRaw
