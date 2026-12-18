module

public import SteklovLean.FullChartCompactPush
public import SteklovLean.WeakW12BoundaryCoordinates
public import SteklovLean.FullChartBoundaryPullbackApprox
public import SteklovLean.MeasureFinite
public import SteklovLean.ContGrad
public import SteklovLean.WeakW12Classical

@[expose] public section

/-! # Smooth physical lifts of the actual first weak chart approximation
The geometric buffer is chosen before every weak input and approximation index.
Actual compact smooth functions on the original manifold read back as the same
first approximants, including at the physical boundary. Their value and both
first coordinate readings converge. Weighted weak-norm convergence is separate.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12SmoothChartLift
open WeakW12Carrier WeakW12BoundaryCoordinates FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstApprox
open HalfSpaceWeakFirstSupport HalfSpaceWithinGreen FullChartBoundaryPullbackApprox
open ChartPush

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)

private theorem smooth_center (z : E) : ContDiff ℝ ∞ (affine (coordinateFrame e) (-coordinateFrame e z)) :=
  (coordinateFrame e).contDiff.add contDiff_const

/-- The actual centered coordinates retain the closed model, including its boundary. -/
theorem center_mem_upper (z : E) (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) {y : E} (hy : y ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e)) :
    affine (coordinateFrame e) (-coordinateFrame e z) y ∈ upperHalfPlane := by
  have hz0 : coordinateFrame e z 0 = 0 := coordinate_zero_of_model_boundary e z hz
  have hy0 : 0 ≤ coordinateFrame e y 0 := by
    rw [ModelWithCorners.transContinuousLinearEquiv_range] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [range_modelWithCornersEuclideanHalfSpace] at ha
    change 0 ≤ a.ofLp 0 at ha
    simpa only [coordinateFrame, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply, modelCoordinateEquiv_apply] using ha
  change 0 ≤ coordinateFrame e y 0 + -(coordinateFrame e z 0)
  simpa only [hz0, neg_zero, add_zero] using hy0

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] (c : M) (z : E)

/-- The original chart-source zero extension of a centered plane scalar. -/
def lift (v : CoordinatePlane → ℝ) : M → ℝ :=
  chartPush ((𝓡∂ 2).transContinuousLinearEquiv e) c
    (v ∘ affine (coordinateFrame e) (-coordinateFrame e z))

/-- The literal coordinate reading, extended by zero outside the valid chart target. -/
def read (f : M → ℝ) : CoordinatePlane → ℝ :=
  ((affine (coordinateFrame e) (-coordinateFrame e z)).symm ⁻¹'
    (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target).indicator
    (f ∘ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm ∘
      (affine (coordinateFrame e) (-coordinateFrame e z)).symm)

/-- The physical lift returns the original value on the whole valid chart target. -/
theorem lift_inverse (v : CoordinatePlane → ℝ) {y : E}
    (hy : y ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target) :
    lift e c z v ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm y) =
      v (affine (coordinateFrame e) (-coordinateFrame e z) y) :=
  FullChartCompactPush.push_inverse ((𝓡∂ 2).transContinuousLinearEquiv e) c hy

/-- The differential of the lifted function is the actual chain-rule covector
in the original chart, including at physical boundary points. -/
theorem mfderiv_lift [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 1 M] (v : CoordinatePlane → ℝ) (hv : ContDiff ℝ 1 v)
    {p : M} (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    mfderiv ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) (lift e c z v) p =
      (fderiv ℝ (v ∘ affine (coordinateFrame e) (-coordinateFrame e z))
        (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c p)).comp
          (mfderiv ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, E)
            (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c) p) :=
  FullChartCompactPush.mfderiv_push ((𝓡∂ 2).transContinuousLinearEquiv e) c
    (hv.comp ((smooth_center e z).of_le (by norm_num))).differentiable_one hp

/-- Reading a supported lift returns the same scalar on the entire closed
half-plane; outside the actual chart, its scalar support forces zero. -/
theorem read_lift {L : Set CoordinatePlane}
    (hLT : (affine (coordinateFrame e) (-coordinateFrame e z)).symm '' (L ∩ upperHalfPlane) ⊆
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target)
    (v : CoordinatePlane → ℝ) (hv : tsupport v ⊆ L) :
    EqOn (read e c z (lift e c z v)) v upperHalfPlane := by
  intro x hx
  by_cases hT : x ∈ (affine (coordinateFrame e) (-coordinateFrame e z)).symm ⁻¹'
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target
  · rw [read, indicator_of_mem hT]
    simpa only [comp_apply, Homeomorph.apply_symm_apply] using lift_inverse e c z v hT
  · rw [read, indicator_of_notMem hT]
    symm
    apply image_eq_zero_of_notMem_tsupport
    exact fun h ↦ hT (hLT ⟨x, ⟨hv h, hx⟩, rfl⟩)

end Geometry

section Weak
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (c : M) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)
  (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

omit [T2Space M] in
/-- The first plane derivative is the actual intrinsic differential read on
its original chart frame. This comparison uses the interior only for the
ordinary Euclidean derivative; physical boundary values remain unrestricted. -/
theorem first_lift_reading (v : CoordinatePlane → ℝ) (hv : ContDiff ℝ 1 v)
    (hf : MDifferentiable ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) (lift e c z v))
    (i : Fin 2) {y : E} (hy : y ∈ ClosableManifold.chartU ((𝓡∂ 2).transContinuousLinearEquiv e) c) :
    InvariantFieldChartLimits.gradientFieldChartReading ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) c (mvfderiv ((𝓡∂ 2).transContinuousLinearEquiv e) (lift e c z v)) i y =
      fderiv ℝ v (affine (coordinateFrame e) (-coordinateFrame e z) y) (coordinateAxis i) := by
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  have he : ClosableManifold.chartRep I c (lift e c z v) =ᶠ[𝓝 y] v ∘ T := by
    filter_upwards [(ClosableManifold.isOpen_chartU I c).mem_nhds hy] with q hq
    rw [ClosableManifold.chartRep_eq_of_mem I c (lift e c z v) hq]
    exact lift_inverse e c z v hq.1
  rw [← WeakW12Classical.classical_chart_reading I (halfSpaceBasis e) hf c i hy,
    he.fderiv_eq]
  have hT : HasFDerivAt T (coordinateFrame e).toContinuousLinearMap y :=
    (coordinateFrame e).hasFDerivAt.add_const (-coordinateFrame e z)
  rw [fderiv_comp y hv.differentiable_one.differentiableAt hT.differentiableAt, hT.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, coordinateFrame_basis]
  rfl

include hK hKT hz in
/-- A geometric buffer and one index control every original weak approximation.
The surrounding domain is open in the ambient plane; the chart target is only
required to be open relative to the closed model. -/
theorem exists_lift_buffer :
    ∃ (L : Set CoordinatePlane) (N : ℕ), IsCompact L ∧
      (affine (coordinateFrame e) (-coordinateFrame e z) '' K) ⊆ L ∧
      (affine (coordinateFrame e) (-coordinateFrame e z)).symm '' (L ∩ upperHalfPlane) ⊆
        (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target ∧
      ∀ (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
        (n : ℕ), N ≤ n →
        tsupport ((coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u).seq n) ⊆ L := by
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let U : Set CoordinatePlane := (I.symm ∘ T.symm) ⁻¹' (chartAt (EuclideanHalfSpace 2) c).target
  have hU : IsOpen U := (chartAt (EuclideanHalfSpace 2) c).open_target.preimage
    (I.continuous_symm.comp T.symm.continuous)
  have hKU : T '' K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    have ht := hKT hy
    rw [extChartAt_target] at ht
    simpa only [U, mem_preimage, comp_apply, Homeomorph.symm_apply_apply] using ht.1
  have hTK : IsCompact (T '' K) := hK.image T.continuous
  obtain ⟨L, N, hL, hKL, hLU, hsup⟩ := exists_common_buffer hTK hU hKU
  refine ⟨L, N, hL, hKL, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [extChartAt_target]
    exact ⟨hLU hx.1, uncenter_mem_range e z hz hx.2⟩
  · intro u n hn
    apply (hsup (upperHalfPlane.indicator (coordinateValue e μ c (K := K) ψ z u)) ?_ n hn).1
    apply closure_minimal _ hTK.isClosed
    intro x hx
    have hval : x ∈ support (coordinateValue e μ c (K := K) ψ z u) :=
      by rw [support_indicator] at hx; exact hx.2
    exact coordinateValue_tsupport_subset e μ c hK ψ z u (subset_tsupport _ hval)

/-- Lift the actual first-only inward mollification, with its original indexing. -/
def liftApprox (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
    (n : ℕ) : M → ℝ :=
  lift e c z ((coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u).seq n)

/-- One physical compact support and one tail index work for every weak input.
Every resulting function lies in the original classical weighted submodule. -/
theorem exists_classical_lifts :
    ∃ (S : Set M) (N : ℕ), IsCompact S ∧ S ⊆ (chartAt (EuclideanHalfSpace 2) c).source ∧
      ∀ (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
        (n : ℕ), N ≤ n →
        ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞
          (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n) ∧
        tsupport (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n) ⊆ S ∧
        liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n ∈
          MS.C1d ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ ∧
        ∀ (i : Fin 2) (y : E), y ∈ ClosableManifold.chartU ((𝓡∂ 2).transContinuousLinearEquiv e) c →
          InvariantFieldChartLimits.gradientFieldChartReading ((𝓡∂ 2).transContinuousLinearEquiv e)
            (halfSpaceBasis e) c
            (mvfderiv ((𝓡∂ 2).transContinuousLinearEquiv e)
              (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n)) i y =
            fderiv ℝ ((coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u).seq n)
              (affine (coordinateFrame e) (-coordinateFrame e z) y) (coordinateAxis i) := by
  obtain ⟨L, N, hL, _, hLT, hseq⟩ := exists_lift_buffer e μ c hrho hpos hK hKT ψ hψ z hs hz
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let B := T.symm '' (L ∩ upperHalfPlane)
  have hB : IsCompact B := (hL.inter_right isClosed_upper).image T.symm.continuous
  let S := (extChartAt I c).symm '' B
  have hS : IsCompact S := hB.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hLT)
  refine ⟨S, N, hS, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hLT hy)
  · intro u n hn
    let A := coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u
    have hsupport : tsupport (A.seq n ∘ T) ∩ range I ⊆ B := by
      intro y hy
      have ht : T y ∈ tsupport (A.seq n) := tsupport_comp_subset_preimage _ T.continuous hy.1
      exact ⟨T y, ⟨hseq u n hn ht, center_mem_upper e z hz hy.2⟩, T.symm_apply_apply y⟩
    have hd : ContDiff ℝ ∞ (A.seq n ∘ T) := (A.seq_contDiff n).comp (smooth_center e z)
    have hm := FullChartCompactPush.smooth_push I c hB hLT hsupport hd
    have hc := FullChartCompactPush.compact_push I c hB hLT hsupport
    refine ⟨hm, FullChartCompactPush.tsupport_push_subset I c hB hLT hsupport, ?_, ?_⟩
    · let : IsFiniteMeasureOnCompacts (MS.mu0 I μ (halfSpaceBasis e) rho δ) :=
        MS.isFiniteMeasureOnCompacts_mu0 I μ (halfSpaceBasis e) rho δ hrho hpos
      let : IsFiniteMeasureOnCompacts (MS.mu1 I μ (halfSpaceBasis e) rho δ) :=
        MS.isFiniteMeasureOnCompacts_mu1 I μ (halfSpaceBasis e) rho δ hrho hpos
      exact ContGrad.mem_C1d_of_contMDiff I μ (halfSpaceBasis e) rho δ
        (hm.of_le (by norm_num)) hc
    · intro i y hy
      exact first_lift_reading e c z (A.seq n) ((A.seq_contDiff n).of_le (by norm_num))
        (hm.mdifferentiable (by norm_num)) i hy

/-- All three read-back errors have finite L² norm on one common tail.
Thus the real-valued norm limits cannot rely on the value of toReal at infinity. -/
theorem exists_read_errors_memLp :
    ∃ N : ℕ, ∀ (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
      (n : ℕ), N ≤ n →
      MemLp (fun x ↦ read e c z (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n) x -
        coordinateValue e μ c (K := K) ψ z u x) 2 (volume.restrict upperHalfPlane) ∧
      ∀ i : Fin 2, MemLp (fun x ↦
        withinPartial (read e c z (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n)) i x -
          (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u : CoordinatePlane → ℝ) x)
        2 (volume.restrict upperHalfPlane) := by
  obtain ⟨L, N, _, _, hLT, hseq⟩ := exists_lift_buffer e μ c hrho hpos hK hKT ψ hψ z hs hz
  refine ⟨N, fun u n hn ↦ ?_⟩
  let A := coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u
  have he := read_lift e c z hLT (A.seq n) (hseq u n hn)
  constructor
  · apply ((A.seq_value_memLp n).sub A.value_memLp).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    change A.seq n x - _ = read e c z (lift e c z (A.seq n)) x - _
    rw [he hx]
  · intro i
    apply ((A.seq_first_memLp n i).sub (A.first_memLp i)).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    change fderiv ℝ (A.seq n) x (coordinateAxis i) - _ =
      fderivWithin ℝ (read e c z (lift e c z (A.seq n))) upperHalfPlane x (coordinateAxis i) - _
    rw [fderivWithin_congr' (𝕜 := ℝ) he hx,
      (A.seq_contDiff n).differentiable (by norm_num) |>.differentiableAt |>.fderivWithin
        (uniqueDiffOn_upper x hx)]

/-- The literal physical lifts have the original scalar L² limit when read
back in the full centered chart. This is coordinate energy convergence. -/
theorem tendsto_read_value
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦
      read e c z (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n) x -
        coordinateValue e μ c (K := K) ψ z u x) 2 (volume.restrict upperHalfPlane)).toReal)
      atTop (𝓝 0) := by
  obtain ⟨L, N, _, _, hLT, hseq⟩ := exists_lift_buffer e μ c hrho hpos hK hKT ψ hψ z hs hz
  let A := coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u
  apply A.tendsto_value.congr'
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn ↦ ?_⟩
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  change A.seq n x - _ = read e c z (lift e c z (A.seq n)) x - _
  rw [read_lift e c z hLT (A.seq n) (hseq u n hn) hx]

/-- Both first derivatives of the read-back lifts converge to the original
weak coordinate slots, using only the actual first approximation. -/
theorem tendsto_read_first
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (i : Fin 2) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦
      withinPartial (read e c z (liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u n)) i x -
        (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u : CoordinatePlane → ℝ) x)
      2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  obtain ⟨L, N, _, _, hLT, hseq⟩ := exists_lift_buffer e μ c hrho hpos hK hKT ψ hψ z hs hz
  let A := coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u
  apply (A.tendsto_first i).congr'
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn ↦ ?_⟩
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  have he := read_lift e c z hLT (A.seq n) (hseq u n hn)
  have hd := fderivWithin_congr' (𝕜 := ℝ) he hx
  change fderiv ℝ (A.seq n) x (coordinateAxis i) - _ =
    fderivWithin ℝ (read e c z (lift e c z (A.seq n))) upperHalfPlane x (coordinateAxis i) - _
  rw [hd, (A.seq_contDiff n).differentiable (by norm_num) |>.differentiableAt |>.fderivWithin
    (uniqueDiffOn_upper x hx)]

end Weak
end SteklovLean.WeakW12SmoothChartLift

/-- info: 'SteklovLean.WeakW12SmoothChartLift.center_mem_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.center_mem_upper

/-- info: 'SteklovLean.WeakW12SmoothChartLift.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.lift

/-- info: 'SteklovLean.WeakW12SmoothChartLift.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.read

/-- info: 'SteklovLean.WeakW12SmoothChartLift.lift_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.lift_inverse

/-- info: 'SteklovLean.WeakW12SmoothChartLift.mfderiv_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.mfderiv_lift

/-- info: 'SteklovLean.WeakW12SmoothChartLift.read_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.read_lift

/-- info: 'SteklovLean.WeakW12SmoothChartLift.first_lift_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.first_lift_reading

/-- info: 'SteklovLean.WeakW12SmoothChartLift.exists_lift_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.exists_lift_buffer

/-- info: 'SteklovLean.WeakW12SmoothChartLift.liftApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.liftApprox

/-- info: 'SteklovLean.WeakW12SmoothChartLift.exists_classical_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.exists_classical_lifts

/-- info: 'SteklovLean.WeakW12SmoothChartLift.tendsto_read_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.tendsto_read_value

/-- info: 'SteklovLean.WeakW12SmoothChartLift.tendsto_read_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.tendsto_read_first

/-- info: 'SteklovLean.WeakW12SmoothChartLift.exists_read_errors_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12SmoothChartLift.exists_read_errors_memLp
