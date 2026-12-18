module

public import SteklovLean.WeakW12LocalBoundaryTrace
public import SteklovLean.FullChartBoundaryPullbackApprox

@[expose] public section

/-! # Classical reading of the local trace on the full weak W12 space

For any C1 physical scalar representing the original weighted L2 value,
the local trace is its literal localized boundary restriction. The coordinate
normal derivative equality is derived by weak uniqueness, not assumed.
-/
noncomputable section
open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.WeakW12LocalTraceClassical
open WeakW12Carrier WeakW12BoundaryCoordinates WeakW12LocalBoundaryTrace
open FullChartAffineWeakJet AffineHaarWeakTransport WeakDeriv
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen HalfSpaceWithinApprox

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (c : M) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)

/-- The literal localized physical scalar, without a discontinuous indicator. -/
def scalar (f : M → ℝ) (q : CoordinatePlane) : ℝ :=
  let y := (affine (coordinateFrame e) (-coordinateFrame e z)).symm q
  ψ y * f ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm y)

include hKT hψ in
/-- The localized physical C1 scalar is C1 within the closed half-plane. -/
theorem scalar_contDiffOn
    (hsupport : tsupport ψ ∩ range ((𝓡∂ 2).transContinuousLinearEquiv e) ⊆ K) (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {f : M → ℝ} (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f) :
    ContDiffOn ℝ 1 (scalar e c ψ z f) upperHalfPlane := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  have hT : ContDiff ℝ ∞ T.symm :=
    (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  intro q hq
  have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hq
  by_cases hS : T.symm q ∈ tsupport ψ
  · have htarget := hKT (hsupport ⟨hS, hr⟩)
    have hi := hf.contMDiffAt.comp_contMDiffWithinAt (T.symm q)
      (contMDiffWithinAt_extChartAt_symm_range (n := 1) c htarget)
    have hc := hi.contDiffWithinAt.comp q (hT.of_le (by norm_num)).contDiffAt.contDiffWithinAt
      (fun y hy ↦ FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hy)
    exact (((hψ.of_le (by norm_num)).comp (hT.of_le (by norm_num))).contDiffAt.contDiffWithinAt).mul hc
  · have he := (notMem_tsupport_iff_eventuallyEq.mp hS).comp_tendsto hT.continuous.continuousAt
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    change ψ (T.symm y) = 0 at hy
    change ψ (T.symm y) * _ = 0
    rw [hy, zero_mul]

/-- The support comes solely from the geometric cutoff. -/
theorem scalar_hasCompactSupport (hψc : HasCompactSupport ψ) (f : M → ℝ) :
    HasCompactSupport (scalar e c ψ z f) :=
  (hψc.comp_homeomorph (affine (coordinateFrame e) (-coordinateFrame e z)).symm).mul_right

variable (hsupport : tsupport ψ ∩ range ((𝓡∂ 2).transContinuousLinearEquiv e) ⊆ K)
  (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (f : M → ℝ)
  (hx : (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 =ᵐ[MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ] f)

include hx hrho hpos hK hKT hψ hsupport hz in
/-- Original weighted scalar equality transports to the actual localized
half-plane scalar, including the null physical boundary. -/
theorem coordinateValue_ae_scalar :
    coordinateValue e μ c (K := K) ψ z u =ᵐ[volume.restrict upperHalfPlane] scalar e c ψ z f := by
  let V := RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet
    (WeakW12ChartLocalization.localizedValue ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) c hrho hpos hK hKT ψ hψ u)
  have hV := RestrictedL2ZeroExtension.zeroExtension_coe_ae μ hK.measurableSet _
    (WeakW12ChartLocalization.localizedValue_coe_ae ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) c hrho hpos hK hKT ψ hψ u)
  have hp := CompactChartL2Transport.comp_symm_ae_eq_of_compactWeighted_ae_eq
    ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) c hrho hpos (2 * δ) hK hKT (ae_restrict_of_ae hx)
  have hi := (ae_eq_restrict_iff_indicator_ae_eq hK.measurableSet).mp
    (Filter.EventuallyEq.mul (Filter.EventuallyEq.rfl (f := ψ)) hp)
  have ht := transportL2_coe_ae μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e z) V (hV.trans hi)
  have hv := coordinateValue_ae e μ c hrho hpos hK hKT ψ hψ z u
  have he := hv.symm.trans ht
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_upperHalfPlane] with q hq hqu
  rw [hq]
  dsimp only [Function.comp_apply, scalar]
  let y := (affine (coordinateFrame e) (-coordinateFrame e z)).symm q
  by_cases hy : y ∈ K
  · exact indicator_of_mem hy _
  · rw [indicator_of_notMem hy]
    have hc : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun hS ↦ hy
      (hsupport ⟨hS, FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hqu⟩))
    change 0 = ψ y * _
    rw [hc, zero_mul]

include hx hrho hpos hsupport hs hz in
/-- The normal weak slot is forced by the scalar's C1 reading; derivative
compatibility is a proved consequence, not an additional input. -/
theorem coordinateNormal_ae_scalar (hψc : HasCompactSupport ψ) (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f) :
    (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z 0 u : CoordinatePlane → ℝ)
      =ᵐ[volume.restrict upperHalfPlane] withinPartial (scalar e c ψ z f) 0 := by
  have hv := coordinateValue_ae_scalar e μ c hrho hpos hK hKT ψ hψ z hsupport hz u f hx
  have H1 : HasWeakLineDerivAtOnLocallyL2 volume (coordinateValue e μ c (K := K) ψ z u)
      (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z 0 u) (coordinateAxis 0) openUpperHalfPlane :=
    ⟨coordinateValue_weak e μ c hrho hpos hK hKT ψ hψ z hs hz 0 u,
      fun K _ _ ↦ ⟨(coordinateValue_memLp e μ c hrho hpos hK hKT ψ hψ z u).restrict K,
        (Lp.memLp (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z 0 u)).restrict K⟩⟩
  have H1' := H1.congr_ae_on
    ((ae_imp_of_ae_restrict hv).mono (fun q hq hqu ↦ hq (open_upper_subset hqu)))
    (Filter.Eventually.of_forall (fun _ _ ↦ rfl))
  have hS := scalar_contDiffOn e c hKT ψ hψ z hsupport hz hf
  have hSc := scalar_hasCompactSupport e c ψ z hψc f
  have hmem : MemLp (scalar e c ψ z f) 2 (volume.restrict upperHalfPlane) :=
    memLp_restrict_of_continuousOn isClosed_upper hS.continuousOn hSc 2
  have hdmem := memLp_withinPartial hS hSc 0 2
  have H2 : HasWeakLineDerivAtOnLocallyL2 volume (scalar e c ψ z f)
      (withinPartial (scalar e c ψ z f) 0) (coordinateAxis 0) openUpperHalfPlane := by
    refine ⟨weak_withinPartial hS 0, ?_⟩
    intro K _ hKU
    have hm := Measure.restrict_mono (hKU.trans open_upper_subset) (le_refl (volume : Measure CoordinatePlane))
    exact ⟨hmem.mono_measure hm, hdmem.mono_measure hm⟩
  have he := H1'.unique_on isOpen_upper H2
  rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem isOpen_upper.measurableSet] with q hq hqu
  exact hq hqu

include hx hrho hpos hsupport hs hz in
/-- Every first weak coordinate slot of a classical representative is its
literal one-sided coordinate derivative.  The earlier normal-slot result is
the special case `i = 0`; the same weak uniqueness argument works for the
tangential slot and is needed by intrinsic `W¹˒²` estimates. -/
theorem coordinateFirst_ae_scalar (hψc : HasCompactSupport ψ)
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f)
    (i : Fin 2) :
    (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u : CoordinatePlane → ℝ)
      =ᵐ[volume.restrict upperHalfPlane] withinPartial (scalar e c ψ z f) i := by
  have hv := coordinateValue_ae_scalar e μ c hrho hpos hK hKT ψ hψ z hsupport hz u f hx
  have H1 : HasWeakLineDerivAtOnLocallyL2 volume (coordinateValue e μ c (K := K) ψ z u)
      (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u) (coordinateAxis i)
        openUpperHalfPlane :=
    ⟨coordinateValue_weak e μ c hrho hpos hK hKT ψ hψ z hs hz i u,
      fun L _ _ ↦ ⟨(coordinateValue_memLp e μ c hrho hpos hK hKT ψ hψ z u).restrict L,
        (Lp.memLp (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u)).restrict L⟩⟩
  have H1' := H1.congr_ae_on
    ((ae_imp_of_ae_restrict hv).mono (fun q hq hqu ↦ hq (open_upper_subset hqu)))
    (Filter.Eventually.of_forall (fun _ _ ↦ rfl))
  have hS := scalar_contDiffOn e c hKT ψ hψ z hsupport hz hf
  have hSc := scalar_hasCompactSupport e c ψ z hψc f
  have hmem : MemLp (scalar e c ψ z f) 2 (volume.restrict upperHalfPlane) :=
    memLp_restrict_of_continuousOn isClosed_upper hS.continuousOn hSc 2
  have hdmem := memLp_withinPartial hS hSc i 2
  have H2 : HasWeakLineDerivAtOnLocallyL2 volume (scalar e c ψ z f)
      (withinPartial (scalar e c ψ z f) i) (coordinateAxis i) openUpperHalfPlane := by
    refine ⟨weak_withinPartial hS i, ?_⟩
    intro L _ hLU
    have hm := Measure.restrict_mono (hLU.trans open_upper_subset)
      (le_refl (volume : Measure CoordinatePlane))
    exact ⟨hmem.mono_measure hm, hdmem.mono_measure hm⟩
  have he := H1'.unique_on isOpen_upper H2
  rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem isOpen_upper.measurableSet] with q hq hqu
  exact hq hqu

include hx hrho hpos hsupport hs hz in
/-- The local full weak trace agrees with the literal localized boundary
restriction of any C1 physical representative of its original scalar class. -/
theorem trace_eq_classical (hψc : HasCompactSupport ψ) (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f) :
    (coordinateTrace e μ c hrho hpos hK hKT ψ hψ z hs hz u : ℝ → ℝ)
      =ᵐ[volume] fun t ↦ scalar e c ψ z f (boundaryPoint t) := by
  rw [coordinateTrace_eq]
  exact HalfSpaceWeakFirstGreen.trace_eq_boundary
    (coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u)
    (scalar_contDiffOn e c hKT ψ hψ z hsupport hz hf)
    (scalar_hasCompactSupport e c ψ z hψc f)
    (coordinateValue_ae_scalar e μ c hrho hpos hK hKT ψ hψ z hsupport hz u f hx)
    (coordinateNormal_ae_scalar e μ c hrho hpos hK hKT ψ hψ z hsupport hs hz u f hx hψc hf)

end SteklovLean.WeakW12LocalTraceClassical

/-- info: 'SteklovLean.WeakW12LocalTraceClassical.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalTraceClassical.scalar

/-- info: 'SteklovLean.WeakW12LocalTraceClassical.scalar_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalTraceClassical.scalar_contDiffOn

/-- info: 'SteklovLean.WeakW12LocalTraceClassical.scalar_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalTraceClassical.scalar_hasCompactSupport

/-- info: 'SteklovLean.WeakW12LocalTraceClassical.coordinateValue_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalTraceClassical.coordinateValue_ae_scalar

/-- info: 'SteklovLean.WeakW12LocalTraceClassical.coordinateNormal_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalTraceClassical.coordinateNormal_ae_scalar

/-- info: 'SteklovLean.WeakW12LocalTraceClassical.coordinateFirst_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalTraceClassical.coordinateFirst_ae_scalar

/-- info: 'SteklovLean.WeakW12LocalTraceClassical.trace_eq_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalTraceClassical.trace_eq_classical
