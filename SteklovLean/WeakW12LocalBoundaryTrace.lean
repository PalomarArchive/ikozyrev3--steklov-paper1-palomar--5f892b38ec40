module

public import SteklovLean.WeakW12BoundaryCoordinates
public import SteklovLean.HalfSpaceWeakFirstGreen
public import SteklovLean.WeakW12

@[expose] public section

/-! # Bounded local boundary trace on the full weak W12 space

Every original first-order weak scalar class has a bounded linear local trace
in a genuine boundary chart. Membership of the actual normal energy graph is
proved from the constructed approximation, rather than being an input.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12LocalBoundaryTrace
open WeakW12Carrier WeakW12BoundaryCoordinates FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakTraceOperator
open HalfSpaceL2TraceClosure

abbrev PlaneL2 := Lp ℝ 2 (volume : Measure CoordinatePlane)

def restrictUpper : PlaneL2 →L[ℝ] L2up :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa only [one_smul] using Measure.restrict_le_self)

private theorem restrictUpper_eq {q : CoordinatePlane → ℝ} (v : PlaneL2)
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) (hv : (v : CoordinatePlane → ℝ) =ᵐ[volume] q) :
    restrictUpper v = hq.toLp q := by
  apply Lp.ext
  have hv' : (v : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane] q :=
    ae_restrict_of_ae hv
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_le_self) v).trans
      (hv'.trans hq.coeFn_toLp.symm)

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

/-- The actual value/normal pair as a bounded reading of the original full weak space. -/
def coordinateValuePair : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] L2up × L2up :=
  (restrictUpper.comp (coordinateValueClass e μ c hrho hpos hK hKT ψ hψ z)).prod
    (restrictUpper.comp (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z 0))

variable (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

/-- The pair contains the exact L2 classes approximated by the constructed sequence. -/
theorem coordinateValuePair_eq (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    let A := coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u
    coordinateValuePair e μ c hrho hpos hK hKT ψ hψ z u =
      (A.value_memLp.toLp _, (A.first_memLp 0).toLp _) := by
  let A := coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u
  exact Prod.ext
    (restrictUpper_eq _ A.value_memLp (coordinateValue_ae e μ c hrho hpos hK hKT ψ hψ z u))
    (restrictUpper_eq _ (A.first_memLp 0) .rfl)

include hs hz in
/-- Membership in the closed energy graph is derived for every full weak input. -/
theorem coordinateValuePair_mem (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    coordinateValuePair e μ c hrho hpos hK hKT ψ hψ z u ∈ energyClosure := by
  rw [coordinateValuePair_eq e μ c hrho hpos hK hKT ψ hψ z hs hz u]
  exact HalfSpaceWeakFirstTrace.valuePair_mem (coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u)

/-- Bounded linear local trace of the original full weak graph. -/
def coordinateTrace : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] L2bd :=
  closureTrace.comp ((coordinateValuePair e μ c hrho hpos hK hKT ψ hψ z).codRestrict energyClosure
    (fun u ↦ coordinateValuePair_mem e μ c hrho hpos hK hKT ψ hψ z hs hz u))

/-- The operator returns the constructed trace of the original compact scalar. -/
theorem coordinateTrace_eq (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    coordinateTrace e μ c hrho hpos hK hKT ψ hψ z hs hz u =
      HalfSpaceWeakFirstTrace.trace (coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u) :=
  congrArg closureTrace (Subtype.ext (coordinateValuePair_eq e μ c hrho hpos hK hKT ψ hψ z hs hz u))

/-- A single bound, constructed before the input, controls the local trace
by the original full weighted quadratic W12 norm. -/
theorem coordinateTrace_norm_le (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    ‖coordinateTrace e μ c hrho hpos hK hKT ψ hψ z hs hz u‖ ≤
      Real.sqrt 2 * ‖coordinateValuePair (δ := δ) e μ c hrho hpos hK hKT ψ hψ z‖ * ‖u‖ := by
  have H := closureTrace.le_of_opNorm_le norm_closureTrace_le
    ⟨coordinateValuePair e μ c hrho hpos hK hKT ψ hψ z u,
      coordinateValuePair_mem e μ c hrho hpos hK hKT ψ hψ z hs hz u⟩
  exact (H.trans (mul_le_mul_of_nonneg_left
    ((coordinateValuePair e μ c hrho hpos hK hKT ψ hψ z).le_opNorm u)
      (Real.sqrt_nonneg 2))).trans_eq (mul_assoc _ _ _).symm

/-- The local trace acts on all Hausdorff weak scalar classes. -/
def separatedTrace : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] L2bd :=
  SeparationQuotient.liftCLM (coordinateTrace e μ c hrho hpos hK hKT ψ hψ z hs hz)
    (fun _ _ h ↦ (h.map (coordinateTrace e μ c hrho hpos hK hKT ψ hψ z hs hz).continuous).eq)

/-- The quotient trace preserves the exact representative construction. -/
theorem separatedTrace_mk (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    separatedTrace e μ c hrho hpos hK hKT ψ hψ z hs hz (SeparationQuotient.mk u) =
      coordinateTrace e μ c hrho hpos hK hKT ψ hψ z hs hz u := rfl

/-- The local operator satisfies both genuine first Green identities for
the actual coordinate value and its constructed first derivative classes. -/
theorem coordinateTrace_green (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (i : Fin 2)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ q, coordinateValue e μ c (K := K) ψ z u q * fderiv ℝ φ q (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane) =
      -(if i = 0 then boundaryPairing (coordinateTrace e μ c hrho hpos hK hKT ψ hψ z hs hz u) φ else 0) -
        ∫ q, coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u q * φ q
          ∂(volume.restrict upperHalfPlane) := by
  rw [coordinateTrace_eq]
  exact HalfSpaceWeakFirstGreen.firstGreen (coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u) i hφ hφc

/-- At every genuine boundary chart point, geometry supplies the cutoff,
buffer and bounded trace operator simultaneously for the whole weak space. -/
theorem exists_boundary_trace
    (hzT : z ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target) (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    ∃ (K : Set E) (ψ : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target) (hψ : ContDiff ℝ ∞ ψ)
      (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K),
      HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 z] 1 ∧ tsupport ψ ∩ range ((𝓡∂ 2).transContinuousLinearEquiv e) ⊆ K ∧
      ∃ T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] L2bd,
        ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ, T (SeparationQuotient.mk u) =
          HalfSpaceWeakFirstTrace.trace (coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u) := by
  obtain ⟨K, ψ, hK, hKT, hψ, hψc, hone, hsupport, hs⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff ((𝓡∂ 2).transContinuousLinearEquiv e) c hzT
  exact ⟨K, ψ, hK, hKT, hψ, hs, hψc, hone, hsupport,
    separatedTrace e μ c hrho hpos hK hKT ψ hψ z hs hz,
    fun u ↦ coordinateTrace_eq e μ c hrho hpos hK hKT ψ hψ z hs hz u⟩

end SteklovLean.WeakW12LocalBoundaryTrace

/-- info: 'SteklovLean.WeakW12LocalBoundaryTrace.coordinateValuePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalBoundaryTrace.coordinateValuePair

/-- info: 'SteklovLean.WeakW12LocalBoundaryTrace.coordinateValuePair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalBoundaryTrace.coordinateValuePair_eq

/-- info: 'SteklovLean.WeakW12LocalBoundaryTrace.coordinateValuePair_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalBoundaryTrace.coordinateValuePair_mem

/-- info: 'SteklovLean.WeakW12LocalBoundaryTrace.coordinateTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalBoundaryTrace.coordinateTrace

/-- info: 'SteklovLean.WeakW12LocalBoundaryTrace.coordinateTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalBoundaryTrace.coordinateTrace_eq

/-- info: 'SteklovLean.WeakW12LocalBoundaryTrace.coordinateTrace_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalBoundaryTrace.coordinateTrace_norm_le

/-- info: 'SteklovLean.WeakW12LocalBoundaryTrace.separatedTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalBoundaryTrace.separatedTrace

/-- info: 'SteklovLean.WeakW12LocalBoundaryTrace.separatedTrace_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalBoundaryTrace.separatedTrace_mk

/-- info: 'SteklovLean.WeakW12LocalBoundaryTrace.coordinateTrace_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalBoundaryTrace.coordinateTrace_green

/-- info: 'SteklovLean.WeakW12LocalBoundaryTrace.exists_boundary_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalBoundaryTrace.exists_boundary_trace
