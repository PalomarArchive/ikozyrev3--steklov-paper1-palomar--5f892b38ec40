module

public import SteklovLean.WeakW12ChartLocalization
public import SteklovLean.RestrictedL2ZeroExtension
public import SteklovLean.FullChartAffineWeakJet
public import SteklovLean.HalfSpaceWeakFirstSupport

@[expose] public section

/-! # Actual first-order boundary coordinates of every full weak W12 element

A compact chart cutoff, zero extension and the true centered affine map give
bounded L2 readings on the coordinate plane. Their weak identities hold on the
open upper half-plane. The compact scalar is the original physical scalar in
these coordinates, and its smooth first-order approximation is constructed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12BoundaryCoordinates
open WeakW12Carrier WeakW12ChartLocalization RestrictedL2ZeroExtension
open AffineHaarWeakTransport FullChartAffineWeakJet WeakDeriv
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstApprox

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

/-- Bounded value reading using the true Haar scaling of the coordinate map. -/
def coordinateValueClass : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  (transportL2 μ volume (coordinateFrame e) (-coordinateFrame e z)).comp
    ((zeroExtension μ hK.measurableSet).toContinuousLinearMap.comp
      (localizedValue ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) c hrho hpos hK hKT ψ hψ))

/-- The corresponding bounded first reading, for each actual coordinate axis. -/
def coordinateFirstClass (i : Fin 2) :
    Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  (transportL2 μ volume (coordinateFrame e) (-coordinateFrame e z)).comp
    ((zeroExtension μ hK.measurableSet).toContinuousLinearMap.comp
      (localizedFirst ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) c hrho hpos hK hKT ψ hψ i))

/-- A compact representative retaining the literal original scalar. -/
def coordinateValue (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) : CoordinatePlane → ℝ :=
  (K.indicator (fun y ↦ ψ y * (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm y))) ∘
    (affine (coordinateFrame e) (-coordinateFrame e z)).symm

/-- A cutoff equal to one near the chart point preserves every original
scalar there, uniformly in the input and including physical boundary points. -/
theorem coordinateValue_eventually_eq
    (hsupport : tsupport ψ ∩ range ((𝓡∂ 2).transContinuousLinearEquiv e) ⊆ K)
    (hone : ψ =ᶠ[𝓝 z] 1) :
    ∀ᶠ y in 𝓝 z, y ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e) →
      ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
        coordinateValue e μ c (K := K) ψ z u
          (affine (coordinateFrame e) (-coordinateFrame e z) y) =
            (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1
              ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm y) := by
  filter_upwards [hone] with y hy hyr u
  have hyone : ψ y = 1 := hy
  have hyS : y ∈ tsupport ψ := subset_tsupport _ (by
    change ψ y ≠ 0
    rw [hyone]
    exact one_ne_zero)
  have hyK := hsupport ⟨hyS, hyr⟩
  simp only [coordinateValue, Function.comp_apply, Homeomorph.symm_apply_apply,
    indicator_of_mem hyK, hyone, one_mul]

/-- The bounded value class has exactly the literal compact representative. -/
theorem coordinateValue_ae (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    (coordinateValueClass e μ c hrho hpos hK hKT ψ hψ z u : CoordinatePlane → ℝ) =ᵐ[volume]
      coordinateValue e μ c (K := K) ψ z u :=
  transportL2_coe_ae μ volume (coordinateFrame e) (-coordinateFrame e z) _
    (zeroExtension_coe_ae μ hK.measurableSet _
      (localizedValue_coe_ae ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) c hrho hpos hK hKT ψ hψ u))

/-- First classes retain the full original coordinate Leibniz expression. -/
theorem coordinateFirstClass_ae (i : Fin 2) (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u : CoordinatePlane → ℝ) =ᵐ[volume]
      (K.indicator (fun y ↦ ψ y *
        InvariantFieldChartLimits.gradientFieldChartReading ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) c (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).2 i y +
        (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm y) * fderiv ℝ ψ y ((halfSpaceBasis e) i))) ∘
        (affine (coordinateFrame e) (-coordinateFrame e z)).symm :=
  transportL2_coe_ae μ volume (coordinateFrame e) (-coordinateFrame e z) _
    (zeroExtension_coe_ae μ hK.measurableSet _
      (localizedFirst_coe_ae ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) c hrho hpos hK hKT ψ hψ i u))

include hK in
/-- Compact support is derived without any regularity of the weak representative. -/
theorem coordinateValue_hasCompactSupport (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    HasCompactSupport (coordinateValue e μ c (K := K) ψ z u) := by
  apply HasCompactSupport.comp_homeomorph
  exact HasCompactSupport.intro hK (fun y hy ↦ indicator_of_notMem hy _)

include hK in
/-- One fixed compact chart image contains all scalar supports. -/
theorem coordinateValue_tsupport_subset (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    tsupport (coordinateValue e μ c (K := K) ψ z u) ⊆
      affine (coordinateFrame e) (-coordinateFrame e z) '' K := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  intro y hy
  have hy' := tsupport_comp_subset_preimage _ T.symm.continuous hy
  have hKy : T.symm y ∈ K := closure_minimal support_indicator_subset hK.isClosed hy'
  exact ⟨T.symm y, hKy, T.apply_symm_apply y⟩

include hrho hpos hK hKT hψ in
/-- The actual compact scalar is L2 for the prescribed plane Lebesgue measure. -/
theorem coordinateValue_memLp (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    MemLp (coordinateValue e μ c (K := K) ψ z u) 2 volume :=
  (Lp.memLp (coordinateValueClass e μ c hrho hpos hK hKT ψ hψ z u)).ae_eq
    (coordinateValue_ae e μ c hrho hpos hK hKT ψ hψ z u)

/-- Both actual first weak identities after chart extension and centering.
There is no identity across the physical boundary in this conclusion. -/
theorem coordinateValue_weak
    (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) (i : Fin 2) (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    HasWeakLineDerivAtOn volume (coordinateValue e μ c (K := K) ψ z u)
      (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u)
      (coordinateAxis i) openUpperHalfPlane := by
  let V := zeroExtension μ hK.measurableSet (localizedValue ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) c hrho hpos hK hKT ψ hψ u)
  let G := zeroExtension μ hK.measurableSet (localizedFirst ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) c hrho hpos hK hKT ψ hψ i u)
  have H := zeroExtension_weakLine μ hK.measurableSet
    (localized_weak_on_model ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) c hrho hpos hK hKT ψ hψ hs i u)
  have Ht := weakLine_affine μ volume (coordinateFrame e) (-coordinateFrame e z) H
  rw [coordinateFrame_basis,
    coordinateFrame_image_model_interior e z (coordinate_zero_of_model_boundary e z hz)] at Ht
  have hv := transportL2_coe_ae μ volume (coordinateFrame e) (-coordinateFrame e z) V .rfl
  have hg := transportL2_coe_ae μ volume (coordinateFrame e) (-coordinateFrame e z) G .rfl
  have Hclass := Ht.congr_ae_on (hv.symm.mono fun _ hx _ ↦ hx) (hg.symm.mono fun _ hx _ ↦ hx)
  exact Hclass.congr_ae_on
    ((coordinateValue_ae e μ c hrho hpos hK hKT ψ hψ z u).mono fun _ hx _ ↦ hx)
    (.of_forall fun _ _ ↦ rfl)

/-- Constructed smooth first-order approximation of every original weak
input in a physical boundary chart. Only three L2 slots are used. -/
def coordinateApprox
    (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    Approx (coordinateValue e μ c (K := K) ψ z u)
      (fun i ↦ (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u : CoordinatePlane → ℝ)) := by
  apply approx ((coordinateValue_memLp e μ c hrho hpos hK hKT ψ hψ z u).restrict upperHalfPlane)
    (fun i ↦ (Lp.memLp (coordinateFirstClass e μ c hrho hpos hK hKT ψ hψ z i u)).restrict upperHalfPlane)
    (fun i ↦ coordinateValue_weak e μ c hrho hpos hK hKT ψ hψ z hs hz i u)
  apply HasCompactSupport.intro (coordinateValue_hasCompactSupport e μ c hK ψ z u)
  intro y hy
  by_cases hyup : y ∈ upperHalfPlane
  · rw [indicator_of_mem hyup]
    exact image_eq_zero_of_notMem_tsupport hy
  · exact indicator_of_notMem hyup _

end SteklovLean.WeakW12BoundaryCoordinates

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateValueClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateValueClass

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateFirstClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateFirstClass

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateValue

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_ae

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateFirstClass_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateFirstClass_ae

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_hasCompactSupport

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_tsupport_subset

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_memLp

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_weak

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateApprox

/-- info: 'SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_eventually_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryCoordinates.coordinateValue_eventually_eq
