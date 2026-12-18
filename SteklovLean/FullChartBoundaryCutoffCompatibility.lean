module

public import SteklovLean.FullChartBoundaryTraceOperator
public import SteklovLean.HalfSpaceTraceLocality
public import SteklovLean.BoundaryLinePeriodization

@[expose] public section

/-!
# Local compatibility of different geometric boundary cutoffs

The actual boundary traces agree wherever two cutoffs agree in an ambient
open neighborhood. Both cutoffs may use different compact chart buffers.
The first and second interior equalities are derived from weak uniqueness;
no trace or derivative compatibility is an input.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartBoundaryCutoffCompatibility

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryDensity
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceBoundaryLimits FullChartBoundaryTraceOperator HalfSpaceTraceLocality
open AffineHaarWeakTransport WeakDeriv
open BoundaryLinePeriodization BoundaryRealL2

private theorem weakSecond_unique_of_value_ae
    {f f' g g' h h' : CoordinatePlane → ℝ} {v w : CoordinatePlane} {U : Set CoordinatePlane}
    (hU : IsOpen U)
    (H : HasWeakSecondLineDerivAtOnLocallyL2 volume f g h v w U)
    (H' : HasWeakSecondLineDerivAtOnLocallyL2 volume f' g' h' v w U)
    (hv : ∀ᵐ x ∂volume, x ∈ U → f x = f' x) :
    (∀ᵐ x ∂volume, x ∈ U → g x = g' x) ∧
      (∀ᵐ x ∂volume, x ∈ U → h x = h' x) := by
  have Hnew : HasWeakSecondLineDerivAtOnLocallyL2 volume f' g h v w U := by
    refine ⟨⟨H.1.1.congr_ae_on hv (.of_forall fun _ _ ↦ rfl), H.1.2⟩, ?_⟩
    intro K hK hKU
    exact ⟨(H'.2 K hK hKU).1, (H.2 K hK hKU).2⟩
  exact Hnew.unique_on hU H'

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)

variable (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
  (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE))

/-- In the physical interior, the compact buffer indicator has no effect
on the actual localized value. -/
theorem coordinateValue_eq_on_upper
    (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {q : CoordinatePlane} (hq : q ∈ openUpperHalfPlane) :
    let y := (affine (coordinateFrame e) (-coordinateFrame e z)).symm q
    coordinateValue e μ C F rho δ hE n (K := K) ψ z x q = ψ y *
      (show Lp ℝ 2 (MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) from
        CompatibleWeakLaplacian.completedValueToW02 ((𝓡∂ 2).transContinuousLinearEquiv e)
          μ (halfSpaceBasis e) C F rho δ hE x)
        ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).symm y) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  have hq' : q ∈ T '' interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
    rw [coordinateFrame_image_model_interior e z (coordinate_zero_of_model_boundary e z hz)]
    exact hq
  have hy : T.symm q ∈ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
    obtain ⟨y, hy, rfl⟩ := hq'
    simpa using hy
  dsimp only [coordinateValue, Function.comp_apply]
  by_cases hqK : T.symm q ∈ K
  · exact Set.indicator_of_mem hqK _
  · rw [Set.indicator_of_notMem hqK]
    have hψq : ψ (T.symm q) = 0 := by
      by_contra hne
      exact hqK (interior_subset (hcut ⟨subset_tsupport ψ hne, hy⟩))
    exact (mul_eq_zero_of_left hψq _).symm

variable {K' : Set E} (hK' : IsCompact K')
  (hKT' : K' ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
  (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hcut' : tsupport χ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K')
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

/-- Equal cutoffs on an open neighborhood give equal value and both
first boundary traces there on the actual compatible geometric completion. -/
theorem coordinate_traces_eq_on_of_cutoff_eq {U : Set E} (hU : IsOpen U) (heq : EqOn ψ χ U) :
    let T := affine (coordinateFrame e) (-coordinateFrame e z)
    ∀ᵐ t ∂(volume : Measure ℝ), T.symm (boundaryPoint t) ∈ U →
      (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x : ℝ → ℝ) t =
        (coordinateTrace e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z hcut' hz x : ℝ → ℝ) t ∧
      ∀ i : Fin 2,
        (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x : ℝ → ℝ) t =
          (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z hcut' hz i x : ℝ → ℝ) t := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let V := T.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage T.symm.continuous
  let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
  let J' := coordinateJet e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z x
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
  let B := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z x hcut' hz
  have hvalue (q : CoordinatePlane) (hq : q ∈ V ∩ openUpperHalfPlane) :
      coordinateValue e μ C F rho δ hE n (K := K) ψ z x q =
        coordinateValue e μ C F rho δ hE n (K := K') χ z x q := by
    rw [coordinateValue_eq_on_upper e μ C F rho δ hE n ψ z x hcut hz hq.2,
      coordinateValue_eq_on_upper e μ C F rho δ hE n χ z x hcut' hz hq.2,
      heq hq.1]
  have hv : ∀ᵐ q ∂(volume : Measure CoordinatePlane), q ∈ V ∩ openUpperHalfPlane → J.1 q = J'.1 q := by
    filter_upwards [coordinateValue_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x,
      coordinateValue_ae e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z x] with q hq hq' hqu
    exact hq.trans ((hvalue q hqu).trans hq'.symm)
  have hj (i : Fin 2) :
      (∀ᵐ q ∂(volume : Measure CoordinatePlane), q ∈ V ∩ openUpperHalfPlane → J.2.1 i q = J'.2.1 i q) ∧
      (∀ᵐ q ∂(volume : Measure CoordinatePlane), q ∈ V ∩ openUpperHalfPlane → J.2.2 i 0 q = J'.2.2 i 0 q) := by
    exact weakSecond_unique_of_value_ae (hV.inter (isOpen_lt continuous_const (continuous_apply 0)))
      ((coordinateJet_weak e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x i 0).restrict
        inter_subset_right)
      ((coordinateJet_weak e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z hcut' hz x i 0).restrict
        inter_subset_right) hv
  have hup : ∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  have hvup : ∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ V →
      coordinateValue e μ C F rho δ hE n (K := K) ψ z x q =
        coordinateValue e μ C F rho δ hE n (K := K') χ z x q := by
    filter_upwards [hup] with q hq hqv
    exact hvalue q ⟨hqv, hq⟩
  have hjup (i : Fin 2) :
      (∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ V → J.2.1 i q = J'.2.1 i q) ∧
      (∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ V → J.2.2 i 0 q = J'.2.2 i 0 q) := by
    constructor
    · filter_upwards [ae_restrict_of_ae (hj i).1, hup] with q hq hqu hqv
      exact hq ⟨hqv, hqu⟩
    · filter_upwards [ae_restrict_of_ae (hj i).2, hup] with q hq hqu hqv
      exact hq ⟨hqv, hqu⟩
  have ht := valueTrace_ae_eq_on A B hV hvup (hjup 0).1
  have hfirst (i : Fin 2) := firstTrace_ae_eq_on A B i hV (hjup i).1 (hjup i).2
  have htr : ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ V →
      (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x : ℝ → ℝ) t =
        (coordinateTrace e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z hcut' hz x : ℝ → ℝ) t := by
    filter_upwards [ht, coordinateTrace_coe_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz,
      coordinateTrace_coe_ae e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z x hcut' hz] with t ht hψt hχt htv
    exact hψt.trans ((ht htv).trans hχt.symm)
  have hgr (i : Fin 2) : ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ V →
      (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x : ℝ → ℝ) t =
        (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z hcut' hz i x : ℝ → ℝ) t := by
    filter_upwards [hfirst i,
      coordinateFirstTrace_coe_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz i,
      coordinateFirstTrace_coe_ae e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z x hcut' hz i]
      with t ht hψt hχt htv
    exact hψt.trans ((ht htv).trans hχt.symm)
  filter_upwards [htr, ae_all_iff.mpr hgr] with t ht hg htu
  exact ⟨ht htu, fun i ↦ hg i htu⟩

/-- The same local agreement holds after the actual common-scale
periodization used to identify the fractional traces with L². -/
theorem periodized_traces_eq_on_of_cutoff_eq {U : Set E} (hU : IsOpen U) (heq : EqOn ψ χ U)
    {scale : ℝ} (hscale : 0 < scale) :
    let T := affine (coordinateFrame e) (-coordinateFrame e z)
    let τ := coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x
    let τ' := coordinateTrace e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z hcut' hz x
    let D := fun i ↦ coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x
    let D' := fun i ↦ coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z hcut' hz i x
    ∀ᵐ θ ∂CircleMeasure, T.symm (boundaryPoint (parameter scale θ)) ∈ U →
      (periodize hscale τ : AddCircle (2 * Real.pi) → ℝ) θ =
        (periodize hscale τ' : AddCircle (2 * Real.pi) → ℝ) θ ∧
      ∀ i : Fin 2, (periodize hscale (D i) : AddCircle (2 * Real.pi) → ℝ) θ =
        (periodize hscale (D' i) : AddCircle (2 * Real.pi) → ℝ) θ := by
  have H := coordinate_traces_eq_on_of_cutoff_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
    hK' hKT' χ hχ hcut hcut' hz hU heq
  have Hv := periodize_ae_eq_on hscale _ _ (H.mono fun t ht hu ↦ (ht hu).1)
  have Hd (i : Fin 2) := periodize_ae_eq_on hscale _ _ (H.mono fun t ht hu ↦ (ht hu).2 i)
  filter_upwards [Hv, ae_all_iff.mpr Hd] with θ hv hd hθ
  exact ⟨hv hθ, fun i ↦ hd i hθ⟩

/-- Two admissible cutoffs equal to one near the same boundary point
give the same local trace germ, uniformly for all completed fields. -/
theorem coordinate_traces_eq_near_boundary
    (hψone : ψ =ᶠ[𝓝 z] 1) (hχone : χ =ᶠ[𝓝 z] 1) :
    ∃ U : Set E, IsOpen U ∧ z ∈ U ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
        (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
        ∀ᵐ t ∂(volume : Measure ℝ),
          (affine (coordinateFrame e) (-coordinateFrame e z)).symm (boundaryPoint t) ∈ U →
          (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x : ℝ → ℝ) t =
            (coordinateTrace e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z hcut' hz x : ℝ → ℝ) t ∧
          ∀ i : Fin 2,
            (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x : ℝ → ℝ) t =
              (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK' hKT' χ hχ z hcut' hz i x : ℝ → ℝ) t := by
  obtain ⟨U, heq, hU, hzU⟩ := eventually_nhds_iff.mp (hψone.trans hχone.symm)
  exact ⟨U, hU, hzU, fun x ↦ coordinate_traces_eq_on_of_cutoff_eq e μ C F rho δ hE hrho hpos
    n hK hKT ψ hψ z x hK' hKT' χ hχ hcut hcut' hz hU (fun _ hx ↦ heq _ hx)⟩

/-- info: 'SteklovLean.FullChartBoundaryCutoffCompatibility.coordinateValue_eq_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValue_eq_on_upper

/-- info: 'SteklovLean.FullChartBoundaryCutoffCompatibility.coordinate_traces_eq_on_of_cutoff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinate_traces_eq_on_of_cutoff_eq

/-- info: 'SteklovLean.FullChartBoundaryCutoffCompatibility.periodized_traces_eq_on_of_cutoff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms periodized_traces_eq_on_of_cutoff_eq

/-- info: 'SteklovLean.FullChartBoundaryCutoffCompatibility.coordinate_traces_eq_near_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinate_traces_eq_near_boundary

end SteklovLean.FullChartBoundaryCutoffCompatibility
