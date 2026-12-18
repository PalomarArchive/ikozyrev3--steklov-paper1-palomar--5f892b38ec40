module

public import SteklovLean.FullChartPlanePullbackWeak
public import SteklovLean.FullChartBoundaryCutoffCompatibility

@[expose] public section

/-!
# Reading one completed geometric scalar in different full boundary charts

The actual transition preserves physical points and the open half-plane.
Both coordinate values read the same completed global scalar. Their local
agreement, with explicit geometric cutoff conditions, determines the weak
first and second slots through distributional uniqueness.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartGeometricPullback

open FullChartBoundaryPullbackApprox FullChartPlaneTransitionBounds FullChartPlanePullbackJet
open FullChartPlanePullbackWeak FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinApprox

section PhysicalTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- Both inverse centered charts recover the same physical point on the
true overlap, without any representative or derivative assumption. -/
theorem inverseChart_planeTransition {q : CoordinatePlane} (hq : q ∈ planeOverlap e z c d) :
    (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d).symm
      ((affine (coordinateFrame e) (-coordinateFrame e w)).symm (planeTransition e z w c d q)) =
    (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm
      ((affine (coordinateFrame e) (-coordinateFrame e z)).symm q) := by
  unfold planeTransition
  rw [Homeomorph.symm_apply_apply]
  exact (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d).left_inv hq.2

/-- A true interior point remains interior under the centered physical
chart change. Boundary preservation of the inverse excludes collapse to the seam. -/
theorem planeTransition_mem_open_upper
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {q : CoordinatePlane} (hq : q ∈ openUpperHalfPlane) (hqu : q ∈ planeOverlap e z c d) :
    planeTransition e z w c d q ∈ openUpperHalfPlane := by
  have hyu : 0 ≤ (planeTransition e z w c d q) 0 :=
    planeOverlap_subset_upper e w d c hw (planeTransition_mem_overlap e z w c d hqu)
  change 0 < (planeTransition e z w c d q) 0
  by_contra! hy
  have hy0 : (planeTransition e z w c d q) 0 = 0 := le_antisymm hy hyu
  have hb : planeTransition e z w c d q = boundaryPoint ((planeTransition e z w c d q) 1) := by
    ext k
    fin_cases k
    · exact hy0
    · rfl
  have hrev := planeTransition_mem_overlap e z w c d hqu
  rw [hb] at hrev
  have hback := planeTransition_boundary e w z d c hw hz
    ((boundary_mem_planeOverlap_iff e w d c _).mp hrev)
  rw [← hb, planeTransition_inverse e z w c d hqu] at hback
  have hq0 := congrArg (fun v : CoordinatePlane ↦ v 0) hback
  change q 0 = 0 at hq0
  exact (ne_of_gt hq) hq0

end PhysicalTransition

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartBoundaryDensity FullChartBoundaryCutoffCompatibility
open WeakDeriv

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
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n m : ℕ)
  {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (hLT : L ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres m)).target)
  (ψ φ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) (z w : E)
  (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hcut' : tsupport φ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior L)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
    (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE))

include hcut hcut' hz hw in
/-- Equal physical cutoff readings give equal readings of the very same
completed global scalar in the two charts. No scalar compatibility is assumed. -/
theorem coordinateValue_transition {q : CoordinatePlane} (hq : q ∈ openUpperHalfPlane)
    (hqu : q ∈ planeOverlap e z (C.centres n) (C.centres m))
    (hc : ψ ((affine (coordinateFrame e) (-coordinateFrame e z)).symm q) =
      φ ((affine (coordinateFrame e) (-coordinateFrame e w)).symm
        (planeTransition e z w (C.centres n) (C.centres m) q))) :
    coordinateValue e μ C F rho δ hE n (K := K) ψ z x q =
      coordinateValue e μ C F rho δ hE m (K := L) φ w x
        (planeTransition e z w (C.centres n) (C.centres m) q) := by
  rw [coordinateValue_eq_on_upper e μ C F rho δ hE n ψ z x hcut hz hq,
    coordinateValue_eq_on_upper e μ C F rho δ hE m φ w x hcut' hw
      (planeTransition_mem_open_upper e z w (C.centres n) (C.centres m) hz hw hq hqu)]
  rw [inverseChart_planeTransition e z w (C.centres n) (C.centres m) hqu, hc]


include hK hL hKT hLT hψ hφ hrho hpos hcut hcut' hz hw in
/-- On a region where the extra cutoff equals one and the two geometric
cutoffs agree, both transformed weak slots are the actual second-chart
readings of this same completed element. No derivative equality is a premise. -/
theorem coordinateJet_transition_on {χ : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z (C.centres n) (C.centres m))
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (hone : ∀ q ∈ U ∩ openUpperHalfPlane, χ q = 1)
    (hc : ∀ q ∈ U ∩ openUpperHalfPlane,
      ψ ((affine (coordinateFrame e) (-coordinateFrame e z)).symm q) =
        φ ((affine (coordinateFrame e) (-coordinateFrame e w)).symm
          (planeTransition e z w (C.centres n) (C.centres m) q))) (i j : Fin 2) :
    let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
    let J' := coordinateJet e μ C F rho δ hE hrho hpos m hL hLT φ hφ w x
    let f := coordinateValue e μ C F rho δ hE m (K := L) φ w x
    (∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ U →
      firstPullback e z w (C.centres n) (C.centres m) χ f (fun k ↦ J'.2.1 k) i q = J.2.1 i q) ∧
    (∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ U →
      secondPullback e z w (C.centres n) (C.centres m) χ f
        (fun k ↦ J'.2.1 k) (fun k l ↦ J'.2.2 k l) i j q = J.2.2 i j q) := by
  let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
  let J' := coordinateJet e μ C F rho δ hE hrho hpos m hL hLT φ hφ w x
  let f := coordinateValue e μ C F rho δ hE m (K := L) φ w x
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos m hL hLT φ hφ w x hcut' hw
  have he : ∀ᵐ q ∂(volume : Measure CoordinatePlane), q ∈ U ∩ openUpperHalfPlane →
      localizedPullback e z w (C.centres n) (C.centres m) χ f q = J.1 q := by
    filter_upwards [coordinateValue_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x]
      with q hq hqu
    have hχq := hone q hqu
    have hqo : q ∈ planeOverlap e z (C.centres n) (C.centres m) :=
      hχU ⟨subset_tsupport χ (by change χ q ≠ 0; rw [hχq]; exact one_ne_zero), open_upper_subset hqu.2⟩
    change χ q * f (planeTransition e z w (C.centres n) (C.centres m) q) = _
    rw [hχq, one_mul]
    exact (coordinateValue_transition e μ C F rho δ hE n m ψ φ z w hcut hcut' hz hw x hqu.2 hqo
      (hc q hqu)).symm.trans hq.symm
  have H := pullback_jet_unique_of_value e z w (C.centres n) (C.centres m) hz hw hχ hχc hχU A
    (hU.inter isOpen_upper) inter_subset_right i j
    ((coordinateJet_weak e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x i j).restrict
      inter_subset_right) he
  have hup : ∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  constructor
  · filter_upwards [ae_restrict_of_ae H.1, hup] with q hq hqu hqU
    exact hq ⟨hqU, hqu⟩
  · filter_upwards [ae_restrict_of_ae H.2, hup] with q hq hqu hqU
    exact hq ⟨hqU, hqu⟩


include hK hL hKT hLT hψ hφ hrho hpos hcut hcut' hz hw in
/-- At a physical overlap point where both geometric cutoffs equal one
nearby, one auxiliary cutoff and one open neighborhood work for every
completed geometric element. All transformed derivative readings are derived. -/
theorem coordinateJet_transition_near_boundary {t : ℝ}
    (ht : t ∈ FullChartBoundaryTransition.overlap e z (C.centres n) (C.centres m))
    (hψone : ψ =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e z)).symm (boundaryPoint t))] 1)
    (hφone : φ =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e w)).symm
      (planeTransition e z w (C.centres n) (C.centres m) (boundaryPoint t)))] 1) :
    ∃ χ : CoordinatePlane → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      χ =ᶠ[𝓝 (boundaryPoint t)] 1 ∧
      tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z (C.centres n) (C.centres m) ∧
      ∃ U : Set CoordinatePlane, IsOpen U ∧ boundaryPoint t ∈ U ∧
        ∀ x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
          (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
          let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
          let J' := coordinateJet e μ C F rho δ hE hrho hpos m hL hLT φ hφ w x
          let f := coordinateValue e μ C F rho δ hE m (K := L) φ w x
          (∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ U →
            localizedPullback e z w (C.centres n) (C.centres m) χ f q =
              coordinateValue e μ C F rho δ hE n (K := K) ψ z x q) ∧
          ∀ i j : Fin 2,
            (∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ U →
              firstPullback e z w (C.centres n) (C.centres m) χ f (fun k ↦ J'.2.1 k) i q = J.2.1 i q) ∧
            (∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ U →
              secondPullback e z w (C.centres n) (C.centres m) χ f
                (fun k ↦ J'.2.1 k) (fun k l ↦ J'.2.2 k l) i j q = J.2.2 i j q) := by
  obtain ⟨χ, hχ, hχc, hχone, hχU⟩ := exists_overlap_cutoff e z (C.centres n) (C.centres m) hz ht
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let S := affine (coordinateFrame e) (-coordinateFrame e w)
  let τ := planeTransition e z w (C.centres n) (C.centres m)
  have hq0 := (boundary_mem_planeOverlap_iff e z (C.centres n) (C.centres m) t).mpr ht
  have hτ : ContinuousWithinAt (fun q ↦ S.symm (τ q)) upperHalfPlane (boundaryPoint t) :=
    S.symm.continuous.continuousAt.comp_continuousWithinAt
      (contDiffWithinAt_planeTransition e z w (C.centres n) (C.centres m) hz hq0).continuousWithinAt
  have hφq : ∀ᶠ q in 𝓝[upperHalfPlane] (boundaryPoint t), φ (S.symm (τ q)) = 1 := by
    simpa only [Filter.EventuallyEq, Function.comp_def, Pi.one_apply] using hφone.comp_tendsto hτ.tendsto
  have hψq : ∀ᶠ q in 𝓝 (boundaryPoint t), ψ (T.symm q) = 1 := by
    simpa only [Filter.EventuallyEq, Function.comp_def, Pi.one_apply] using
      hψone.comp_tendsto (T.symm.continuous.tendsto (boundaryPoint t))
  have hall : ∀ᶠ q in 𝓝 (boundaryPoint t), q ∈ upperHalfPlane →
      χ q = 1 ∧ ψ (T.symm q) = 1 ∧ φ (S.symm (τ q)) = 1 := by
    filter_upwards [hχone, hψq, eventually_nhdsWithin_iff.mp hφq] with q hχq hψq hφq hqu
    exact ⟨hχq, hψq, hφq hqu⟩
  obtain ⟨U, hUall, hU, htU⟩ := eventually_nhds_iff.mp hall
  refine ⟨χ, hχ, hχc, hχone, hχU, U, hU, htU, ?_⟩
  intro x
  dsimp only
  refine ⟨?_, ?_⟩
  · have hup : ∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ openUpperHalfPlane := by
      rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
      exact ae_restrict_mem measurableSet_openUpperHalfPlane
    filter_upwards [hup] with q hq hqU
    have hcutq := hUall q hqU (open_upper_subset hq)
    have hqo : q ∈ planeOverlap e z (C.centres n) (C.centres m) :=
      hχU ⟨subset_tsupport χ (by change χ q ≠ 0; rw [hcutq.1]; exact one_ne_zero), open_upper_subset hq⟩
    rw [localizedPullback, hcutq.1, one_mul]
    exact (coordinateValue_transition e μ C F rho δ hE n m ψ φ z w hcut hcut' hz hw x hq hqo
      (hcutq.2.1.trans hcutq.2.2.symm)).symm
  intro i j
  exact coordinateJet_transition_on e μ C F rho δ hE hrho hpos n m hK hL hKT hLT ψ φ hψ hφ z w
    hcut hcut' hz hw x (hχ.of_le (by norm_num)) hχc hχU hU
    (fun q hq ↦ (hUall q hq.1 (open_upper_subset hq.2)).1)
    (fun q hq ↦ (hUall q hq.1 (open_upper_subset hq.2)).2.1.trans
      (hUall q hq.1 (open_upper_subset hq.2)).2.2.symm) i j


include hK hL hKT hLT hψ hφ hrho hpos hcut hcut' hz hw in
/-- The constructed transformed weak jet has the actual geometric value
and covector traces of the target chart near the physical overlap point.
The common neighborhood is chosen before the completed input. -/
theorem coordinate_traces_eq_pullback_trace_near_boundary {t : ℝ}
    (ht : t ∈ FullChartBoundaryTransition.overlap e z (C.centres n) (C.centres m))
    (hψone : ψ =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e z)).symm (boundaryPoint t))] 1)
    (hφone : φ =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e w)).symm
      (planeTransition e z w (C.centres n) (C.centres m) (boundaryPoint t)))] 1) :
    ∃ (χ : CoordinatePlane → ℝ) (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
      (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z (C.centres n) (C.centres m)),
      χ =ᶠ[𝓝 (boundaryPoint t)] 1 ∧
      ∃ U : Set CoordinatePlane, IsOpen U ∧ boundaryPoint t ∈ U ∧
        ∀ x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
          (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
          let B := pullbackInteriorApprox e z w (C.centres n) (C.centres m) hz hw hχ hχc hχU
            (coordinateInteriorApprox e μ C F rho δ hE hrho hpos m hL hLT φ hφ w x hcut' hw)
          ∀ᵐ s ∂(volume : Measure ℝ), boundaryPoint s ∈ U →
            (FullChartBoundaryTraceOperator.coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z
              hcut hz x : ℝ → ℝ) s = HalfSpaceBoundaryLimits.valueTrace B s ∧
            ∀ i : Fin 2,
              (FullChartBoundaryTraceOperator.coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT
                ψ hψ z hcut hz i x : ℝ → ℝ) s = HalfSpaceBoundaryLimits.firstTrace B i s := by
  obtain ⟨χ, hχ, hχc, hχone, hχU, U, hU, htU, hall⟩ :=
    coordinateJet_transition_near_boundary e μ C F rho δ hE hrho hpos n m hK hL hKT hLT ψ φ hψ hφ z w
      hcut hcut' hz hw ht hψone hφone
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  refine ⟨χ, hχ2, hχc, hχU, hχone, U, hU, htU, ?_⟩
  intro x
  dsimp only
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
  let B := pullbackInteriorApprox e z w (C.centres n) (C.centres m) hz hw hχ2 hχc hχU
    (coordinateInteriorApprox e μ C F rho δ hE hrho hpos m hL hLT φ hφ w x hcut' hw)
  have hv := HalfSpaceTraceLocality.valueTrace_ae_eq_on B A hU (hall x).1 ((hall x).2 0 0).1
  have hd := fun i ↦ HalfSpaceTraceLocality.firstTrace_ae_eq_on B A i hU
    ((hall x).2 i 0).1 ((hall x).2 i 0).2
  filter_upwards [hv, ae_all_iff.mpr hd,
    FullChartBoundaryTraceOperator.coordinateTrace_coe_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz,
    ae_all_iff.mpr (fun i ↦ FullChartBoundaryTraceOperator.coordinateFirstTrace_coe_ae
      e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz i)] with s hv hd hvalue hfirst hs
  exact ⟨hvalue.trans (hv hs).symm, fun i ↦ (hfirst i).trans (hd i hs).symm⟩

/-- info: 'SteklovLean.FullChartGeometricPullback.inverseChart_planeTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverseChart_planeTransition

/-- info: 'SteklovLean.FullChartGeometricPullback.planeTransition_mem_open_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms planeTransition_mem_open_upper

/-- info: 'SteklovLean.FullChartGeometricPullback.coordinateValue_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValue_transition

/-- info: 'SteklovLean.FullChartGeometricPullback.coordinateJet_transition_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateJet_transition_on

/-- info: 'SteklovLean.FullChartGeometricPullback.coordinateJet_transition_near_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateJet_transition_near_boundary

/-- info: 'SteklovLean.FullChartGeometricPullback.coordinate_traces_eq_pullback_trace_near_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinate_traces_eq_pullback_trace_near_boundary

end SteklovLean.FullChartGeometricPullback
