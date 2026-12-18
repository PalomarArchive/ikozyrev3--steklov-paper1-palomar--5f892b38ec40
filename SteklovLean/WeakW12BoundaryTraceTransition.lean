module

public import SteklovLean.FullChartWeakFirstPullback
public import SteklovLean.WeakW12LocalBoundaryTrace
public import SteklovLean.FullChartGeometricPullback

@[expose] public section

/-! # Physical chart compatibility of the full weak W¹,² scalar trace
Both charts read the same original scalar. A geometric common neighborhood,
first-only pullback and weak locality prove equality of the existing traces.
No global density, second weak derivative or overlap identity is assumed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12BoundaryTraceTransition
open WeakW12Carrier WeakW12BoundaryCoordinates WeakW12LocalBoundaryTrace
open FullChartAffineWeakJet AffineHaarWeakTransport FullChartBoundaryPullbackApprox
open FullChartBoundaryTransition FullChartWeakFirstPullback
open FullChartGeometricPullback (inverseChart_planeTransition planeTransition_mem_open_upper)
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinApprox
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace HalfSpaceWeakFirstCalculus

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (c d : M) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target)
  (hLT : L ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) d).target)
  (ψ φ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) (z w : E)
  (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hcut' : tsupport φ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior L)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

include hcut hz in
/-- In the interior the compact indicator retains the literal localized scalar. -/
theorem coordinateValue_eq_on_upper
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
    {q : CoordinatePlane} (hq : q ∈ openUpperHalfPlane) :
    let y := (affine (coordinateFrame e) (-coordinateFrame e z)).symm q
    coordinateValue e μ c (K := K) ψ z u q = ψ y *
      (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1
        ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm y) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  have hq' : q ∈ T '' interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
    rw [coordinateFrame_image_model_interior e z (coordinate_zero_of_model_boundary e z hz)]
    exact hq
  have hy : T.symm q ∈ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
    obtain ⟨y, hy, rfl⟩ := hq'
    simpa using hy
  dsimp only [coordinateValue, Function.comp_apply]
  by_cases hqK : T.symm q ∈ K
  · exact indicator_of_mem hqK _
  · rw [indicator_of_notMem hqK]
    have hψq : ψ (T.symm q) = 0 := by
      by_contra hne
      exact hqK (interior_subset (hcut ⟨subset_tsupport ψ hne, hy⟩))
    exact (mul_eq_zero_of_left hψq _).symm

include hcut hcut' hz hw in
/-- The actual interior chart readings agree whenever their physical cutoffs agree. -/
theorem coordinateValue_transition
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ)
    {q : CoordinatePlane} (hq : q ∈ openUpperHalfPlane) (hqu : q ∈ planeOverlap e z c d)
    (hc : ψ ((affine (coordinateFrame e) (-coordinateFrame e z)).symm q) =
      φ ((affine (coordinateFrame e) (-coordinateFrame e w)).symm (planeTransition e z w c d q))) :
    coordinateValue e μ c (K := K) ψ z u q =
      coordinateValue e μ d (K := L) φ w u (planeTransition e z w c d q) := by
  rw [coordinateValue_eq_on_upper e μ c ψ z hcut hz u hq,
    coordinateValue_eq_on_upper e μ d φ w hcut' hw u
      (planeTransition_mem_open_upper e z w c d hz hw hq hqu)]
  rw [inverseChart_planeTransition e z w c d hqu, hc]

include hK hL hKT hLT hψ hφ hrho hpos hcut hcut' hz hw in
/-- One compact physical neighborhood is chosen before all full weak inputs.
The existing separated scalar traces there agree through the actual parameter
change. No compatibility or density premise is added. -/
theorem coordinate_trace_change_chart {t : ℝ} (ht : t ∈ overlap e z c d)
    (hψone : ψ =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e z)).symm (boundaryPoint t))] 1)
    (hφone : φ =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e w)).symm
      (planeTransition e z w c d (boundaryPoint t)))] 1) :
    ∃ P : Set ℝ, IsCompact P ∧ P ∈ 𝓝 t ∧ P ⊆ overlap e z c d ∧
      ∀ x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
        ∀ᵐ s ∂volume.restrict P,
          (separatedTrace e μ c hrho hpos hK hKT ψ hψ z hcut hz x : ℝ → ℝ) s =
            (separatedTrace e μ d hrho hpos hL hLT φ hφ w hcut' hw x : ℝ → ℝ)
              (transition e z w c d s) := by
  obtain ⟨χ, hχ, hχc, hχone, hχU⟩ := exists_overlap_cutoff e z c d hz ht
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let S := affine (coordinateFrame e) (-coordinateFrame e w)
  let τ := planeTransition e z w c d
  have hq0 := (boundary_mem_planeOverlap_iff e z c d t).mpr ht
  have hτ : ContinuousWithinAt (fun q ↦ S.symm (τ q)) upperHalfPlane (boundaryPoint t) :=
    S.symm.continuous.continuousAt.comp_continuousWithinAt
      (contDiffWithinAt_planeTransition e z w c d hz hq0).continuousWithinAt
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
  let W : Set ℝ := boundaryPoint ⁻¹' U ∩ overlap e z c d
  have hW : IsOpen W := (hU.preimage HalfSpaceWeakTraceOperator.continuous_boundaryPoint).inter
    (isOpen_overlap e z c d hz)
  obtain ⟨P, hP, htP, hPW⟩ := exists_compact_between (isCompact_singleton (x := t)) hW
    (singleton_subset_iff.mpr (show t ∈ W from ⟨htU, ht⟩))
  have hPO : P ⊆ overlap e z c d := fun s hs ↦ (hPW hs).2
  refine ⟨P, hP, mem_interior_iff_mem_nhds.mp (htP (mem_singleton t)), hPO, ?_⟩
  intro x
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  let A := coordinateApprox e μ c hrho hpos hK hKT ψ hψ z hcut hz u
  let B := coordinateApprox e μ d hrho hpos hL hLT φ hφ w hcut' hw u
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  let Q := pullbackApprox e z w c d hz hw hχ2 hχc hχU B
  have hscalar : ∀ᵐ q ∂volume, q ∈ U ∩ openUpperHalfPlane →
      coordinateValue e μ c (K := K) ψ z u q = localizedPullback e z w c d χ
        (coordinateValue e μ d (K := L) φ w u) q := by
    apply Eventually.of_forall
    intro q hq
    have hcutq := hUall q hq.1 (open_upper_subset hq.2)
    have hqo : q ∈ planeOverlap e z c d :=
      hχU ⟨subset_tsupport χ (by change χ q ≠ 0; rw [hcutq.1]; exact one_ne_zero), open_upper_subset hq.2⟩
    rw [localizedPullback, hcutq.1, one_mul]
    exact coordinateValue_transition e μ c d ψ φ z w hcut hcut' hz hw u hq.2 hqo
      (hcutq.2.1.trans hcutq.2.2.symm)
  have hlocal := trace_locality_of_value A Q hU hscalar
  have hpull := trace_pullback_ae_on e z w c d hz hw hχ2 hχc hχU hP hPO B
  simp only [separatedTrace_mk, coordinateTrace_eq]
  filter_upwards [ae_restrict_of_ae hlocal, hpull, ae_restrict_mem hP.measurableSet] with s hs hps hsP
  have hsU : boundaryPoint s ∈ U := (hPW hsP).1
  have hχs : χ (boundaryPoint s) = 1 := (hUall _ hsU (by change (0 : ℝ) ≤ 0; exact le_rfl)).1
  exact (hs hsU).trans (hps.trans (by rw [hχs, one_mul]))

end SteklovLean.WeakW12BoundaryTraceTransition

/-- info: 'SteklovLean.WeakW12BoundaryTraceTransition.coordinateValue_eq_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryTraceTransition.coordinateValue_eq_on_upper

/-- info: 'SteklovLean.WeakW12BoundaryTraceTransition.coordinateValue_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryTraceTransition.coordinateValue_transition

/-- info: 'SteklovLean.WeakW12BoundaryTraceTransition.coordinate_trace_change_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12BoundaryTraceTransition.coordinate_trace_change_chart
