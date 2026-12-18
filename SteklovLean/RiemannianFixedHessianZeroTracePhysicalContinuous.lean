module

public import SteklovLean.FixedHessianZeroTraceContinuous
public import SteklovLean.FullChartHaarNormalization
public import SteklovLean.HalfSpaceEnergyLift
public import SteklovLean.FullChartBoundaryTransition
public import SteklovLean.BoundaryWeakUniqueness

@[expose] public section

/-!
# Returning a local zero-trace representative to the physical manifold

The coordinate-plane continuous representative of a fixed-Hessian packet is
transported through the genuine centered boundary chart.  Canonical Haar
normalization and the Riemannian chart null-set theorem transfer its local
almost-everywhere equality to physical Riemannian area.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianFixedHessianZeroTracePhysicalContinuous

open AffineHaarWeakTransport FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) := halfSpaceBasis e

variable [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]

/-- A local fixed-Hessian zero-trace coordinate packet returns as a
continuous physical representative on an open neighborhood of the represented
boundary point.  It represents the original scalar for Riemannian area and
vanishes literally at every physical boundary point in that neighborhood. -/
theorem exists_local_physical_continuous_zero_boundary
    {f : M → ℝ} (c : M) (z : E)
    (hz : z ∈ frontier (range (I e)))
    (hzT : z ∈ (extChartAt (I e) c).target)
    {J : Fin 2 → CoordinatePlane → ℝ} {s : ℝ}
    (hs : 0 < s)
    (hH2 : OriginalCenteredFixedHessian.OnBall
      (fun x ↦ f ((extChartAt (I e) c).symm
        ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x)))
      J ((affine (coordinateFrame e) (-coordinateFrame e z)) z) s)
    (htrace : OriginalRobinFixedH2Regularity.FirstTraceOn
      (fun x ↦ f ((extChartAt (I e) c).symm
        ((affine (coordinateFrame e) (-coordinateFrame e z)).symm x)))
      (fun _ ↦ 0) ((affine (coordinateFrame e) (-coordinateFrame e z)) z) s) :
    ∃ (V : Set M) (g : M → ℝ),
      IsOpen V ∧ (extChartAt (I e) c).symm z ∈ V ∧
      ContinuousOn g V ∧
      f =ᵐ[(Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)).restrict V] g ∧
      ∀ p ∈ (I e).boundary M, p ∈ V → g p = 0 := by
  classical
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let v : CoordinatePlane → ℝ := fun x ↦
    f ((extChartAt (I e) c).symm (T.symm x))
  obtain ⟨U, w, hU, hzU, hw, hlocal, hwzero⟩ :=
    FixedHessianZeroTraceContinuous.exists_local_continuous_zero_boundary
      hs hH2 htrace
  let V : Set M := (extChartAt (I e) c).source ∩
    (extChartAt (I e) c) ⁻¹' (T ⁻¹' U)
  let g : M → ℝ := fun p ↦ w (T (extChartAt (I e) c p))
  have hV : IsOpen V :=
    (continuousOn_extChartAt c).isOpen_inter_preimage
      (isOpen_extChartAt_source c) (hU.preimage T.continuous)
  have hpV : (extChartAt (I e) c).symm z ∈ V := by
    have hpS := (extChartAt (I e) c).map_target hzT
    refine ⟨hpS, ?_⟩
    change T (extChartAt (I e) c ((extChartAt (I e) c).symm z)) ∈ U
    rw [(extChartAt (I e) c).right_inv hzT]
    exact hzU
  have hg : ContinuousOn g V := by
    apply hw.comp_continuousOn
    exact T.continuous.comp_continuousOn
      ((continuousOn_extChartAt c).mono inter_subset_left)
  have hcentered :=
    (FullChartHaarNormalization.measurePreserving_affine_basisHaar e z).quasiMeasurePreserving.ae
      hlocal
  have hchart : ∀ᵐ y ∂(b e).addHaar,
      y ∈ (extChartAt (I e) c).target →
        ((extChartAt (I e) c).symm y ∈ V →
          f ((extChartAt (I e) c).symm y) =
            g ((extChartAt (I e) c).symm y)) := by
    filter_upwards [hcentered] with y hy hyT hyV
    have hyU : T y ∈ U := by
      have := hyV.2
      change T (extChartAt (I e) c ((extChartAt (I e) c).symm y)) ∈ U at this
      rwa [(extChartAt (I e) c).right_inv hyT] at this
    have hyUpper : T y ∈ upperHalfPlane :=
      HalfSpaceEnergyLift.center_mem_upper e z hz
        (extChartAt_target_subset_range c hyT)
    have heq := hy ⟨hyU, hyUpper⟩
    change f ((extChartAt (I e) c).symm y) =
      w (T (extChartAt (I e) c ((extChartAt (I e) c).symm y)))
    rw [(extChartAt (I e) c).right_inv hyT]
    simpa only [v, T, Homeomorph.symm_apply_apply] using heq.symm
  have hsource := BoundaryWeakUniqueness.ae_weighted_source_of_ae_chart
    (I e) (b e).addHaar (b e) c (fun _ : M ↦ (1 : ℝ≥0∞))
      (P := fun p ↦ p ∈ V → f p = g p) hchart
  have hsource' : ∀ᵐ p ∂(Pointwise.riemannianMeasure
      (I e) (b e).addHaar (b e)).restrict (extChartAt (I e) c).source,
      p ∈ V → f p = g p := by
    rw [show (fun _ : M ↦ (1 : ℝ≥0∞)) = 1 by rfl, withDensity_one] at hsource
    exact hsource
  have hae : f =ᵐ[(Pointwise.riemannianMeasure
      (I e) (b e).addHaar (b e)).restrict V] g := by
    have hVsub : V ⊆ (extChartAt (I e) c).source := fun _ hp ↦ hp.1
    have hrest := ae_restrict_of_ae_restrict_of_subset hVsub hsource'
    filter_upwards [hrest, ae_restrict_mem hV.measurableSet] with p hp hpV'
    exact hp hpV'
  refine ⟨V, g, hV, hpV, hg, hae, ?_⟩
  intro p hpB hpV'
  have hpSource : p ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using hpV'.1
  have hpFrontier : extChartAt (I e) c p ∈ frontier (range (I e)) :=
    FullChartBoundaryTransition.coordinates_mem_model_boundary
      (c := c) (p := p) e hpSource hpB
  change w (T (extChartAt (I e) c p)) = 0
  rw [HalfSpaceEnergyLift.center_boundary e z hz hpFrontier]
  exact hwzero _ (by simp [boundaryPoint])

end SteklovLean.RiemannianFixedHessianZeroTracePhysicalContinuous

/-- info: 'SteklovLean.RiemannianFixedHessianZeroTracePhysicalContinuous.exists_local_physical_continuous_zero_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedHessianZeroTracePhysicalContinuous.exists_local_physical_continuous_zero_boundary
