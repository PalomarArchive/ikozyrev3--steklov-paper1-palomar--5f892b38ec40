module

public import SteklovLean.ConformalNormalGeodesicVariation
public import SteklovLean.ConformalRegionMetricReading

@[expose] public section

/-! Unit speed of the source-normal variation, derived from original
coefficient agreement and intrinsic conservation, not imposed on the flow. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalVariationUnitSpeed
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalSmoothBoundaryInitialData FullChartBoundaryParameter ConformalRegionMetricReading
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e



variable (z : E) (c : M)



/-- On any connected open time slice of the constructed variation, source
coefficient agreement at its seam forces unit speed throughout the slice. -/
theorem unit_speed (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p))
    (A B C : Plane → ℝ)
    (hmetric : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
       letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
       ∀ q : U, g.inner q = tensor A B C q.1)
    (centre : U) {W : Set Plane} {β : Plane → Plane × Plane}
    (hinit : ∀ θ : ℝ, (0, θ) ∈ W → β (0, θ) = initialPhase e z c θ)
    (hode : ∀ p ∈ W, (β p).1 ∈ U ∧ HasDerivAt (fun s => β (s, p.2))
      ((β p).2, -(regionConnection U hU hne g centre (β p).1 (β p).2 (β p).2)) p.1)
    {θ : ℝ} (hθ : θ ∈ parameterDomain e z c)
    (hA : A (0, θ) = entry I b c z 0 0 (0, θ))
    (hB : B (0, θ) = -entry I b c z 0 1 (0, θ))
    (hC : C (0, θ) = entry I b c z 1 1 (0, θ))
    {S : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S) (h0 : 0 ∈ S)
    (hline : ∀ s ∈ S, ((s, θ) : Plane) ∈ W) {s : ℝ} (hs : s ∈ S) :
    tensor A B C (β (s, θ)).1 (β (s, θ)).2 (β (s, θ)).2 = 1 := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  have hr : ∀ t ∈ S, (β (t, θ)).1 ∈ U := fun t ht => (hode _ (hline t ht)).1
  have hγ : ∀ t ∈ S, HasDerivAt (fun u => (β (u, θ)).1) (β (t, θ)).2 t :=
    fun t ht => (hode _ (hline t ht)).2.fst
  have hV : ∀ t ∈ S, HasDerivAt (fun u => (β (u, θ)).2)
      (-(regionConnection U hU hne g centre (β (t, θ)).1 (β (t, θ)).2 (β (t, θ)).2)) t :=
    fun t ht => (hode _ (hline t ht)).2.snd
  have hspeed := region_speed_eq_initial U hU hne g centre hS hc hr hγ hV hs h0
  have he : tensor A B C (β (s, θ)).1 (β (s, θ)).2 (β (s, θ)).2 =
      tensor A B C (β (0, θ)).1 (β (0, θ)).2 (β (0, θ)).2 := by
    simpa only [hmetric, TangentSpace] using hspeed
  rw [he, hinit θ (hline 0 h0)]
  have ht : reflectedPoint b z (0, θ) ∈ (extChartAt I c).target := by
    simpa only [parameterDomain, mem_preimage, reflectedPoint, zero_smul, sub_zero, linePoint] using hθ
  have hi := (ConformalExtendedNormalMetric.normal_metric_identities I b c z (0, θ)
    A B C ht hA hB hC).1
  simpa only [initialPhase, seamNormal, physicalPoint, linePoint, reflectedPoint,
    zero_smul, sub_zero] using hi

/-- The radial coordinate vector of a differentiable phase variation is its
actual velocity, by uniqueness of the derivative of the time slice. -/
theorem radial_vector_eq_velocity {β : Plane → Plane × Plane} {s θ : ℝ}
    (hβ : DifferentiableAt ℝ β (s, θ))
    (htime : HasDerivAt (fun u => (β (u, θ)).1) (β (s, θ)).2 s) :
    fderiv ℝ (fun p => (β p).1) (s, θ) (1, 0) = (β (s, θ)).2 := by
  have hd := hβ.fst.hasFDerivAt.comp_hasDerivAt
    (f := fun u : ℝ => ((u, θ) : Plane)) s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s θ))
  exact hd.unique htime

end SteklovLean.ConformalNormalVariationUnitSpeed

/-- info: 'SteklovLean.ConformalNormalVariationUnitSpeed.unit_speed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalVariationUnitSpeed.unit_speed

/-- info: 'SteklovLean.ConformalNormalVariationUnitSpeed.radial_vector_eq_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalVariationUnitSpeed.radial_vector_eq_velocity
