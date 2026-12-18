module

public import SteklovLean.ConformalNormalVariationFields

@[expose] public section

/-! Gauss orthogonality for the source-normal geodesic variation in the
actual continued metric. Initial metric identities are derived from source
coefficient agreement, not supplied as hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalGauss
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalSmoothBoundaryInitialData FullChartBoundaryParameter ConformalRegionMetricReading
open ConformalNormalVariationFields ConformalFermiMixedVariation ClosableManifold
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




/-- The mixed metric coefficient vanishes on a valid normal rectangle. -/
theorem gauss_orthogonality (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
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

    (hW : IsOpen W) (hβ : ContDiffOn ℝ ∞ β W)
    {S J : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S) (hJ : IsOpen J)
    (h0 : 0 ∈ S) (hrect : S ×ˢ J ⊆ W)
    (hparam : J ⊆ parameterDomain e z c)
    (hA : ∀ θ ∈ J, A (0, θ) = entry I b c z 0 0 (0, θ))
    (hB : ∀ θ ∈ J, B (0, θ) = -entry I b c z 0 1 (0, θ))
    (hC : ∀ θ ∈ J, C (0, θ) = entry I b c z 1 1 (0, θ))
    {s θ : ℝ} (hs : s ∈ S) (hθ : θ ∈ J) :
    tensor A B C (β (s, θ)).1
      (normalField (fun p => (β p).1) s θ)
      (angularField (fun p => (β p).1) s θ) = 0 := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  letI : RiemannianBundle (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane (fun x : U => TangentSpace 𝓘(ℝ, Plane) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hread (x : Plane) (hx : x ∈ U) (v w : Plane) :
      RiemannianCoordinateMetricTensor.tensor 𝓘(ℝ, Plane) (Module.Basis.finTwoProd ℝ)
        centre x v w = tensor A B C x v w := by
    change regionTensor U hU hne g centre x v w = _
    rw [regionTensor_apply U hU hne g centre ⟨x, hx⟩, hmetric]
    rfl
  have hn (η : ℝ) (hη : η ∈ J) :
      normalField (fun p => (β p).1) 0 η = seamNormal e z c η := by
    rw [normalField_eq_velocity (p := (0, η)) hW hβ (hrect ⟨h0, hη⟩)
      (hode _ (hrect ⟨h0, hη⟩)).2.fst, hinit η (hrect ⟨h0, hη⟩)]
    rfl
  have hpos (η : ℝ) (hη : η ∈ J) : (β (0, η)).1 = (0, η) := by
    rw [hinit η (hrect ⟨h0, hη⟩)]
    rfl
  have hi (η : ℝ) (hη : η ∈ J) :
      tensor A B C (0, η) (seamNormal e z c η) (seamNormal e z c η) = 1 ∧
      tensor A B C (0, η) (seamNormal e z c η) (0, 1) = 0 := by
    have ht : reflectedPoint b z (0, η) ∈ (extChartAt I c).target := by
      simpa only [parameterDomain, mem_preimage, reflectedPoint, zero_smul,
        sub_zero, linePoint] using hparam hη
    have hh := ConformalExtendedNormalMetric.normal_metric_identities I b c z (0, η)
      A B C ht (hA η hη) (hB η hη) (hC η hη)
    simpa only [seamNormal, physicalPoint, linePoint, reflectedPoint, zero_smul, sub_zero]
      using And.intro hh.1 (hh.2 1)
  have hunit : ∀ η ∈ J,
      RiemannianCoordinateMetricTensor.tensor 𝓘(ℝ, Plane) (Module.Basis.finTwoProd ℝ)
        centre (β (0, η)).1 (normalField (fun p => (β p).1) 0 η)
          (normalField (fun p => (β p).1) 0 η) = 1 := by
    intro η hη
    rw [hread _ (hode _ (hrect ⟨h0, hη⟩)).1, hn η hη, hpos η hη]
    exact (hi η hη).1
  have ha : angularField (fun p => (β p).1) 0 θ = (0, 1) := by
    apply angularField_at_seam hW hβ.fst _ (hrect ⟨h0, hθ⟩)
    intro η hη
    rw [hinit η hη]
    rfl
  have horth : RiemannianCoordinateMetricTensor.tensor 𝓘(ℝ, Plane)
      (Module.Basis.finTwoProd ℝ) centre (β (0, θ)).1
      (normalField (fun p => (β p).1) 0 θ) (angularField (fun p => (β p).1) 0 θ) = 0 := by
    rw [hread _ (hode _ (hrect ⟨h0, hθ⟩)).1, hn θ hθ, ha, hpos θ hθ]
    exact (hi θ hθ).2
  have hh := RiemannianCoordinateMetricTensor.source_gauss_of_contDiffAt
    𝓘(ℝ, Plane) (Module.Basis.finTwoProd ℝ) centre hS hc hJ
    (fun t ht η hη => ((hβ.contDiffAt (hW.mem_nhds (hrect ⟨ht, hη⟩))).fst).of_le (by simp))
    (fun t ht η hη => by
      rw [region_chartU U hU hne centre]
      exact (hode _ (hrect ⟨ht, hη⟩)).1)
    (fun t ht η hη => normalField_geodesic (p := (t, η)) (regionConnection U hU hne g centre)
      hW hβ (fun p hp => (hode p hp).2) (hrect ⟨ht, hη⟩))
    h0 hs hθ hunit horth
  rw [hread _ (hode _ (hrect ⟨hs, hθ⟩)).1] at hh
  exact hh

/-- Both normal-coordinate metric identities, derived from source data. -/
theorem normal_metric_coefficients (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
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

    (hW : IsOpen W) (hβ : ContDiffOn ℝ ∞ β W)
    {S J : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S) (hJ : IsOpen J)
    (h0 : 0 ∈ S) (hrect : S ×ˢ J ⊆ W)
    (hparam : J ⊆ parameterDomain e z c)
    (hA : ∀ θ ∈ J, A (0, θ) = entry I b c z 0 0 (0, θ))
    (hB : ∀ θ ∈ J, B (0, θ) = -entry I b c z 0 1 (0, θ))
    (hC : ∀ θ ∈ J, C (0, θ) = entry I b c z 1 1 (0, θ))
    {s θ : ℝ} (hs : s ∈ S) (hθ : θ ∈ J) :
    tensor A B C (β (s, θ)).1
      (normalField (fun p => (β p).1) s θ)
      (normalField (fun p => (β p).1) s θ) = 1 ∧
    tensor A B C (β (s, θ)).1
      (normalField (fun p => (β p).1) s θ)
      (angularField (fun p => (β p).1) s θ) = 0 := by
  constructor
  · rw [normalField_eq_velocity (p := (s, θ)) hW hβ (hrect ⟨hs, hθ⟩)
      (hode _ (hrect ⟨hs, hθ⟩)).2.fst]
    exact ConformalNormalVariationUnitSpeed.unit_speed e z c U hU hne g A B C hmetric
      centre hinit hode (hparam hθ) (hA θ hθ) (hB θ hθ) (hC θ hθ)
      hS hc h0 (fun t ht => hrect ⟨ht, hθ⟩) hs
  · exact gauss_orthogonality e z c U hU hne g A B C hmetric centre hinit hode
      hW hβ hS hc hJ h0 hrect hparam hA hB hC hs hθ

end SteklovLean.ConformalNormalGauss

/-- info: 'SteklovLean.ConformalNormalGauss.gauss_orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalGauss.gauss_orthogonality

/-- info: 'SteklovLean.ConformalNormalGauss.normal_metric_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalGauss.normal_metric_coefficients
