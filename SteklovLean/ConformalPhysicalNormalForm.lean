module

public import SteklovLean.ConformalNormalBilinearForm

@[expose] public section

/-! The original physical boundary geometry produces a genuine smooth
normal chart with a positive smooth angular coefficient and full bilinear
metric identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalPhysicalNormalForm
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalPhysicalNormalCoordinates ConformalAngularMetric ConformalRegionMetricReading
open ConformalFermiMixedVariation ConformalNormalBilinearForm
open ConformalReflectedInitialNormal ConformalSmoothBoundaryInitialData FullChartBoundaryParameter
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






/-- Full local normal form constructed from the original boundary metric. -/
theorem exists_physical_normal_form
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ (ε : ℝ) (A B C : Plane → ℝ) (U : Set Plane) (hU : IsOpen U)
      (hne : U.Nonempty) (h0 : ((0, 0) : Plane) ∈ U),
      0 < ε ∧
      EqOn A (entry I b c z 0 0) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn B (fun p => -entry I b c z 0 1 p) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn C (entry I b c z 1 1) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      (letI : ChartedSpace Plane U := regionChartedSpace U hU hne
       letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
       ∃ (g : ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p))
         (W : Set Plane) (β : Plane → Plane × Plane) (φ : OpenPartialHomeomorph Plane Plane)
         (r : ℝ),
         (∀ p : U, g.inner p = tensor A B C p.1) ∧
         IsOpen W ∧ (0, 0) ∈ W ∧ ContDiffOn ℝ ∞ β W ∧
         (∀ θ : ℝ, (0, θ) ∈ W → β (0, θ) = initialPhase e z c θ) ∧
         (∀ p ∈ W, (β p).1 ∈ U ∧ HasDerivAt (fun s => β (s, p.2))
           ((β p).2, -(regionConnection U hU hne g ⟨(0, 0), h0⟩
             (β p).1 (β p).2 (β p).2)) p.1) ∧
         (φ : Plane → Plane) = (fun p => (β p).1) ∧
         (0, 0) ∈ φ.source ∧ φ.source ⊆ W ∧
         ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
         0 < r ∧ r < ε ∧ (Icc (-r) r ×ˢ Icc (-r) r ⊆ φ.source) ∧
         (Icc (-r) r ⊆ parameterDomain e z c) ∧
         ∃ a : Plane → ℝ, ContDiffOn ℝ ∞ a φ.source ∧
           (∀ p ∈ φ.source, 0 < a p) ∧
           ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, ∀ v w : Plane,
             tensor A B C (φ p) (fderiv ℝ φ p v) (fderiv ℝ φ p w) =
               v.1 * w.1 + a p * v.2 * w.2) := by
  obtain ⟨ε, A, B, C, U, hU, hne, h0, hε, hA, hB, hC, hg⟩ :=
    exists_physical_normal_coordinates e z c hz hboundary
  refine ⟨ε, A, B, C, U, hU, hne, h0, hε, hA, hB, hC, ?_⟩
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  obtain ⟨g, W, β, φ, r, hmetric, hW, h0W, hβ, hinit, hode, hφ, hφ0,
    hsub, hf, hi, hr, hrε, hrect, hparam, hcoeff⟩ := hg
  have hmap : MapsTo φ φ.source U := by
    intro p hp
    rw [hφ]
    exact (hode p (hsub hp)).1
  let a := angularCoeff U hU hne g ⟨(0, 0), h0⟩ φ
  have ha : ContDiffOn ℝ ∞ a φ.source := angularCoeff_smooth U hU hne g _ φ hf hmap
  have hapos : ∀ p ∈ φ.source, 0 < a p :=
    fun p hp => angularCoeff_pos U hU hne g _ φ hf hi hmap hp
  refine ⟨g, W, β, φ, r, hmetric, hW, h0W, hβ, hinit, hode, hφ, hφ0,
    hsub, hf, hi, hr, hrε, hrect, hparam, a, ha, hapos, ?_⟩
  intro p hp v w
  have hpφ : p ∈ φ.source := hrect ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have he : a p = tensor A B C (φ p) (fderiv ℝ φ p (0, 1)) (fderiv ℝ φ p (0, 1)) := by
    dsimp only [a, angularCoeff]
    rw [regionTensor_apply U hU hne g ⟨(0, 0), h0⟩ ⟨φ p, hmap hpφ⟩, hmetric]
    rfl
  have hrr : tensor A B C (φ p) (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (1, 0)) = 1 := by
    simpa only [hφ, normalField, Prod.eta] using (hcoeff p.1 hp.1 p.2 hp.2).1
  have hrt : tensor A B C (φ p) (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1)) = 0 := by
    simpa only [hφ, normalField, angularField, Prod.eta] using (hcoeff p.1 hp.1 p.2 hp.2).2
  rw [he]
  exact bilinear_normal_form (tensor A B C (φ p)) (fderiv ℝ φ p)
    (tensor_symm A B C (φ p)) hrr hrt v w

end SteklovLean.ConformalPhysicalNormalForm

/-- info: 'SteklovLean.ConformalPhysicalNormalForm.exists_physical_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNormalForm.exists_physical_normal_form
