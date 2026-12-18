module

public import SteklovLean.ConformalSourceFermiWitness
public import SteklovLean.ConformalOriginalNormalDerivative
public import SteklovLean.ConformalOriginalNormalInverse

@[expose] public section

/-! Local one-sided Fermi form on the ORIGINAL manifold, including the
actual within-domain manifold derivative at the boundary seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalSourceFermiForm
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor
open ConformalPhysicalNormalForm ConformalPhysicalOldSide
open ConformalOriginalNormalMap ConformalOriginalNormalDerivative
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







/-- Source-only existence of a smooth injective one-sided normal map with
its actual original-metric pullback, including the boundary itself. -/
theorem exists_source_fermi_coordinates
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ (r : ℝ) (a : Plane → ℝ) (F : Plane → M) (G : M → Plane),
      0 < r ∧ ContDiffOn ℝ ∞ a (Ioo (-r) r ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, 0 < a p) ∧
      ContMDiffOn 𝓘(ℝ, Plane) I ∞ F (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∧
      InjOn F (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∧
      (∀ θ ∈ Ioo (-r) r, F (0, θ) = physicalPoint e z c θ) ∧
      (∀ p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r, F p ∈ (chartAt (EuclideanHalfSpace 2) c).source) ∧
      F '' (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∈ 𝓝 ((extChartAt I c).symm z) ∧
      ContMDiffOn I 𝓘(ℝ, Plane) ∞ G (F '' (Ioc (-r) 0 ×ˢ Ioo (-r) r)) ∧
      (∀ p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r, G (F p) = p) ∧
      (∀ q ∈ F '' (Ioc (-r) 0 ×ˢ Ioo (-r) r), F (G q) = q) ∧
      ∀ p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r, ∀ v w : Plane,
        inner ℝ (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-r) 0 ×ˢ Ioo (-r) r) p v)
          (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-r) 0 ×ˢ Ioo (-r) r) p w) =
          v.1*w.1 + a p*v.2*w.2 := by
  obtain ⟨ε, A, B, C, U, hU, hne, h0, hε, hA, hB, hC, hg⟩ :=
    exists_physical_normal_form e z c hz hboundary
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  obtain ⟨g, W, β, φ, R, hmetric, hW, h0W, hβ, hinit, hode, hφ, hφ0,
    hsub, hf, hi, hR, hRε, hrect, hparam, a, ha, hapos, hform⟩ := hg
  obtain ⟨r, F, G, _, hcoords⟩ := ConformalSourceFermiWitness.from_normal_form
    e z c hz hboundary ε A B C hε hA hB hC W β φ R a h0W hβ hinit
    (fun p hp => (hode p hp).2.fst) hφ hφ0 hsub hf hi hR ha hapos hform
  exact ⟨r, a, F, G, hcoords⟩

/-- Neighborhood and metric-form consequence of the full two-sided coordinate package. -/
theorem exists_source_fermi_neighborhood
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ (r : ℝ) (a : Plane → ℝ) (F : Plane → M),
      0 < r ∧ ContDiffOn ℝ ∞ a (Ioo (-r) r ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, 0 < a p) ∧
      ContMDiffOn 𝓘(ℝ, Plane) I ∞ F (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∧
      InjOn F (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∧
      (∀ θ ∈ Ioo (-r) r, F (0, θ) = physicalPoint e z c θ) ∧
      (∀ p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r, F p ∈ (chartAt (EuclideanHalfSpace 2) c).source) ∧
      F '' (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∈ 𝓝 ((extChartAt I c).symm z) ∧
      ∀ p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r, ∀ v w : Plane,
        inner ℝ (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-r) 0 ×ˢ Ioo (-r) r) p v)
          (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-r) 0 ×ˢ Ioo (-r) r) p w) =
          v.1*w.1 + a p*v.2*w.2 := by
  obtain ⟨r, a, F, G, hr, ha, hpos, hsm, hinj, hseam, hchart, hcover,
    hG, hleft, hright, hmetric⟩ := exists_source_fermi_coordinates e z c hz hboundary
  exact ⟨r, a, F, hr, ha, hpos, hsm, hinj, hseam, hchart, hcover, hmetric⟩

/-- Compatibility endpoint retaining the earlier metric-form statement. -/
theorem exists_source_fermi_form
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ (r : ℝ) (a : Plane → ℝ) (F : Plane → M),
      0 < r ∧ ContDiffOn ℝ ∞ a (Ioo (-r) r ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, 0 < a p) ∧
      ContMDiffOn 𝓘(ℝ, Plane) I ∞ F (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∧
      InjOn F (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∧
      (∀ θ ∈ Ioo (-r) r, F (0, θ) = physicalPoint e z c θ) ∧
      (∀ p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r, F p ∈ (chartAt (EuclideanHalfSpace 2) c).source) ∧
      ∀ p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r, ∀ v w : Plane,
        inner ℝ (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-r) 0 ×ˢ Ioo (-r) r) p v)
          (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-r) 0 ×ˢ Ioo (-r) r) p w) =
          v.1*w.1 + a p*v.2*w.2 := by
  obtain ⟨r, a, F, hr, ha, hpos, hsm, hinj, hseam, hchart, _, hmetric⟩ :=
    exists_source_fermi_neighborhood e z c hz hboundary
  exact ⟨r, a, F, hr, ha, hpos, hsm, hinj, hseam, hchart, hmetric⟩

end SteklovLean.ConformalSourceFermiForm

/-- info: 'SteklovLean.ConformalSourceFermiForm.exists_source_fermi_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSourceFermiForm.exists_source_fermi_form

/-- info: 'SteklovLean.ConformalSourceFermiForm.exists_source_fermi_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSourceFermiForm.exists_source_fermi_neighborhood

/-- info: 'SteklovLean.ConformalSourceFermiForm.exists_source_fermi_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSourceFermiForm.exists_source_fermi_coordinates
