module

public import SteklovLean.DivergenceHarmonicConformalChart
public import SteklovLean.RiemannianSmoothFluxRegularity
public import SteklovLean.MinimalConformalInverseMetric

@[expose] public section

/-! Local conformal coordinates for an ACTUAL smooth Riemannian metric,
conditional only on a specified noncritical harmonic scalar. No immersion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Topology Matrix BigOperators
namespace SteklovLean.RiemannianHarmonicConformalChart
open RiemannianChartFlux RiemannianChartArea ClosableManifold
open DivergenceHarmonicConformalChart
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- The genuine area-weighted inverse of the original metric Gram matrix. -/
def coefficient (x : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  fluxMatrix I b c ((extChartAt I c).symm x)

/-- All regularity of the actual coefficient follows from the given metric. -/
theorem coefficient_smooth (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x ↦ coefficient I b c x i j) (chartU I c) :=
  (RiemannianSmoothFluxRegularity.contDiffOn_fluxCoeff_top I b c i j).mono
    (chartU_subset_target I c)

/-- The genuine metric supplies symmetry, ellipticity and det-one; these are
not extra PDE or matrix inputs to this construction. -/
theorem exists_normalized_chart {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hsub : U ⊆ chartU I c) (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U)
    (hdiv : ∀ x ∈ U, (∑ i, fderiv ℝ
      (DivergenceHarmonicConformalChart.flux b (coefficient I b c) u i) x (b i)) = 0)
    {z : E} (hz : z ∈ U) (hdu : (fun j ↦ fderiv ℝ u z (b j)) ≠ 0) :
    ∃ (v : E → ℝ) (e : OpenPartialHomeomorph E (ℝ × ℝ)),
      z ∈ e.source ∧ e.source ⊆ U ∧ (∀ x, e x = (u x,v x)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source,
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b
          (DivergenceHarmonicConformalChart.flux b (coefficient I b c) u) x) x ∧
        (∀ j : Fin 2, fderiv ℝ e x (b j) =
          (pairMatrix b u v x 0 j,pairMatrix b u v x 1 j)) ∧
        0 < (pairMatrix b u v x).det ∧
        (pairMatrix b u v x).det⁻¹ •
          (pairMatrix b u v x * coefficient I b c x * (pairMatrix b u v x).transpose) =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hp (x : E) (hx : x ∈ U) : (extChartAt I c).symm x ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target (chartU_subset_target I c (hsub hx))
  apply exists_smooth_chart b hU hconv (fun i j ↦ (coefficient_smooth I b c i j).mono hsub) hu
  · intro x hx
    exact fluxCoeff_symm I b c _ 1 0
  · intro x hx
    exact det_fluxMatrix I b c _ (hp x hx)
  · intro x hx d hd
    exact quadratic_pos I b c _ (hp x hx) d hd
  · exact hdiv
  · exact hz
  · exact hdu

/-- Recover the actual original covariant Gram matrix from the derived
normalized inverse-metric identity and actual signed Jacobian. -/
theorem covariant_matrix {x : E} (hx : x ∈ chartU I c)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (hJ : 0 < J.det)
    (hnorm : J.det⁻¹ • (J * coefficient I b c x * J.transpose) = 1) :
    J.transpose * J = (J.det / area I b c ((extChartAt I c).symm x)) •
      chartGram I b c ((extChartAt I c).symm x) := by
  let p := (extChartAt I c).symm x
  have hp : p ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target (chartU_subset_target I c hx)
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ J.det • A) hnorm
  rw [smul_smul,mul_inv_cancel₀ hJ.ne',one_smul] at h
  have hcoeff : coefficient I b c x = area I b c p • (chartGram I b c p)⁻¹ := rfl
  rw [hcoeff] at h
  exact MinimalConformalMetricFactor.covariant_matrix _ _ _ (area_pos I b c p hp).ne'
    (det_chartGram_pos I b (by simpa only [extChartAt_source] using hp)).ne' hJ.ne' h

/-- The matrix relation is the literal ALL-vector original metric relation
for the actual selected chart differential, not just a frame assertion. -/
theorem derivative_form {x : E} (hx : x ∈ chartU I c)
    (D : E →L[ℝ] ℝ × ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (hD : ∀ j : Fin 2, D (b j) = (J 0 j,J 1 j)) (hJ : 0 < J.det)
    (hnorm : J.det⁻¹ • (J * coefficient I b c x * J.transpose) = 1) :
    MinimalConformalMetricFactor.pairForm D =
      (J.det / area I b c ((extChartAt I c).symm x)) •
        chartMetric I c ((extChartAt I c).symm x) := by
  have hm := covariant_matrix I b c hx J hJ hnorm
  apply LinearMap.BilinForm.ext_basis b
  intro i j
  change (D (b i)).1 * (D (b j)).1 + (D (b i)).2 * (D (b j)).2 = _
  rw [hD i,hD j]
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) hm
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
    Fin.sum_univ_two,chartGram,LinearMap.BilinForm.toMatrix_apply,
    LinearMap.smul_apply,smul_eq_mul] using h

/-- A true smooth local isothermal reading of the GIVEN intrinsic metric,
with exact forward/inverse factors. The noncritical harmonic u is explicit. -/
theorem exists_isothermal_chart {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hsub : U ⊆ chartU I c) (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U)
    (hdiv : ∀ x ∈ U, (∑ i, fderiv ℝ
      (DivergenceHarmonicConformalChart.flux b (coefficient I b c) u i) x (b i)) = 0)
    {z : E} (hz : z ∈ U) (hdu : (fun j ↦ fderiv ℝ u z (b j)) ≠ 0) :
    ∃ (v : E → ℝ) (e : OpenPartialHomeomorph E (ℝ × ℝ)),
      z ∈ e.source ∧ e.source ⊆ U ∧ (∀ x, e x = (u x,v x)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source,
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b
          (DivergenceHarmonicConformalChart.flux b (coefficient I b c) u) x) x ∧
        0 < (pairMatrix b u v x).det / area I b c ((extChartAt I c).symm x) ∧
        MinimalConformalMetricFactor.pairForm (fderiv ℝ e x) =
          ((pairMatrix b u v x).det / area I b c ((extChartAt I c).symm x)) •
            chartMetric I c ((extChartAt I c).symm x)) ∧
      ∀ y ∈ e.target, ∀ ξ η : ℝ × ℝ,
        chartMetric I c ((extChartAt I c).symm (e.symm y))
          (fderiv ℝ e.symm y ξ) (fderiv ℝ e.symm y η) =
          ((pairMatrix b u v (e.symm y)).det / area I b c ((extChartAt I c).symm (e.symm y)))⁻¹ *
            (ξ.1*η.1+ξ.2*η.2) := by
  obtain ⟨v,e,hze,hsube,he,hce,hci,hread⟩ :=
    exists_normalized_chart I b c hU hconv hsub u hu hdiv hz hdu
  have hκ (x : E) (hx : x ∈ e.source) :
      0 < (pairMatrix b u v x).det / area I b c ((extChartAt I c).symm x) := by
    apply div_pos (hread x hx).2.2.1
    apply area_pos I b c
    simpa only [extChartAt_source] using (extChartAt I c).map_target
      (chartU_subset_target I c (hsub (hsube hx)))
  have hform (x : E) (hx : x ∈ e.source) :
      MinimalConformalMetricFactor.pairForm (fderiv ℝ e x) =
        ((pairMatrix b u v x).det / area I b c ((extChartAt I c).symm x)) •
          chartMetric I c ((extChartAt I c).symm x) :=
    derivative_form I b c (hsub (hsube hx)) _ _ (hread x hx).2.1
      (hread x hx).2.2.1 (hread x hx).2.2.2
  refine ⟨v,e,hze,hsube,he,hce,hci,?_,?_⟩
  · intro x hx
    exact ⟨(hread x hx).1,hκ x hx,hform x hx⟩
  · intro y hy ξ η
    exact MinimalConformalInverseMetric.inverse_form e hce hci
      (fun x ↦ chartMetric I c ((extChartAt I c).symm x))
      (fun x ↦ (pairMatrix b u v x).det / area I b c ((extChartAt I c).symm x))
      hκ hform hy ξ η

end SteklovLean.RiemannianHarmonicConformalChart
/-- info: 'SteklovLean.RiemannianHarmonicConformalChart.coefficient_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHarmonicConformalChart.coefficient_smooth
/-- info: 'SteklovLean.RiemannianHarmonicConformalChart.exists_normalized_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHarmonicConformalChart.exists_normalized_chart

/-- info: 'SteklovLean.RiemannianHarmonicConformalChart.covariant_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHarmonicConformalChart.covariant_matrix
/-- info: 'SteklovLean.RiemannianHarmonicConformalChart.derivative_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHarmonicConformalChart.derivative_form
/-- info: 'SteklovLean.RiemannianHarmonicConformalChart.exists_isothermal_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHarmonicConformalChart.exists_isothermal_chart
