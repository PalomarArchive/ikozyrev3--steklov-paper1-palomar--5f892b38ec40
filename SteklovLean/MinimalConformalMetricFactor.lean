module

public import SteklovLean.SmoothMinimalConformalChart
public import Mathlib.LinearAlgebra.BilinearForm.Hom

@[expose] public section

/-! Recover the literal original metric and its positive factor in the constructed conformal change. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Topology BigOperators Matrix RealInnerProductSpace
namespace SteklovLean.MinimalConformalMetricFactor

/-- The normalized inverse-metric identity determines the covariant metric,
with the exact area/Jacobian scaling and no assumed conformal factor. -/
theorem covariant_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g J : Matrix ι ι ℝ) (a : ℝ) (ha : a ≠ 0)
    (hg : g.det ≠ 0) (hJ : J.det ≠ 0)
    (h : J * (a • g⁻¹) * J.transpose = J.det • (1 : Matrix ι ι ℝ)) :
    J.transpose * J = (J.det / a) • g := by
  have hcancelJ : J.transpose * J.transpose⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by simpa only [Matrix.det_transpose] using hJ))
  have hcancelg : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg)
  have hm := congrArg (fun A ↦ J.transpose * A * J.transpose⁻¹ * g) h
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.mul_assoc] at hm
  simp only [← Matrix.mul_assoc J.transpose J.transpose⁻¹ g,hcancelJ,Matrix.one_mul,
    hcancelg,Matrix.mul_one] at hm
  calc
    J.transpose * J = a⁻¹ • (a • (J.transpose * J)) := by
      rw [smul_smul,inv_mul_cancel₀ ha,one_smul]
    _ = a⁻¹ • (J.det • g) := congrArg (fun A ↦ a⁻¹ • A) hm
    _ = (J.det / a) • g := by rw [smul_smul]; congr 1; simp only [div_eq_mul_inv,mul_comm]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : ImmersionCoordinates.C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)
open ImmersionCoordinates ImmersionInducedMetric ImmersionChartConormal ImmersionChartFlux
open MinimalCoordinateChartFlux MinimalConjugateMetric ClosableManifold

/-- The actual ambient differential in the original chart frame. -/
def ambientChartDifferential (z : E) : E →L[ℝ] Ambient3 :=
  (ambientDifferential F ((extChartAt I c).symm z)).comp
    (chartFrame I c ((extChartAt I c).symm z))

/-- The literal first fundamental form in the original chart, bundled bilinearly. -/
def originalChartForm (z : E) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ (ambientChartDifferential F c z u) (ambientChartDifferential F c z v))
    (by intro u v w; simp only [map_add,inner_add_left])
    (by intro r u v; simp only [map_smul,real_inner_smul_left,smul_eq_mul])
    (by intro u v w; simp only [map_add,inner_add_right])
    (by intro r u v; simp only [map_smul,real_inner_smul_right,smul_eq_mul])

/-- The standard Euclidean coordinate form of a derivative into the real plane.
Writing its two components avoids changing the norm structure of the model plane. -/
def pairForm (D : E →L[ℝ] ℝ × ℝ) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun u v ↦ (D u).1 * (D v).1 + (D u).2 * (D v).2)
    (by intro u v w; simp only [map_add,Prod.fst_add,Prod.snd_add]; ring)
    (by intro r u v; simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring)
    (by intro u v w; simp only [map_add,Prod.fst_add,Prod.snd_add]; ring)
    (by intro r u v; simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring)

theorem originalChartForm_basis {z : E} (hz : z ∈ chartU I c) (i j : Fin 2) :
    originalChartForm F c z (b i) (b j) = gram F b c ((extChartAt I c).symm z) i j := by
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  simp only [originalChartForm,LinearMap.mk₂_apply,ambientChartDifferential,
    ContinuousLinearMap.comp_apply,chartFrame_eq_symmL I hp]
  rfl

/-- Covariant metric identity of the actual constructed original conjugate derivative. -/
theorem derivative_gram {a : Fin 3} {v : E → ℝ} {z : E} (hz : z ∈ chartU I c)
    (hv : HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) z) z)
    (hj : 0 < (derivativeMatrix F b c a v z).det) :
    (derivativeMatrix F b c a v z).transpose * derivativeMatrix F b c a v z =
      ((derivativeMatrix F b c a v z).det / area F b c ((extChartAt I c).symm z)) •
        gram F b c ((extChartAt I c).symm z) := by
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  have ht := transformed_fluxMatrix F b c a hz hv
  have hflux : fluxMatrix F b c ((extChartAt I c).symm z) =
      area F b c ((extChartAt I c).symm z) • (gram F b c ((extChartAt I c).symm z))⁻¹ := by
    ext i j
    rfl
  rw [hflux] at ht
  exact covariant_matrix _ _ _ (area_pos F b c _ hp).ne' (det_gram_pos F b c _ hp).ne' hj.ne' ht
/-- Exact conformality of the actual ordinary derivative on ALL source vectors. -/
theorem derivative_form {a : Fin 3} {v : E → ℝ} {z : E} (hz : z ∈ chartU I c)
    (hv : HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) z) z)
    (hj : 0 < (derivativeMatrix F b c a v z).det) (D : E →L[ℝ] ℝ × ℝ)
    (hD : ∀ j : Fin 2, D (b j) =
      (derivativeMatrix F b c a v z 0 j,derivativeMatrix F b c a v z 1 j)) :
    pairForm D = ((derivativeMatrix F b c a v z).det /
      area F b c ((extChartAt I c).symm z)) • originalChartForm F c z := by
  apply LinearMap.BilinForm.ext_basis b
  intro i j
  change (D (b i)).1 * (D (b j)).1 + (D (b i)).2 * (D (b j)).2 =
    _ * originalChartForm F c z (b i) (b j)
  rw [hD i,hD j,originalChartForm_basis F b c hz i j]
  have h := congrArg (fun A ↦ A i j) (derivative_gram F b c hz hv hj)
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] using h

variable (hF : ContMDiff I 𝓘(ℝ,Ambient3) ∞ F.toFun)
include hF in
/-- The same smooth constructed chart has an exact positive factor for the
literal original first fundamental form, retaining all previous readings. -/
theorem exists_local_exact_metric (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    ∃ a : Fin 3, ∃ v : E → ℝ, ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      (∀ x, e x = (chartRep I c (F.immersionCoordinate a) x, v x)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source,
        (e x).1 = F.immersionCoordinate a ((extChartAt I c).symm x) ∧
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) x) x ∧
        (∀ j : Fin 2, fderiv ℝ e x (b j) =
          (derivativeMatrix F b c a v x 0 j, derivativeMatrix F b c a v x 1 j)) ∧
        0 < (derivativeMatrix F b c a v x).det ∧
        (derivativeMatrix F b c a v x).det⁻¹ •
          (derivativeMatrix F b c a v x * fluxMatrix F b c ((extChartAt I c).symm x) *
            (derivativeMatrix F b c a v x).transpose) = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        0 < (derivativeMatrix F b c a v x).det / area F b c ((extChartAt I c).symm x) ∧
        pairForm (fderiv ℝ e x) =
          ((derivativeMatrix F b c a v x).det / area F b c ((extChartAt I c).symm x)) •
            originalChartForm F c x := by
  obtain ⟨a,v,e,hz,hsub,he,hs,hi,hread⟩ :=
    SmoothMinimalConformalChart.exists_local_conformal_change_top F hF b c hE hminimal hz
  refine ⟨a,v,e,hz,hsub,he,hs,hi,?_⟩
  intro x hx
  obtain ⟨hval,hv,hD,hj,hmet⟩ := hread x hx
  have hp : (extChartAt I c).symm x ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hsub hx).1
  exact ⟨hval,hv,hD,hj,hmet,div_pos hj (area_pos F b c _ hp),
    derivative_form F b c (hsub hx) hv hj (fderiv ℝ e x) hD⟩
end SteklovLean.MinimalConformalMetricFactor
/-- info: 'SteklovLean.MinimalConformalMetricFactor.covariant_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalMetricFactor.covariant_matrix
/-- info: 'SteklovLean.MinimalConformalMetricFactor.originalChartForm_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalMetricFactor.originalChartForm_basis
/-- info: 'SteklovLean.MinimalConformalMetricFactor.derivative_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalMetricFactor.derivative_gram

/-- info: 'SteklovLean.MinimalConformalMetricFactor.derivative_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalMetricFactor.derivative_form
/-- info: 'SteklovLean.MinimalConformalMetricFactor.exists_local_exact_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalMetricFactor.exists_local_exact_metric
