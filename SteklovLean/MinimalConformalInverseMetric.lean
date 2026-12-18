module

public import SteklovLean.MinimalConformalMetricFactor

@[expose] public section

/-! Exact metric of the actual original immersion parametrized by the inverse conformal chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Bundle Manifold Set Filter Module
open scoped ContDiff Topology RealInnerProductSpace
namespace SteklovLean.MinimalConformalInverseMetric
open MinimalConformalMetricFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of the actual inverse composes to identity on the target. -/
theorem inverse_derivative (e : OpenPartialHomeomorph E (ℝ × ℝ))
    (hs : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {y : ℝ × ℝ} (hy : y ∈ e.target) :
    (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have hf := (hs.contDiffAt (e.open_source.mem_nhds (e.map_target hy))).differentiableAt (by simp)
  have hg := (hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have heq : (e ∘ e.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  rw [← fderiv_comp y hf hg,heq.fderiv_eq,fderiv_id]

/-- The exact forward conformal identity determines the inverse factor,
without selecting another chart or prescribing a new metric. -/
theorem inverse_form (e : OpenPartialHomeomorph E (ℝ × ℝ))
    (hs : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (B : E → LinearMap.BilinForm ℝ E) (κ : E → ℝ)
    (hκ : ∀ x ∈ e.source, 0 < κ x)
    (hmetric : ∀ x ∈ e.source, pairForm (fderiv ℝ e x) = κ x • B x)
    {y : ℝ × ℝ} (hy : y ∈ e.target) (u v : ℝ × ℝ) :
    B (e.symm y) (fderiv ℝ e.symm y u) (fderiv ℝ e.symm y v) =
      (κ (e.symm y))⁻¹ * (u.1*v.1 + u.2*v.2) := by
  have hx := e.map_target hy
  have hd := inverse_derivative e hs hi hy
  have hdu : fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y u) = u := by
    exact congrArg (fun D ↦ D u) hd
  have hdv : fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y v) = v := by
    exact congrArg (fun D ↦ D v) hd
  have h := congrArg (fun A ↦ A (fderiv ℝ e.symm y u) (fderiv ℝ e.symm y v)) (hmetric _ hx)
  change _ * _ + _ * _ = κ (e.symm y) * B (e.symm y)
    (fderiv ℝ e.symm y u) (fderiv ℝ e.symm y v) at h
  rw [hdu,hdv] at h
  have hk := (hκ _ hx).ne'
  calc
    B (e.symm y) (fderiv ℝ e.symm y u) (fderiv ℝ e.symm y v) =
        (κ (e.symm y))⁻¹ * (κ (e.symm y) * B (e.symm y)
          (fderiv ℝ e.symm y u) (fderiv ℝ e.symm y v)) := by rw [← mul_assoc,inv_mul_cancel₀ hk,one_mul]
    _ = _ := congrArg (fun r ↦ (κ (e.symm y))⁻¹ * r) h.symm

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : ImmersionCoordinates.C2Immersion (M := M) I)
  (hF : ContMDiff I 𝓘(ℝ,ImmersionCoordinates.Ambient3) ∞ F.toFun) (c : M)
open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric ClosableManifold

include hF in
/-- The uncut actual immersion representative in the original interior chart is smooth. -/
theorem chart_immersion_top {z : E} (hz : z ∈ chartU I c) :
    ContDiffAt ℝ ∞ (F.toFun ∘ (extChartAt I c).symm) z := by
  let g := smoothPullbackContMDiffRiemannianMetric F hF
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  have hin : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I c).symm z :=
    (contMDiffWithinAt_extChartAt_symm_range c (chartU_subset_target I c hz)).contMDiffAt
      (range_mem_nhds_of_mem_chartU I hz)
  exact (hF.contMDiffAt.comp z hin).contDiffAt

include hF in
/-- Its ordinary derivative is the literal ambient immersion differential in
the original chart frame, proved coordinatewise using the actual chain rule. -/
theorem chart_immersion_fderiv {z : E} (hz : z ∈ chartU I c) :
    fderiv ℝ (F.toFun ∘ (extChartAt I c).symm) z = ambientChartDifferential F c z := by
  let g := smoothPullbackContMDiffRiemannianMetric F hF
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  have hf := (chart_immersion_top F hF c hz).differentiableAt (by simp)
  ext u i
  have hproj := ((ambientCoordinate i).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have hcoord : fderiv ℝ (chartRep I c (F.immersionCoordinate i)) z u =
      (fderiv ℝ (F.toFun ∘ (extChartAt I c).symm) z u) i := by
    rw [fderiv_chartRep I c (F.immersionCoordinate i) hz]
    exact congrArg (fun D ↦ D u) hproj
  rw [← hcoord,CoordinateWeakD1.fderiv_chartRep_immersionCoordinate_eq_coordinateDifferential_chartFrame I F i c hz u]
  rw [coordinateDifferential_eq]
  rfl

include hF in
/-- The actual original immersion in inverse coordinates has the exact
reciprocal conformal factor, not just a formal tangent-plane identity. -/
theorem parametric_metric (e : OpenPartialHomeomorph E (ℝ × ℝ))
    (hsub : e.source ⊆ chartU I c)
    (hs : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (κ : E → ℝ) (hκ : ∀ x ∈ e.source, 0 < κ x)
    (hmetric : ∀ x ∈ e.source, pairForm (fderiv ℝ e x) = κ x • originalChartForm F c x)
    {y : ℝ × ℝ} (hy : y ∈ e.target) :
    ContDiffAt ℝ ∞ ((F.toFun ∘ (extChartAt I c).symm) ∘ e.symm) y ∧
      ∀ u v : ℝ × ℝ,
        inner ℝ (fderiv ℝ ((F.toFun ∘ (extChartAt I c).symm) ∘ e.symm) y u)
          (fderiv ℝ ((F.toFun ∘ (extChartAt I c).symm) ∘ e.symm) y v) =
            (κ (e.symm y))⁻¹ * (u.1*v.1 + u.2*v.2) := by
  have hx := hsub (e.map_target hy)
  have hf := chart_immersion_top F hF c hx
  have hg := hi.contDiffAt (e.open_target.mem_nhds hy)
  refine ⟨hf.comp y hg,?_⟩
  intro u v
  rw [fderiv_comp y (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    chart_immersion_fderiv F hF c hx]
  exact inverse_form e hs hi (originalChartForm F c) κ hκ hmetric hy u v
variable (b : Basis (Fin 2) ℝ E)
open MinimalConjugateMetric MinimalCoordinateChartFlux ImmersionChartFlux
include hF in
/-- Construct the same smooth chart and a smooth conformal parametrization of
the literal original immersion on its actual target, with exact reciprocal factor. -/
theorem exists_local_exact_parametrization (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    ∃ a : Fin 3, ∃ v : E → ℝ, ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      (∀ x, e x = (chartRep I c (F.immersionCoordinate a) x, v x)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source,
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
            originalChartForm F c x) ∧
      ∀ y ∈ e.target,
        ContDiffAt ℝ ∞ ((F.toFun ∘ (extChartAt I c).symm) ∘ e.symm) y ∧
        ∀ u w : ℝ × ℝ,
          inner ℝ (fderiv ℝ ((F.toFun ∘ (extChartAt I c).symm) ∘ e.symm) y u)
            (fderiv ℝ ((F.toFun ∘ (extChartAt I c).symm) ∘ e.symm) y w) =
              ((MinimalConjugateMetric.derivativeMatrix F b c a v (e.symm y)).det /
                ImmersionChartFlux.area F b c ((extChartAt I c).symm (e.symm y)))⁻¹ *
                  (u.1*w.1 + u.2*w.2) := by
  obtain ⟨a,v,e,hz,hsub,he,hs,hi,hread⟩ :=
    MinimalConformalMetricFactor.exists_local_exact_metric F b c hF hE hminimal hz
  refine ⟨a,v,e,hz,hsub,he,hs,hi,hread,?_⟩
  let κ : E → ℝ := fun x ↦ (MinimalConjugateMetric.derivativeMatrix F b c a v x).det /
    ImmersionChartFlux.area F b c ((extChartAt I c).symm x)
  have hκ : ∀ x ∈ e.source, 0 < κ x := fun x hx ↦ (hread x hx).2.2.2.2.2.1
  have hm : ∀ x ∈ e.source, pairForm (fderiv ℝ e x) = κ x • originalChartForm F c x :=
    fun x hx ↦ (hread x hx).2.2.2.2.2.2
  intro y hy
  exact parametric_metric F hF c e hsub hs hi κ hκ hm hy
end SteklovLean.MinimalConformalInverseMetric
/-- info: 'SteklovLean.MinimalConformalInverseMetric.inverse_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalInverseMetric.inverse_derivative
/-- info: 'SteklovLean.MinimalConformalInverseMetric.inverse_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalInverseMetric.inverse_form
/-- info: 'SteklovLean.MinimalConformalInverseMetric.chart_immersion_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalInverseMetric.chart_immersion_top
/-- info: 'SteklovLean.MinimalConformalInverseMetric.chart_immersion_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalInverseMetric.chart_immersion_fderiv
/-- info: 'SteklovLean.MinimalConformalInverseMetric.parametric_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalInverseMetric.parametric_metric

/-- info: 'SteklovLean.MinimalConformalInverseMetric.exists_local_exact_parametrization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalInverseMetric.exists_local_exact_parametrization
