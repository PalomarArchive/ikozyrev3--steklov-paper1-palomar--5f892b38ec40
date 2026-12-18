module

public import SteklovLean.MinimalConformalInverseMetric
public import SteklovLean.LocalWeierstrassData

@[expose] public section

/-! Null and nonzero coordinate forms derived from the actual constructed conformal parametrization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Topology RealInnerProductSpace
namespace SteklovLean.ConstructedMinimalNullCoordinates
open ImmersionCoordinates LocalWeierstrassData

def coordinates (Φ : ℂ → Ambient3) (i : Fin 3) : ℂ → ℝ := ambientCoordinate i ∘ Φ

/-- The actual scalar coordinate derivative is the projection of the actual vector derivative. -/
theorem coordinate_fderiv (Φ : ℂ → Ambient3) {z : ℂ} (hΦ : DifferentiableAt ℝ Φ z)
    (i : Fin 3) (u : ℂ) : fderiv ℝ (coordinates Φ i) z u = (fderiv ℝ Φ z u) i := by
  exact congrArg (fun D ↦ D u) ((ambientCoordinate i).hasFDerivAt.comp z hΦ.hasFDerivAt).fderiv

/-- Conformality of the actual vector derivative gives the isotropy equation,
without a null-form hypothesis. No harmonicity is inferred. -/
theorem null_of_metric (Φ : ℂ → Ambient3) {z : ℂ} (hΦ : DifferentiableAt ℝ Φ z)
    (factor : ℝ) (hmetric : ∀ u v : ℂ, inner ℝ (fderiv ℝ Φ z u) (fderiv ℝ Φ z v) =
      factor * (u.re*v.re + u.im*v.im)) :
    coordinateForm (coordinates Φ 0) z ^ 2 + coordinateForm (coordinates Φ 1) z ^ 2 +
      coordinateForm (coordinates Φ 2) z ^ 2 = 0 := by
  have h11 : inner ℝ (fderiv ℝ Φ z 1) (fderiv ℝ Φ z 1) = factor := by simpa using hmetric 1 1
  have hII : inner ℝ (fderiv ℝ Φ z Complex.I) (fderiv ℝ Φ z Complex.I) = factor := by
    simpa using hmetric Complex.I Complex.I
  have h1I : inner ℝ (fderiv ℝ Φ z 1) (fderiv ℝ Φ z Complex.I) = 0 := by
    simpa using hmetric 1 Complex.I
  apply coordinateForm_null
  · simp only [coordinate_fderiv Φ hΦ]
    simpa only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three,pow_two] using h11.trans hII.symm
  · simp only [coordinate_fderiv Φ hΦ]
    simpa only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three] using h1I

/-- Positivity of the actual conformal factor excludes simultaneous vanishing
of all coordinate forms, without a supplied regularity assertion. -/
theorem regular_of_metric (Φ : ℂ → Ambient3) {z : ℂ} (hΦ : DifferentiableAt ℝ Φ z)
    (factor : ℝ) (hfactor : 0 < factor)
    (hmetric : ∀ u v : ℂ, inner ℝ (fderiv ℝ Φ z u) (fderiv ℝ Φ z v) =
      factor * (u.re*v.re + u.im*v.im)) :
    ¬ (coordinateForm (coordinates Φ 0) z = 0 ∧ coordinateForm (coordinates Φ 1) z = 0 ∧
      coordinateForm (coordinates Φ 2) z = 0) := by
  intro hzero
  have hz (i : Fin 3) : coordinateForm (coordinates Φ i) z = 0 := by
    fin_cases i
    · exact hzero.1
    · exact hzero.2.1
    · exact hzero.2.2
  have hd : fderiv ℝ Φ z 1 = 0 := by
    ext i
    have h := congrArg Complex.re (hz i)
    have hdx : fderiv ℝ (coordinates Φ i) z 1 = 0 := by simpa [coordinateForm] using h
    rw [coordinate_fderiv Φ hΦ i 1] at hdx
    exact hdx
  have h := hmetric 1 1
  rw [hd] at h
  have hfactor0 : factor = 0 := by simpa using h.symm
  exact hfactor.ne' hfactor0

/-- The real product coordinate identification preserves the actual metric
formula and gives regular null forms for the literal reparametrized map. -/
theorem complex_parameter (Φ : (ℝ × ℝ) → Ambient3) {z : ℂ}
    (hΦ : ContDiffAt ℝ ∞ Φ (Complex.equivRealProdCLM z)) (factor : ℝ) (hfactor : 0 < factor)
    (hmetric : ∀ u v : ℝ × ℝ, inner ℝ (fderiv ℝ Φ (Complex.equivRealProdCLM z) u)
      (fderiv ℝ Φ (Complex.equivRealProdCLM z) v) = factor * (u.1*v.1 + u.2*v.2)) :
    let ψ := Φ ∘ Complex.equivRealProdCLM
    ContDiffAt ℝ ∞ ψ z ∧
      (coordinateForm (coordinates ψ 0) z ^ 2 + coordinateForm (coordinates ψ 1) z ^ 2 +
        coordinateForm (coordinates ψ 2) z ^ 2 = 0) ∧
      ¬ (coordinateForm (coordinates ψ 0) z = 0 ∧ coordinateForm (coordinates ψ 1) z = 0 ∧
        coordinateForm (coordinates ψ 2) z = 0) ∧
      (coordinateForm (coordinates ψ 0) z - Complex.I*coordinateForm (coordinates ψ 1) z ≠ 0 ∨
        coordinateForm (coordinates ψ 0) z + Complex.I*coordinateForm (coordinates ψ 1) z ≠ 0) := by
  let ψ := Φ ∘ Complex.equivRealProdCLM
  have hs : ContDiffAt ℝ ∞ ψ z := hΦ.comp z Complex.equivRealProdCLM.contDiff.contDiffAt
  have hm : ∀ u v : ℂ, inner ℝ (fderiv ℝ ψ z u) (fderiv ℝ ψ z v) = factor * (u.re*v.re + u.im*v.im) := by
    intro u v
    rw [fderiv_comp z (hΦ.differentiableAt (by simp)) Complex.equivRealProdCLM.differentiableAt,
      Complex.equivRealProdCLM.fderiv]
    exact hmetric (Complex.equivRealProdCLM u) (Complex.equivRealProdCLM v)
  have hn := null_of_metric ψ (hs.differentiableAt (by simp)) factor hm
  have hr := regular_of_metric ψ (hs.differentiableAt (by simp)) factor hfactor hm
  exact ⟨hs,hn,hr,nonzero_null_has_patch _ _ _ hn hr⟩
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (hF : ContMDiff I 𝓘(ℝ,Ambient3) ∞ F.toFun)
  (b : Basis (Fin 2) ℝ E) (c : M)
open ClosableManifold

include hF b in
/-- The literal smooth minimal immersion constructs local regular null forms
in its actual inverse coordinate domain. Isotropy and nonvanishing are conclusions,
not assumptions. Harmonicity and holomorphicity remain separate. -/
theorem exists_local_regular_null (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ), z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ w : ℂ, Complex.equivRealProdCLM w ∈ e.target →
        let ψ := ((F.toFun ∘ (extChartAt I c).symm) ∘ e.symm) ∘ Complex.equivRealProdCLM
        ContDiffAt ℝ ∞ ψ w ∧
          (coordinateForm (coordinates ψ 0) w ^ 2 + coordinateForm (coordinates ψ 1) w ^ 2 +
            coordinateForm (coordinates ψ 2) w ^ 2 = 0) ∧
          ¬ (coordinateForm (coordinates ψ 0) w = 0 ∧ coordinateForm (coordinates ψ 1) w = 0 ∧
            coordinateForm (coordinates ψ 2) w = 0) ∧
          (coordinateForm (coordinates ψ 0) w - Complex.I*coordinateForm (coordinates ψ 1) w ≠ 0 ∨
            coordinateForm (coordinates ψ 0) w + Complex.I*coordinateForm (coordinates ψ 1) w ≠ 0) := by
  obtain ⟨a,v,e,hz,hsub,he,hs,hi,hread,hparam⟩ :=
    MinimalConformalInverseMetric.exists_local_exact_parametrization F hF c b hE hminimal hz
  refine ⟨e,hz,hsub,hs,hi,?_⟩
  intro w hw
  let factor := (MinimalConjugateMetric.derivativeMatrix F b c a v
    (e.symm (Complex.equivRealProdCLM w))).det /
      ImmersionChartFlux.area F b c ((extChartAt I c).symm (e.symm (Complex.equivRealProdCLM w)))
  have hpos : 0 < factor := (hread _ (e.map_target hw)).2.2.2.2.2.1
  have hp := hparam _ hw
  exact complex_parameter _ hp.1 factor⁻¹ (inv_pos.mpr hpos) hp.2
end SteklovLean.ConstructedMinimalNullCoordinates
/-- info: 'SteklovLean.ConstructedMinimalNullCoordinates.coordinate_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConstructedMinimalNullCoordinates.coordinate_fderiv
/-- info: 'SteklovLean.ConstructedMinimalNullCoordinates.null_of_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConstructedMinimalNullCoordinates.null_of_metric
/-- info: 'SteklovLean.ConstructedMinimalNullCoordinates.regular_of_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConstructedMinimalNullCoordinates.regular_of_metric
/-- info: 'SteklovLean.ConstructedMinimalNullCoordinates.complex_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConstructedMinimalNullCoordinates.complex_parameter

/-- info: 'SteklovLean.ConstructedMinimalNullCoordinates.exists_local_regular_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConstructedMinimalNullCoordinates.exists_local_regular_null
