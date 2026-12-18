module

public import SteklovLean.OriginalInteriorChartComposition
public import SteklovLean.ConstructedMinimalNullCoordinates

@[expose] public section

/-! The constructed regular null coordinates are genuine charts of the original manifold. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Manifold Set Module
open scoped ContDiff Topology
namespace SteklovLean.ConstructedMinimalOriginalChart
open ImmersionCoordinates LocalWeierstrassData ConstructedMinimalNullCoordinates ClosableManifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (hF : ContMDiff I 𝓘(ℝ,Ambient3) ∞ F.toFun)
  (b : Basis (Fin 2) ℝ E) (c : M)

include hF b in
/-- The same local construction, now as an actual complex chart on the original
manifold. Its coordinate forms belong to the literal original immersion composed
with the genuine inverse chart. No harmonicity premise or conclusion is inserted. -/
theorem exists_original_regular_null (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    ∃ (e : OpenPartialHomeomorph E (ℝ × ℝ)) (p : OpenPartialHomeomorph M ℂ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      p.source = (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' e.source ∧
      p.target = Complex.equivRealProdCLM ⁻¹' e.target ∧
      (p : M → ℂ) = Complex.equivRealProdCLM.symm ∘ e ∘ extChartAt I c ∧
      (p.symm : ℂ → M) = (extChartAt I c).symm ∘ e.symm ∘ Complex.equivRealProdCLM ∧
      (extChartAt I c).symm z ∈ p.source ∧ p.source ⊆ I.interior M ∧
      ContMDiffOn I 𝓘(ℝ,ℂ) ∞ p p.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ) I ∞ p.symm p.target ∧
      ∀ w ∈ p.target,
        let ψ := F.toFun ∘ p.symm
        ContDiffAt ℝ ∞ ψ w ∧
          (coordinateForm (coordinates ψ 0) w ^ 2 + coordinateForm (coordinates ψ 1) w ^ 2 +
            coordinateForm (coordinates ψ 2) w ^ 2 = 0) ∧
          ¬ (coordinateForm (coordinates ψ 0) w = 0 ∧ coordinateForm (coordinates ψ 1) w = 0 ∧
            coordinateForm (coordinates ψ 2) w = 0) ∧
          (coordinateForm (coordinates ψ 0) w - Complex.I*coordinateForm (coordinates ψ 1) w ≠ 0 ∨
            coordinateForm (coordinates ψ 0) w + Complex.I*coordinateForm (coordinates ψ 1) w ≠ 0) := by
  obtain ⟨e,hze,hsub,hs,hi,hnull⟩ := exists_local_regular_null F hF b c hE hminimal hz
  obtain ⟨p,hps,hpt,hpf,hpi,hint,hsp,hip⟩ :=
    OriginalInteriorChartComposition.exists_linear_composition I c e
      Complex.equivRealProdCLM.symm (fun x hx ↦ (hsub hx).1) hs hi
  simp only [ContinuousLinearEquiv.symm_symm] at hpt hpi
  refine ⟨e,p,hze,hsub,hps,hpt,hpf,hpi,?_,hint,hsp,hip,?_⟩
  · rw [hps]
    have ht : z ∈ (extChartAt I c).target := hz.1
    refine ⟨(extChartAt I c).map_target ht,?_⟩
    change extChartAt I c ((extChartAt I c).symm z) ∈ e.source
    rwa [(extChartAt I c).right_inv ht]
  · intro w hw
    rw [hpt] at hw
    have hh := hnull w hw
    simpa only [hpi,Function.comp_assoc] using hh

end SteklovLean.ConstructedMinimalOriginalChart
/-- info: 'SteklovLean.ConstructedMinimalOriginalChart.exists_original_regular_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConstructedMinimalOriginalChart.exists_original_regular_null
