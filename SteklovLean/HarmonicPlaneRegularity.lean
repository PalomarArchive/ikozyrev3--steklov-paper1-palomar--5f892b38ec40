module

public import SteklovLean.LaplacianComposition
public import Mathlib.Analysis.Complex.Harmonic.Analytic

@[expose] public section

/-! # Real analyticity on any genuine Euclidean plane

The source isometry transfers the actual harmonic equation to the complex
plane, where the local holomorphic real-part theorem applies. The resulting
analyticity belongs to the original scalar, without replacing its values.
-/
noncomputable section
open Filter InnerProductSpace
open scoped Topology ContDiff Laplacian
namespace SteklovLean.HarmonicPlaneRegularity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A genuine isometry of the source transports local harmonicity. -/
theorem harmonicAt_isometry (e : E ≃ₗᵢ[ℝ] F) {f : F → ℝ} {x : E}
    (hf : HarmonicAt f (e x)) : HarmonicAt (f ∘ e) x := by
  refine ⟨hf.1.comp x e.toContinuousLinearEquiv.contDiff.contDiffAt, ?_⟩
  filter_upwards [e.continuous.continuousAt.preimage_mem_nhds hf.2] with y hy
  rw [LaplacianComposition.laplacian_isometry]
  exact hy

/-- A scalar harmonic in a neighborhood of a point of a true Euclidean
plane is real analytic there, for the same literal function. -/
theorem analyticAt (b : OrthonormalBasis (Fin 2) ℝ E) {f : E → ℝ} {x : E}
    (hf : HarmonicAt f x) : AnalyticAt ℝ f x := by
  let e := Complex.isometryOfOrthonormal b
  have hc : HarmonicAt (f ∘ e) (e.symm x) :=
    harmonicAt_isometry e (by simpa only [e.apply_symm_apply] using hf)
  have ha := (_root_.HarmonicAt.analyticAt hc).comp
    (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt x)
  simpa only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] using ha

/-- Local real analyticity holds throughout the whole original harmonic
domain, without an assumed analytic representative. -/
theorem analyticOnNhd (b : OrthonormalBasis (Fin 2) ℝ E) {f : E → ℝ} {U : Set E}
    (hf : HarmonicOnNhd f U) : AnalyticOnNhd ℝ f U := fun x hx ↦ analyticAt b (hf x hx)

end SteklovLean.HarmonicPlaneRegularity

/-- info: 'SteklovLean.HarmonicPlaneRegularity.harmonicAt_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicPlaneRegularity.harmonicAt_isometry

/-- info: 'SteklovLean.HarmonicPlaneRegularity.analyticAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicPlaneRegularity.analyticAt

/-- info: 'SteklovLean.HarmonicPlaneRegularity.analyticOnNhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicPlaneRegularity.analyticOnNhd
