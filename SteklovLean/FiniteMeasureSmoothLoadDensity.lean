module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

noncomputable section
set_option autoImplicit false
open Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology BoundedContinuousFunction
namespace SteklovLean.FiniteMeasureSmoothLoadDensity
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

omit [MeasurableSpace M] [BorelSpace M] in
/-- Actual globally smooth physical functions are dense among bounded
continuous functions in the uniform norm, including at the boundary. -/
theorem dense_bounded :
    Dense {f : M →ᵇ ℝ | ContMDiff I 𝓘(ℝ, ℝ) ∞ (f : M → ℝ)} := by
  let : LocallyCompactSpace (EuclideanHalfSpace 2) := (I).locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g, hg, _hs⟩ := f.continuous.exists_contMDiff_approx I (⊤ : ℕ∞)
    (continuous_const : Continuous (fun _ : M ↦ ε/2)) (fun _ ↦ by positivity)
  have hnorm (x : M) : ‖g x‖ ≤ ‖f‖ + ε/2 := by
    exact (norm_le_norm_add_const_of_dist_le (hg x).le).trans
      (add_le_add (f.norm_coe_le_norm x) (le_refl (ε/2)))
  let G : M →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g g.contMDiff.continuous
    (‖f‖ + ε/2) hnorm
  refine ⟨G, g.contMDiff, ?_⟩
  have hd : dist G f ≤ ε/2 := (BoundedContinuousFunction.dist_le (by positivity)).mpr
    (fun x ↦ (hg x).le)
  simpa only [dist_comm] using hd.trans_lt (half_lt_self hε)

/-- The smooth physical load class used in the Robin regularity argument
is dense in the ACTUAL boundary L2 measure. Measure regularity and finiteness
come from the manifold and finite Borel measure, with no PDE assumption. -/
theorem dense (ν : Measure M) [IsFiniteMeasure ν] :
    Dense {v : Lp ℝ 2 ν | ∃ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ hρ.toLp ρ = v} := by
  let : LocallyCompactSpace (EuclideanHalfSpace 2) := (I).locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  let T : (M →ᵇ ℝ) →L[ℝ] Lp ℝ 2 ν := BoundedContinuousFunction.toLp 2 ν ℝ
  have hd := (BoundedContinuousFunction.toLp_denseRange (E := ℝ) (p := 2) ν ℝ (by norm_num)).comp
    (dense_bounded (M := M) e).denseRange_val T.continuous
  apply hd.mono
  rintro _ ⟨f, rfl⟩
  have hf : MemLp (f.val : M → ℝ) 2 ν :=
    MemLp.of_bound f.val.continuous.aestronglyMeasurable ‖f.val‖
      (Eventually.of_forall f.val.norm_coe_le_norm)
  refine ⟨f.val, hf, f.property, ?_⟩
  apply Lp.ext
  exact hf.coeFn_toLp.trans (BoundedContinuousFunction.coeFn_toLp 2 ν ℝ f.val).symm

end SteklovLean.FiniteMeasureSmoothLoadDensity

/-- info: 'SteklovLean.FiniteMeasureSmoothLoadDensity.dense_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteMeasureSmoothLoadDensity.dense_bounded

/-- info: 'SteklovLean.FiniteMeasureSmoothLoadDensity.dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteMeasureSmoothLoadDensity.dense
