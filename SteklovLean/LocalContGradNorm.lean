module

public import SteklovLean.ContGrad

@[expose] public section

/-! Local continuity of the actual differential norm on open C1 domains. -/
noncomputable section
open Bundle Set Module Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
namespace SteklovLean.LocalContGradNorm
open RiemannianGradient ContGrad SteklovLean.Pointwise
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The existing metric-dual construction is continuous locally on an open C1 domain. -/
theorem continuousAt_grad {u : M → ℝ} {s : Set M} (hs : IsOpen s)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u s) {x : M} (hx : x ∈ s) :
    ContinuousAt (fun y ↦ (grad I u y : TangentBundle I M)) x := by
  let τ := trivializationAt E (fun y : M ↦ TangentSpace I y) x
  let eb := Module.finBasis ℝ E
  have hxτ : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have htm := hu.continuousOn_tangentMapWithin le_rfl hs.uniqueMDiffOn
  apply continuousAt_gradient τ eb (fun y w ↦ mvfderiv_eq_inner_grad I u y w) hxτ
  intro i
  have hfr := (continuousOn_frame τ eb i).continuousAt (τ.open_baseSet.mem_nhds hxτ)
  have htmAt := htm.continuousAt
    ((hs.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds (show (frame τ eb i x : TangentBundle I M) ∈
      (fun q : TangentBundle I M ↦ q.1) ⁻¹' s from hx))
  have hc := continuous_tangentSnd.continuousAt.comp (htmAt.comp (f := fun y ↦ (frame τ eb i y : TangentBundle I M)) hfr)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds hx] with y hy
  change _ = (tangentMapWithin I 𝓘(ℝ, ℝ) u s (frame τ eb i y)).2
  have heq := tangentMapWithin_eq_tangentMap (I := I) (I' := 𝓘(ℝ, ℝ))
    (f := u) (p := (frame τ eb i y : TangentBundle I M))
    (hs.uniqueMDiffOn y hy)
    (((hu y hy).contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by norm_num))
  exact (congrArg (fun q : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ q.2) heq).symm


/-- C1 regularity only on an open set suffices for continuity of the true covector norm there. -/
theorem continuousOn_dfNorm {u : M → ℝ} {s : Set M} (hs : IsOpen s)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u s) : ContinuousOn (dfNorm I u) s := by
  intro x hx
  have hg := continuousAt_grad I hs hu hx
  have hi := hg.inner_bundle hg
  have hn : (fun y ↦ dfNorm I u y) =
      (fun y ↦ Real.sqrt (inner ℝ (grad I u y) (grad I u y))) := by
    funext y
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), norm_grad]
  change ContinuousWithinAt (fun y ↦ dfNorm I u y) s x
  rw [hn]
  exact hi.sqrt.continuousWithinAt

end SteklovLean.LocalContGradNorm

/-- info: 'SteklovLean.LocalContGradNorm.continuousAt_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalContGradNorm.continuousAt_grad

/-- info: 'SteklovLean.LocalContGradNorm.continuousOn_dfNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalContGradNorm.continuousOn_dfNorm
