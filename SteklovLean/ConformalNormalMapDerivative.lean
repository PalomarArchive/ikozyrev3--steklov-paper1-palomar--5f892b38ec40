module

public import SteklovLean.ConformalNormalGeodesicVariation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! The derivative of the constructed normal map at the seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalMapDerivative
open ProductHalfPlaneC1Splice

/-- For a differentiable plane map, its two actual line derivatives determine
its full derivative. -/
theorem derivative_from_axes {f : Plane → Plane} {n v : Plane}
    (hf : DifferentiableAt ℝ f (0, 0))
    (hn : HasDerivAt (fun s : ℝ => f (s, 0)) n 0)
    (hv : HasDerivAt (fun t : ℝ => f (0, t)) v 0) :
    HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight n +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) (0, 0) := by
  have hn' := hf.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, 0) : Plane)) (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hv' := hf.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((0, t) : Plane)) (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
  have hnval : fderiv ℝ f (0, 0) (1, 0) = n := hn'.unique hn
  have hvval : fderiv ℝ f (0, 0) (0, 1) = v := hv'.unique hv
  have he : fderiv ℝ f (0, 0) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight n +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v := by
    apply ContinuousLinearMap.ext
    intro p
    have hp : p = p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane) := by
      ext <;> simp
    conv_lhs => rw [hp]
    simp only [map_add, map_smul, hnval, hvval]
    rfl
  exact he ▸ hf.hasFDerivAt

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



/-- The constructed variation has the source normal/tangent frame as its
position derivative; the derivative formula is not a hypothesis. -/
theorem position_derivative {W : Set Plane} {β : Plane → Plane × Plane}
    (hW : IsOpen W) (h0 : ((0, 0) : Plane) ∈ W)
    (hβ : ContDiffOn ℝ ∞ β W)
    (hinit : ∀ t : ℝ, (0, t) ∈ W → β (0, t) = initialPhase e z c t)
    (htime : HasDerivAt (fun s : ℝ => (β (s, 0)).1) (β (0, 0)).2 0) :
    HasFDerivAt (fun p => (β p).1)
      (normalFrame I b c ((extChartAt I c).symm z)) (0, 0) := by
  have hf : ContDiffAt ℝ ∞ (fun p => (β p).1) (0, 0) :=
    (hβ.contDiffAt (hW.mem_nhds h0)).fst
  have he : (fun t : ℝ => (β (0, t)).1) =ᶠ[𝓝 0] (fun t => ((0, t) : Plane)) := by
    have hc : ContinuousAt (fun t : ℝ => ((0, t) : Plane)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc (hW.mem_nhds h0)] with t ht
    rw [hinit t ht]
    rfl
  have hv : HasDerivAt (fun t : ℝ => (β (0, t)).1) ((0, 1) : Plane) 0 :=
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))).congr_of_eventuallyEq he
  have hn : HasDerivAt (fun s : ℝ => (β (s, 0)).1)
      (normal I b c ((extChartAt I c).symm z)) 0 := by
    simpa only [hinit 0 h0, initialPhase_zero, Prod.snd] using htime
  exact derivative_from_axes (hf.differentiableAt (by simp)) hn hv

open ConformalExtendedMetricTensor ConformalExtendedGeodesic

/-- The actual source-normal geodesic variation has a local inverse at the seam. -/
theorem exists_normal_variation_chart (hz : z ∈ (extChartAt I c).target)
    (hboundary : z ∈ frontier (range I))
    (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) (h0 : ((0, 0) : Plane) ∈ U)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) :
    ∃ (W : Set Plane) (β : Plane → Plane × Plane),
      IsOpen W ∧ (0, 0) ∈ W ∧ ContDiffOn ℝ ∞ β W ∧
      (∀ t : ℝ, (0, t) ∈ W → β (0, t) = initialPhase e z c t) ∧
      (∀ p ∈ W, (β p).1 ∈ U ∧
        HasDerivAt (fun s => β (s, p.2))
          ((β p).2, -(regionConnection U hU hne g ⟨(0, 0), h0⟩
            (β p).1 (β p).2 (β p).2)) p.1) ∧
      ∃ φ : OpenPartialHomeomorph Plane Plane,
        (φ : Plane → Plane) = (fun p => (β p).1) ∧
        (0, 0) ∈ φ.source ∧ ContDiffAt ℝ ∞ φ.symm ((β (0, 0)).1) := by
  obtain ⟨W, β, hW, h0W, hβ, hinit, hode⟩ :=
    ConformalNormalGeodesicVariation.exists_normal_variation e z c hz hboundary U hU hne h0 g
  have hq : (extChartAt I c).symm z ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz
  have hf : ContDiffAt ℝ ∞ (fun p => (β p).1) (0, 0) :=
    (hβ.contDiffAt (hW.mem_nhds h0W)).fst
  have hd : HasFDerivAt (fun p => (β p).1)
      (normalFrameEquiv I b c ((extChartAt I c).symm z) hq : Plane →L[ℝ] Plane) (0, 0) :=
    position_derivative e z c hW h0W hβ hinit (hode (0, 0) h0W).2.fst
  refine ⟨W, β, hW, h0W, hβ, hinit, hode,
    hf.toOpenPartialHomeomorph (fun p => (β p).1) hd (by simp), rfl,
    hf.mem_toOpenPartialHomeomorph_source hd (by simp), ?_⟩
  exact hf.to_localInverse hd (by simp)

end SteklovLean.ConformalNormalMapDerivative

/-- info: 'SteklovLean.ConformalNormalMapDerivative.derivative_from_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalMapDerivative.derivative_from_axes

/-- info: 'SteklovLean.ConformalNormalMapDerivative.position_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalMapDerivative.position_derivative

/-- info: 'SteklovLean.ConformalNormalMapDerivative.exists_normal_variation_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalMapDerivative.exists_normal_variation_chart
