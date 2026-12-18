module

public import SteklovLean.HalfBallScalarExtension
public import SteklovLean.HalfSpaceBoundaryPrimitive

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.HalfSpaceScalarExtension
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open PlanarFluxReflection PlanarFluxOneSided
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- A genuine C2 scalar on the original manifold extends across a boundary
chart, agreeing with its actual inverse-chart reading on a smaller half-ball. -/
theorem exists_extension {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (c : M) (hc : c ∈ (I).boundary M) :
    ∃ r > 0, ∃ g : Plane → ℝ,
      ContDiffOn ℝ 2 g (Metric.ball ((fromPair e).symm (extChartAt I c c)) r) ∧
      (∀ z ∈ positive ∩ Metric.ball ((fromPair e).symm (extChartAt I c c)) r,
        fromPair e z ∈ (extChartAt I c).target) ∧
      EqOn g (fun z ↦ f ((extChartAt I c).symm (fromPair e z)))
        (positive ∩ Metric.ball ((fromPair e).symm (extChartAt I c c)) r) := by
  let p := (fromPair e).symm (extChartAt I c c)
  have hp : p.1 = 0 := by
    rw [normal_coordinate]
    exact coordinate_zero_of_model_boundary e (extChartAt I c c) hc
  have hm : MapsTo (fromPair e) positive (range I) := by
    intro y hy
    change y ∈ (fromPair e) ⁻¹' range I
    rwa [HalfSpaceBoundaryPrimitive.preimage_range e]
  have ht : (fromPair e) ⁻¹' (extChartAt I c).target ∈ 𝓝[positive] p := by
    have h := ((fromPair e).continuous.continuousWithinAt (x := p) (s := positive)).tendsto_nhdsWithin hm
    apply h
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply] using
      extChartAt_target_mem_nhdsWithin c
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
  have hraw : ContDiffOn ℝ 2 (fun z ↦ f ((extChartAt I c).symm (fromPair e z)))
      ((fromPair e) ⁻¹' (extChartAt I c).target) := by
    have hchart : ContDiffOn ℝ 2 (f ∘ (extChartAt I c).symm) (extChartAt I c).target := by
      intro z hz
      exact (hf.contMDiffAt.comp_contMDiffWithinAt z
        (contMDiffOn_extChartAt_symm (n := 2) c z hz)).contDiffWithinAt
    exact hchart.comp (fromPair e).contDiff.contDiffOn (fun _ hz ↦ hz)
  have hs : HalfBallScalarExtension.halfBall p R ⊆
      (fromPair e) ⁻¹' (extChartAt I c).target := fun z hz ↦ hsub ⟨hz.2, hz.1⟩
  obtain ⟨g, hg, heq, _⟩ := HalfBallScalarExtension.exists_extension hp hR (hraw.mono hs)
  refine ⟨R / 12, by positivity, g, hg, ?_, heq⟩
  intro z hz
  exact hsub ⟨lt_trans hz.2 (by linarith : R / 12 < R), hz.1⟩

end SteklovLean.HalfSpaceScalarExtension

/-- info: 'SteklovLean.HalfSpaceScalarExtension.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceScalarExtension.exists_extension
