module

public import SteklovLean.HalfSpaceChartJet

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.InteriorPairScalarReading
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive PlanarFluxReflection PlanarFluxOneSided
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The actual inverse-chart scalar is C1 on the genuine open interior
pair domain, with no global extension or regularity premise on that reading. -/
theorem contDiffOn_reading (c : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    ContDiffOn ℝ 1 (fun z ↦ f ((extChartAt I c).symm (fromPair e z)))
      ((fromPair e) ⁻¹' interior (extChartAt I c).target) := by
  have hchart : ContDiffOn ℝ 1 (f ∘ (extChartAt I c).symm) (extChartAt I c).target := by
    intro y hy
    exact (hf.contMDiffAt.comp_contMDiffWithinAt y
      (contMDiffOn_extChartAt_symm (n := 1) c y hy)).contDiffWithinAt
  exact (hchart.mono interior_subset).comp (fromPair e).contDiff.contDiffOn (fun _ hz ↦ hz)

/-- Both coordinate derivatives on the interior domain are the genuine
manifold differential evaluated on the original chart axes. -/
theorem derivative_axis (c : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    {z : ℝ × ℝ} (hz : fromPair e z ∈ interior (extChartAt I c).target) (i : Fin 2) :
    fderiv ℝ (fun y ↦ f ((extChartAt I c).symm (fromPair e y))) z (Basis.finTwoProd ℝ i) =
      mvfderiv I f ((extChartAt I c).symm (fromPair e z))
        (ImmersionChartConormal.axis (halfSpaceBasis e) c i
          ((extChartAt I c).symm (fromPair e z))) := by
  let U := (fromPair e) ⁻¹' interior (extChartAt I c).target
  have hU : IsOpen U := isOpen_interior.preimage (fromPair e).continuous
  have ht : fromPair e z ∈ (extChartAt I c).target := interior_subset hz
  have hp : z ∈ positive := by
    rw [← HalfSpaceBoundaryPrimitive.preimage_range e]
    exact extChartAt_target_subset_range c ht
  exact HalfSpaceChartJet.derivative_axis e c hU ⟨hp,hz⟩ ht
    (hf.mdifferentiableAt one_ne_zero)
    (((contDiffOn_reading e c hf).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    (fun _ _ ↦ rfl) i

end SteklovLean.InteriorPairScalarReading

/-- info: 'SteklovLean.InteriorPairScalarReading.contDiffOn_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorPairScalarReading.contDiffOn_reading

/-- info: 'SteklovLean.InteriorPairScalarReading.derivative_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorPairScalarReading.derivative_axis
