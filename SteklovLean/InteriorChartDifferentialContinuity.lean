module

public import SteklovLean.InteriorPairScalarReading

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.InteriorChartDifferentialContinuity
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Continuity of the original manifold differential on each translated
interior coordinate region follows from the original C1 scalar. -/
theorem continuousOn_axis (k : M) (p : ℝ × ℝ) (K : Set (ℝ × ℝ))
    (hK : ∀ z ∈ K, fromPair e (p+z) ∈ interior (extChartAt I k).target)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (i : Fin 2) :
    ContinuousOn (fun z ↦ mvfderiv I f ((extChartAt I k).symm (fromPair e (p+z)))
      (ImmersionChartConormal.axis (halfSpaceBasis e) k i
        ((extChartAt I k).symm (fromPair e (p+z))))) K := by
  let U := (fromPair e) ⁻¹' interior (extChartAt I k).target
  have hU : IsOpen U := isOpen_interior.preimage (fromPair e).continuous
  have hdf := (InteriorPairScalarReading.contDiffOn_reading e k hf).continuousOn_fderiv_of_isOpen hU (by rfl)
  have hcont := (hdf.comp (continuous_const.add continuous_id).continuousOn hK).clm_apply
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ Basis.finTwoProd ℝ i) K)
  apply hcont.congr
  intro z hz
  exact (InteriorPairScalarReading.derivative_axis e k hf (hK z hz) i).symm

end SteklovLean.InteriorChartDifferentialContinuity

/-- info: 'SteklovLean.InteriorChartDifferentialContinuity.continuousOn_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorChartDifferentialContinuity.continuousOn_axis
