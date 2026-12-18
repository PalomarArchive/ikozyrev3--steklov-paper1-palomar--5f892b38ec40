module
public import SteklovLean.BoundaryPhysicalWeakAtlas
public import SteklovLean.ConformalBoundarySobolevPresentation
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalBoundarySobolevPresentation.Presentation
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  {J : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2)}
  {e : Model2 ≃L[ℝ] Model2} {hJ : J = (𝓡∂ 2).transContinuousLinearEquiv e}
  [IsManifold J ∞ M] {ν : Measure M}

theorem isH1_iff_local_weak_readings (P : Presentation J e hJ ν)
    (u : Lp ℝ 2 ν) (q : M → ℝ) (hq : (u : M → ℝ) =ᵐ[ν] q) :
    P.IsH1 u ↔ ∀ (z : Model2) (c : M),
      z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
      ∀ x ∈ FullChartBoundaryParameter.parameterDomain e z c,
        ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧ ∃ g : ℝ → ℝ,
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (fun y ↦ q (FullChartBoundaryParameter.physicalPoint e z c y)) g 1 W := by
  subst J
  rw [← P.mem_range_physical_iff]
  exact P.2.2.2.2.2.mem_range_one_iff_local_weak_readings u q hq
end SteklovLean.ConformalBoundarySobolevPresentation.Presentation
