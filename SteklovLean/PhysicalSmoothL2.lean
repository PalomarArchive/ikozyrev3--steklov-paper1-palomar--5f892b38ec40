module

public import SteklovLean.ConformalSmoothBoundaryL2

@[expose] public section

/-! # Literal smooth representatives in physical boundary L² -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.PhysicalSmoothL2
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2))
  (ν : Measure M)

/-- This is defined by actual smooth functions, independently of any operator. -/
def submodule : Submodule ℝ (Lp ℝ 2 ν) where
  carrier := {x | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (x : M → ℝ) =ᵐ[ν] f}
  zero_mem' := ⟨0, contMDiff_const, Lp.coeFn_zero ℝ 2 ν⟩
  add_mem' := by
    rintro x y ⟨f, hf, hfx⟩ ⟨k, hk, hky⟩
    exact ⟨f + k, hf.add hk, (Lp.coeFn_add _ _).trans (hfx.add hky)⟩
  smul_mem' := by
    rintro c x ⟨f, hf, hfx⟩
    refine ⟨fun q ↦ c * f q, contMDiff_const.mul hf, ?_⟩
    filter_upwards [Lp.coeFn_smul c x, hfx] with q hq hx
    simpa only [Pi.smul_apply, smul_eq_mul, hx] using hq

end SteklovLean.PhysicalSmoothL2
