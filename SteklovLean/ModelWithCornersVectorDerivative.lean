module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

/-!
# Vector derivative of a model with corners

The canonical map from a model with corners to its ambient normed space has
vector-valued manifold derivative equal to the identity.  This makes precise
the fact that the tangent fibers of the model are represented by the ambient
model vector space, including at boundary points.
-/

noncomputable section

open Manifold Set
open scoped Manifold

namespace SteklovLean.ModelWithCornersVectorDerivative

set_option backward.isDefEq.respectTransparency false in
/-- The vector-valued manifold derivative of the canonical model embedding is
the identity continuous linear map. -/
theorem mvfderiv_model_eq_id
    {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (x : H) :
    mvfderiv I (I : H → E) x = ContinuousLinearMap.id 𝕜 E := by
  rw [mvfderiv]
  rw [mfderiv]
  have hmd : MDifferentiableAt I 𝓘(𝕜, E) I x :=
    I.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero
  simp only [hmd]
  simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
    PartialEquiv.coe_trans, ModelWithCorners.toPartialEquiv_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv,
    OpenPartialHomeomorph.refl_apply, Function.comp_apply, id_eq]
  have heq : Set.EqOn
      (writtenInExtChartAt I 𝓘(𝕜, E) x I) id (range I) := by
    intro y hy
    simpa only [writtenInExtChartAt, mfld_simps, Function.comp_apply,
      id_eq] using I.right_inv hy
  rw [fderivWithin_congr' heq (mem_range_self x)]
  rw [fderivWithin_id
    (I.uniqueDiffOn.uniqueDiffWithinAt (mem_range_self x))]
  rfl

end SteklovLean.ModelWithCornersVectorDerivative

section AxiomCheck

open SteklovLean.ModelWithCornersVectorDerivative

/-- info: 'SteklovLean.ModelWithCornersVectorDerivative.mvfderiv_model_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mvfderiv_model_eq_id

end AxiomCheck
