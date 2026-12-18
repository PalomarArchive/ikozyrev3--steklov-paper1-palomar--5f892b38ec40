module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

/-! # Tangent equivalence supplied by an atlas chart -/

noncomputable section

open Manifold Set IsManifold
open scoped Manifold

namespace SteklovLean.AtlasChartTangentEquiv

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞}

/-- A member of the maximal atlas is a local diffeomorphism at every point
of its source. -/
theorem isLocalDiffeomorphAt_of_mem_maximalAtlas
    (e : OpenPartialHomeomorph M H) (he : e ∈ maximalAtlas I n M)
    {x : M} (hx : x ∈ e.source) :
    IsLocalDiffeomorphAt I I n e x := by
  let Φ : PartialDiffeomorph I I M H n :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  exact PartialDiffeomorph.isLocalDiffeomorphAt I I n Φ hx

/-- The differential of an atlas chart, expressed as a continuous linear
equivalence between the manifold tangent fiber and the model tangent fiber. -/
def tangentEquivOfChart
    (e : OpenPartialHomeomorph M H) (he : e ∈ maximalAtlas I n M)
    (x : M) (hx : x ∈ e.source) (hn : n ≠ 0) :
    TangentSpace I x ≃L[𝕜] TangentSpace I (e x) :=
  (isLocalDiffeomorphAt_of_mem_maximalAtlas I e he hx)
    |>.mfderivToContinuousLinearEquiv hn

theorem tangentEquivOfChart_coe
    (e : OpenPartialHomeomorph M H) (he : e ∈ maximalAtlas I n M)
    (x : M) (hx : x ∈ e.source) (hn : n ≠ 0) :
    (tangentEquivOfChart I e he x hx hn :
      TangentSpace I x →L[𝕜] TangentSpace I (e x)) = mfderiv I I e x := by
  exact (isLocalDiffeomorphAt_of_mem_maximalAtlas I e he hx)
    |>.mfderivToContinuousLinearEquiv_coe hn

end SteklovLean.AtlasChartTangentEquiv

section AxiomCheck

open SteklovLean.AtlasChartTangentEquiv

/-- info: 'SteklovLean.AtlasChartTangentEquiv.tangentEquivOfChart_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentEquivOfChart_coe

end AxiomCheck
