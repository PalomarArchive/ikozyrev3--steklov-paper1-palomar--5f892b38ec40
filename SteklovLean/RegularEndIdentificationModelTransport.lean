module

public import SteklovLean.ImmersionModelTransport
public import SteklovLean.RegularEndCoordinateHessianCompatibility

@[expose] public section

/-!
# Transporting a smooth regular-end identification between equivalent models

The underlying surface and its Cartesian graph chart do not change when the
source model of the surface is replaced by a continuously linearly equivalent
one.  This file transports the complete `C²` graph-end identification back to
the original model.  In particular, minimality can subsequently be used in
the model in which it is actually supplied by the article.
-/

noncomputable section

set_option autoImplicit false

open Manifold
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndIdentificationModelTransport

open ImmersionCoordinates
open RegularEndCoordinateHessianCompatibility
open RegularEndGraphTransportConstructor
open RegularEndSmoothParametrization

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {E E' H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 2 M]

/-- Forget an equivalent change of the surface model in an immersed graph-end
identification.  All topological data and the immersion equality are
definitionally the same. -/
def immersedToOriginal
    (e : E ≃L[ℝ] E')
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ}
    {F : C2Immersion (M := M) I}
    (G : ImmersedRegularGraphEndIdentification
      (I.transContinuousLinearEquiv e) hR f
      (F.transContinuousLinearEquiv e)) :
    ImmersedRegularGraphEndIdentification I hR f F where
  endSet := G.endSet
  endSet_open := G.endSet_open
  endToGraph := G.endToGraph
  immersion_preserving := by
    intro q
    exact G.immersion_preserving q

@[simp]
theorem immersedToOriginal_endSet
    (e : E ≃L[ℝ] E')
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ}
    {F : C2Immersion (M := M) I}
    (G : ImmersedRegularGraphEndIdentification
      (I.transContinuousLinearEquiv e) hR f
      (F.transContinuousLinearEquiv e)) :
    (immersedToOriginal e G).endSet = G.endSet :=
  rfl

/-- A `C¹` local graph parametrization remains a local diffeomorphism after
forgetting the equivalent target model. -/
theorem isLocalDiffeomorph_toOriginal
    (e : E ≃L[ℝ] E')
    {R : ℝ} {P : positiveExteriorBase R → M}
    (hP : letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
        positiveExteriorBaseChartedSpace R
      IsLocalDiffeomorph positiveExteriorGraphModel
        (I.transContinuousLinearEquiv e) 1 P) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    IsLocalDiffeomorph positiveExteriorGraphModel I 1 P := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  intro x
  let D : M ≃ₘ^1⟮I.transContinuousLinearEquiv e, I⟯ M :=
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm
  have h := (hP x).comp I M (D.isLocalDiffeomorph (P x))
  have hD : (D : M → M) = id := rfl
  rw [hD] at h
  simpa [Function.comp_def] using h

/-- Transport the full `C²` regular graph-end identification back to the
original model.  The Cartesian parameter is the same map; its `C²` and local
diffeomorphism properties are transported by Mathlib's identity
diffeomorphism between the two models. -/
def c2ToOriginal
    (e : E ≃L[ℝ] E')
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ}
    {hf : ContDiff ℝ 2 f} {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf
      (F.transContinuousLinearEquiv e)) :
    C2SmoothImmersedRegularGraphEndIdentification hR f hf F := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let I' := I.transContinuousLinearEquiv e
  let G0 : ImmersedRegularGraphEndIdentification I hR f F :=
    immersedToOriginal e G.toSmooth.toImmersed
  have hparam :
      (fun x : positiveExteriorBase R =>
        (G0.chart I hf.continuous
          ((positiveExteriorBaseHomeomorph hR).symm x) : M)) =
      G.toSmooth.cartesianParam I' := by
    rfl
  let S : SmoothImmersedRegularGraphEndIdentification I hR f hf F :=
    { toImmersed := G0
      cartesianParam_isLocalDiffeomorph := by
        rw [hparam]
        exact isLocalDiffeomorph_toOriginal e
          G.toSmooth.cartesianParam_isLocalDiffeomorph }
  refine { toSmooth := S, cartesianParam_contMDiff_two := ?_ }
  change ContMDiff positiveExteriorGraphModel I 2
    (fun x : positiveExteriorBase R =>
      (G0.chart I hf.continuous
        ((positiveExteriorBaseHomeomorph hR).symm x) : M))
  rw [hparam]
  simpa using G.cartesianParam_contMDiff_two

@[simp]
theorem c2ToOriginal_cartesianParam
    (e : E ≃L[ℝ] E')
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ}
    {hf : ContDiff ℝ 2 f} {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf
      (F.transContinuousLinearEquiv e)) :
    (c2ToOriginal e G).toSmooth.cartesianParam I =
      G.toSmooth.cartesianParam (I.transContinuousLinearEquiv e) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  change
    (fun x : positiveExteriorBase R =>
      ((immersedToOriginal e G.toSmooth.toImmersed).chart I hf.continuous
        ((positiveExteriorBaseHomeomorph hR).symm x) : M)) = _
  rfl

end SteklovLean.RegularEndIdentificationModelTransport

section AxiomCheck

open SteklovLean.RegularEndIdentificationModelTransport

/-- info: 'SteklovLean.RegularEndIdentificationModelTransport.c2ToOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c2ToOriginal

end AxiomCheck
