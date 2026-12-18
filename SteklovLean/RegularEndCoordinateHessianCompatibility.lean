module

public import SteklovLean.BilinearHilbertSchmidt
public import SteklovLean.NormalSecondChain
public import SteklovLean.RegularEndSmoothParametrization
public import SteklovLean.ImmersionCoordinateHessian

@[expose] public section

/-!
# Intrinsic/literal coordinate-Hessian compatibility on a smooth regular graph end

This module compares the genuine pullback-metric coordinate Hessian of a `C2Immersion` with the
explicit Euclidean graph Hessian.  The only extra regularity datum beyond the existing smooth end
carrier is `C2` regularity of its Cartesian parameter map.  No Hessian, second-fundamental-form,
norm, or integrability equality is assumed.
-/

noncomputable section

open Bundle Manifold Set
open scoped BigOperators Bundle ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.RegularEndCoordinateHessianCompatibility

open BilinearHilbertSchmidt HuberOssermanGraphCarrier
open ImmersionCoordinates ImmersionCoordinateHessian ImmersionInducedMetric
open ImmersionNormalProjection ImmersionPointwiseSecondFundamentalForm ImmersionPullbackMetric
open RegularEndCoordinateHessianNorm RegularEndCoordinateGrowth RegularEndGraph
open RegularEndCoordinateGradientNorm
open RegularEndFirstDerivativeCompatibility RegularEndSmoothParametrization
open NormalSecondChain

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]

/-- The honest second-order refinement of the existing smooth end parametrization.  Only the
Cartesian parameter map is required to be `C2`; no derived second-order identity is a field. -/
structure C2SmoothImmersedRegularGraphEndIdentification
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (hf : ContDiff ℝ 2 f)
    (F : C2Immersion (M := M) I) where
  toSmooth : SmoothImmersedRegularGraphEndIdentification I hR f hf F
  cartesianParam_contMDiff_two :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    ContMDiff positiveExteriorGraphModel I 2 (toSmooth.cartesianParam I)

/-- Orthogonal tangent projection commutes with the literal graph-ambient isometry once the
actual tangent image is identified with the transported graph differential range. -/
theorem tangentComponent_graphAmbientToAmbient3_of_tangentImage_eq
    (F : C2Immersion (M := M) I) (p : M) (f' : GraphBase →L[ℝ] ℝ)
    (hrange : tangentImage F p = (transportedGraphDifferential f').range)
    (z : GraphAmbient) :
    tangentComponent F p (graphAmbientToAmbient3 z) =
      graphAmbientToAmbient3 (graphTangentialComponent f' z) := by
  let e := graphAmbientAmbient3LinearIsometryEquiv
  let v := graphTangentialComponent f' z
  have hv : e v ∈ tangentImage F p := by
    rw [hrange]
    rcases graphTangentialComponent_mem_range f' z with ⟨x, hx⟩
    exact ⟨x, congrArg e hx⟩
  have hortho : ∀ w ∈ tangentImage F p,
      inner ℝ (e z - e v) w = 0 := by
    intro w hw
    rw [hrange] at hw
    rcases hw with ⟨x, rfl⟩
    rw [← map_sub]
    change inner ℝ (graphAmbientAmbient3LinearIsometryEquiv (z - v))
      (graphAmbientAmbient3LinearIsometryEquiv (graphDifferential f' x)) = 0
    rw [graphAmbientAmbient3LinearIsometryEquiv.inner_map_map]
    change inner ℝ (z - graphTangentialComponent f' z) (graphDifferential f' x) = 0
    have hn := graphNormalComponent_mem_range_orthogonal f' z
    rw [show z - graphTangentialComponent f' z = graphNormalComponent f' z by
      simp [graphTangentialComponent], real_inner_comm]
    exact hn (graphDifferential f' x) ⟨x, rfl⟩
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv hortho

/-- The matching normal-projection identity; it follows from the two tangent-plus-normal
decompositions and is not accepted as a premise. -/
theorem normalComponent_graphAmbientToAmbient3_of_tangentImage_eq
    (F : C2Immersion (M := M) I) (p : M) (f' : GraphBase →L[ℝ] ℝ)
    (hrange : tangentImage F p = (transportedGraphDifferential f').range)
    (z : GraphAmbient) :
    normalComponent F p (graphAmbientToAmbient3 z) =
      graphAmbientToAmbient3 (graphNormalComponent f' z) := by
  have hdecomp := tangentComponent_add_normalComponent F p (graphAmbientToAmbient3 z)
  rw [tangentComponent_graphAmbientToAmbient3_of_tangentImage_eq F p f' hrange z] at hdecomp
  calc
    normalComponent F p (graphAmbientToAmbient3 z) =
        graphAmbientToAmbient3 z -
          graphAmbientToAmbient3 (graphTangentialComponent f' z) :=
      eq_sub_of_add_eq (by simpa [add_comm] using hdecomp)
    _ = graphAmbientToAmbient3 (z - graphTangentialComponent f' z) := by
      exact (map_sub graphAmbientAmbient3LinearEquiv z
        (graphTangentialComponent f' z)).symm
    _ = graphAmbientToAmbient3 (graphNormalComponent f' z) := by
      simp [graphTangentialComponent]

/-- Intrinsic lift of the explicit induced-orthonormal graph frame. -/
def graphIntrinsicFrameLift (F : C2Immersion (M := M) I) (p : M)
    (f' : GraphBase →L[ℝ] ℝ) (j : Fin 2) : TangentSpace I p :=
  tangentialLift F p
    (graphAmbientToAmbient3 (graphDifferential f' (graphIntrinsicFrame f' j)))

theorem ambientDifferential_graphIntrinsicFrameLift
    (F : C2Immersion (M := M) I) (p : M) (f' : GraphBase →L[ℝ] ℝ)
    (hrange : tangentImage F p = (transportedGraphDifferential f').range)
    (j : Fin 2) :
    ambientDifferential F p (graphIntrinsicFrameLift F p f' j) =
      graphAmbientToAmbient3 (graphDifferential f' (graphIntrinsicFrame f' j)) := by
  rw [graphIntrinsicFrameLift, ambientDifferential_tangentialLift]
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [hrange]
  exact ⟨graphIntrinsicFrame f' j, rfl⟩

set_option linter.style.haveILetI false in
theorem pullbackInner_graphIntrinsicFrameLift
    (F : C2Immersion (M := M) I) (p : M) (f' : GraphBase →L[ℝ] ℝ)
    (hrange : tangentImage F p = (transportedGraphDifferential f').range)
    (j k : Fin 2) :
    pullbackInner F p (graphIntrinsicFrameLift F p f' j)
        (graphIntrinsicFrameLift F p f' k) = if j = k then 1 else 0 := by
  rw [pullbackInner_apply,
    ambientDifferential_graphIntrinsicFrameLift F p f' hrange j,
    ambientDifferential_graphIntrinsicFrameLift F p f' hrange k]
  change inner ℝ
      (graphAmbientAmbient3LinearIsometryEquiv
        (graphDifferential f' (graphIntrinsicFrame f' j)))
      (graphAmbientAmbient3LinearIsometryEquiv
        (graphDifferential f' (graphIntrinsicFrame f' k))) = _
  rw [graphAmbientAmbient3LinearIsometryEquiv.inner_map_map]
  exact graphPullbackMetric_graphIntrinsicFrame f' j k

set_option linter.style.haveILetI false in
/-- The lifted literal graph frame is genuinely orthonormal for the immersion pullback metric. -/
theorem orthonormal_graphIntrinsicFrameLift
    (F : C2Immersion (M := M) I) (p : M) (f' : GraphBase →L[ℝ] ℝ)
    (hrange : tangentImage F p = (transportedGraphDifferential f').range) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    Orthonormal ℝ (graphIntrinsicFrameLift F p f') := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) :=
    FiniteDimensional.complete ℝ (TangentSpace I p)
  rw [orthonormal_iff_ite]
  intro j k
  exact pullbackInner_graphIntrinsicFrameLift F p f' hrange j k

set_option linter.style.haveILetI false in
/-- In dimension two the lifted graph frame is an actual orthonormal basis, not merely a family. -/
def graphIntrinsicFrameOrthonormalBasis
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2)
    (p : M) (f' : GraphBase →L[ℝ] ℝ)
    (hrange : tangentImage F p = (transportedGraphDifferential f').range) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    OrthonormalBasis (Fin 2) ℝ (TangentSpace I p) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) :=
    FiniteDimensional.complete ℝ (TangentSpace I p)
  let v := graphIntrinsicFrameLift F p f'
  have hv : Orthonormal ℝ v := orthonormal_graphIntrinsicFrameLift F p f' hrange
  apply OrthonormalBasis.mk hv
  have hs : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 2 := by
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
  have ht : Module.finrank ℝ (TangentSpace I p) = 2 :=
    (VectorBundle.finrank_eq ℝ E (TangentSpace I) p).trans hE
  have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hs.trans ht.symm)
  rw [htop]

/-- The global graph parametrization, read in the project's actual ambient carrier. -/
def graphAmbientParam (f : GraphBase → ℝ) : GraphBase → Ambient3 :=
  graphAmbientToAmbient3CLM ∘ graphMap f

theorem contDiff_graphAmbientParam {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (graphAmbientParam f) :=
  graphAmbientToAmbient3CLM.contDiff.comp (contDiff_graphMap hf)

/-- The normal projection of the genuine second derivative of the ambient graph parametrization
is exactly the transported explicit graph normal component. -/
theorem normalComponent_graphAmbientParam_second
    (F : C2Immersion (M := M) I) (p : M) {f : GraphBase → ℝ}
    (hf : ContDiff ℝ 2 f) (x v w : GraphBase)
    (hrange : tangentImage F p =
      (transportedGraphDifferential (fderiv ℝ f x)).range) :
    normalComponent F p
        (fderiv ℝ (fun z ↦ fderiv ℝ (graphAmbientParam f) z v) x w) =
      graphAmbientToAmbient3
        (graphParametricSecondNormalComponent f x hf.contDiffAt ![w, v]) := by
  rw [fderiv_slice_eq_iteratedFDeriv_two (contDiff_graphAmbientParam hf)]
  unfold graphAmbientParam
  rw [graphAmbientToAmbient3CLM.iteratedFDeriv_comp_left
    ((contDiff_graphMap hf).contDiffAt) (by norm_num)]
  change normalComponent F p
      (graphAmbientToAmbient3 (iteratedFDeriv ℝ 2 (graphMap f) x ![w, v])) = _
  rw [normalComponent_graphAmbientToAmbient3_of_tangentImage_eq
    F p (fderiv ℝ f x) hrange]
  rfl

end SteklovLean.RegularEndCoordinateHessianCompatibility

section AxiomCheck

/-- info: 'SteklovLean.RegularEndCoordinateHessianCompatibility.graphIntrinsicFrameOrthonormalBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHessianCompatibility.graphIntrinsicFrameOrthonormalBasis

/-- info: 'SteklovLean.RegularEndCoordinateHessianCompatibility.normalComponent_graphAmbientParam_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHessianCompatibility.normalComponent_graphAmbientParam_second

end AxiomCheck
