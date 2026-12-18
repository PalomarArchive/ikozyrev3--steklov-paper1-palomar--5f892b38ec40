module

public import SteklovLean.ThreeFamilySmoothAtlasReversedSeam
public import SteklovLean.HuberH3ConstructedAtlasOrientation
public import SteklovLean.HuberH3CoordinateDeterminants
public import SteklovLean.HuberH3OriginalChartOrientationTransfer
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation
public import SteklovLean.HuberH3ReflectedCapSeamOrientation
public import SteklovLean.SeamMetricTransition

@[expose] public section

/-! Transfer pairwise orientation signs for the installed reversed-seam chart
family to the selected extended charts of its charted space. -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Manifold Set
open scoped ContDiff Topology

namespace SteklovLean.HuberH3ReversedSeamAtlasOrientation

open HuberH3ConstructedAtlasOrientation
open SteklovLean.HuberH3ConjugateChartOrientation
open HuberH3CoordinateDeterminants
open HuberH3OriginalChartOrientationTransfer
open ThreeFamilySmoothAtlasReversedSeam
open SteklovLean.ChartLinearCoordinates
open SteklovLean.PhysicalCapCartesianTransition
open SteklovLean.CartesianSeamInverse
open SteklovLean.PolarCoverGeometry
open SteklovLean.RegularEndGraph

abbrev Plane := ℝ × ℝ

/-- On a preconnected overlap, a continuous nonzero determinant keeps the sign
fixed once its sign is known at one point. This lets a seam-point orientation
calculation control the whole connected Fermi overlap. -/
theorem positive_of_continuous_nonzero_on_preconnected
    {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) (det : X → ℝ)
    (hcont : ContinuousOn det S)
    (hnonzero : ∀ x ∈ S, det x ≠ 0)
    {x₀ : X} (hx₀ : x₀ ∈ S) (hpositive : 0 < det x₀) :
    ∀ x ∈ S, 0 < det x := by
  rcases hS.mapsTo_Ioi_or_Iio hcont hnonzero with hpos | hneg
  · intro x hx
    exact hpos hx
  · have h₀ := hneg hx₀
    change det x₀ < 0 at h₀
    linarith

/-- A positive seam-point value controls a closure-connected overlap, even
when the seam point itself lies only on the boundary of the open overlap. -/
theorem positive_on_open_side_of_boundary_sign
    {X : Type*} [TopologicalSpace X] {S : Set X}
    (hclosure : IsPreconnected (closure S)) (det : X → ℝ)
    (hcont : ContinuousOn det (closure S))
    (hnonzero : ∀ x ∈ closure S, det x ≠ 0)
    {x₀ : X} (hx₀ : x₀ ∈ closure S) (hpositive : 0 < det x₀) :
    ∀ x ∈ S, 0 < det x := by
  intro x hx
  exact positive_of_continuous_nonzero_on_preconnected hclosure det hcont
    hnonzero hx₀ hpositive x (subset_closure hx)

/-- A differentiable local left inverse forces the coordinate determinant of
the forward derivative to be nonzero. -/
theorem coordinateDeterminant_ne_zero_of_eventually_leftInverse
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) {f g : V → V} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hinv : g ∘ f =ᶠ[𝓝 x] id) :
    coordinateDeterminant b b (fderiv ℝ f x).toLinearMap ≠ 0 := by
  have hchain := fderiv_comp x hg hf
  have hid : fderiv ℝ (g ∘ f) x = ContinuousLinearMap.id ℝ V := by
    rw [hinv.fderiv_eq]
    exact fderiv_id
  have hmaps : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) =
      ContinuousLinearMap.id ℝ V := hchain.symm.trans hid
  have hdets := congrArg
    (fun L : V →L[ℝ] V => coordinateDeterminant b b L.toLinearMap) hmaps
  rw [ContinuousLinearMap.toLinearMap_comp, coordinateDeterminant_comp] at hdets
  have hidet : coordinateDeterminant b b
      (ContinuousLinearMap.id ℝ V).toLinearMap = 1 := by
    simp [coordinateDeterminant]
  rw [hidet] at hdets
  intro hzero
  rw [hzero, mul_zero] at hdets
  norm_num at hdets

/-- Smooth transition maps have a continuous coordinate-determinant function
on every open domain, so the sign lemma applies once nonsingularity and one
reference sign are known. -/
theorem continuousOn_coordinateDeterminant_fderiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 2) ℝ V)
    {S : Set V} (hS : IsOpen S) (f : V → V)
    (hf : ContDiffOn ℝ 2 f S) :
    ContinuousOn (fun x => coordinateDeterminant b b
      (fderiv ℝ f x).toLinearMap) S := by
  have hderiv : ContinuousOn (fderiv ℝ f) S :=
    hf.continuousOn_fderiv_of_isOpen hS (by norm_num)
  have hdet : Continuous fun L : V →L[ℝ] V =>
      coordinateDeterminant b b L.toLinearMap := by
    convert ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := V) using 1
    ext L
    simp [coordinateDeterminant, LinearMap.det_toMatrix]
  have hcomp := hdet.continuousOn.comp hderiv (by intro x hx; exact Set.mem_univ _)
  exact hcomp

/-- The sign of a smooth local diffeomorphism is constant on a preconnected
open overlap, once it is known at one point and the derivative is nonsingular
throughout that overlap. -/
theorem positive_fderiv_det_on_preconnected
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) {S : Set V}
    (hSopen : IsOpen S) (hS : IsPreconnected S) (f : V → V)
    (hf : ContDiffOn ℝ 2 f S)
    (hnonsingular : ∀ x ∈ S,
      coordinateDeterminant b b (fderiv ℝ f x).toLinearMap ≠ 0)
    {x₀ : V} (hx₀ : x₀ ∈ S)
    (hpositive : 0 < coordinateDeterminant b b
      (fderiv ℝ f x₀).toLinearMap) :
    ∀ x ∈ S, 0 < coordinateDeterminant b b
      (fderiv ℝ f x).toLinearMap := by
  exact positive_of_continuous_nonzero_on_preconnected hS
    (fun x => coordinateDeterminant b b (fderiv ℝ f x).toLinearMap)
    (continuousOn_coordinateDeterminant_fderiv b hSopen f hf)
      hnonsingular hx₀ hpositive

/-- A smooth partial equivalence and its smooth inverse have a nonsingular
coordinate derivative at every point of the open source. This packages the
two exact transition-smoothness fields supplied by old/seam compatibility. -/
theorem coordinateDeterminant_ne_zero_of_smoothPartialEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 2) ℝ V)
    (e : OpenPartialHomeomorph V V)
    (hf : ContDiffOn ℝ 2 (e : V → V) e.source)
    (hinv : ContDiffOn ℝ 2 (e.symm : V → V) e.target)
    {x : V} (hx : x ∈ e.source) :
    coordinateDeterminant b b
      (fderiv ℝ (e : V → V) x).toLinearMap ≠ 0 := by
  have hfAt : DifferentiableAt ℝ (e : V → V) x :=
    (hf.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by norm_num)
  have hinvAt : DifferentiableAt ℝ (e.symm : V → V) (e x) :=
    (hinv.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt
      (by norm_num)
  have hleft : (e.symm : V → V) ∘ (e : V → V) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  exact coordinateDeterminant_ne_zero_of_eventually_leftInverse
    b hfAt hinvAt hleft

/-- On a preconnected source, smoothness of a partial transition and its
inverse makes its determinant sign constant. One positive value therefore
gives the positive orientation on the whole source. -/
theorem positive_smoothPartialEquiv_transition_of_one_point
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 2) ℝ V)
    (e : OpenPartialHomeomorph V V)
    (hf : ContDiffOn ℝ 2 (e : V → V) e.source)
    (hinv : ContDiffOn ℝ 2 (e.symm : V → V) e.target)
    (hconn : IsPreconnected e.source)
    {x₀ : V} (hx₀ : x₀ ∈ e.source)
    (hpositive : 0 < coordinateDeterminant b b
      (fderiv ℝ (e : V → V) x₀).toLinearMap) :
    ∀ x, x ∈ e.source →
      DifferentiableAt ℝ (e : V → V) x ∧
      0 < coordinateDeterminant b b
        (fderiv ℝ (e : V → V) x).toLinearMap := by
  have hnonzero : ∀ x, x ∈ e.source → coordinateDeterminant b b
      (fderiv ℝ (e : V → V) x).toLinearMap ≠ 0 := by
    intro x hx
    exact coordinateDeterminant_ne_zero_of_smoothPartialEquiv b e hf hinv hx
  have hpositive := positive_fderiv_det_on_preconnected b e.open_source hconn
    (e : V → V) hf hnonzero hx₀ hpositive
  intro x hx
  exact ⟨(hf.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by norm_num),
    hpositive x hx⟩

/-- A positive determinant for a smooth extension at a boundary point yields
an interior positive point whenever the open transition source accumulates
there. Exact readings identify that extension with the partial transition;
the smooth inverse then propagates the sign over a preconnected source. -/
theorem positive_smoothPartialEquiv_transition_of_boundary_extension
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 2) ℝ V)
    (e : OpenPartialHomeomorph V V) (fExt : V → V)
    (hf : ContDiffOn ℝ 2 (e : V → V) e.source)
    (hinv : ContDiffOn ℝ 2 (e.symm : V → V) e.target)
    (hconn : IsPreconnected e.source)
    (hread : ∀ x, x ∈ e.source → e x = fExt x)
    {x₀ : V} (hx₀ : x₀ ∈ closure e.source)
    (hcont : ContinuousAt (fun x => coordinateDeterminant b b
      (fderiv ℝ fExt x).toLinearMap) x₀)
    (hpositive : 0 < coordinateDeterminant b b
      (fderiv ℝ fExt x₀).toLinearMap) :
    ∀ x, x ∈ e.source →
      DifferentiableAt ℝ (e : V → V) x ∧
      0 < coordinateDeterminant b b
        (fderiv ℝ (e : V → V) x).toLinearMap := by
  have hposNhds : {x | 0 < coordinateDeterminant b b
      (fderiv ℝ fExt x).toLinearMap} ∈ 𝓝 x₀ :=
    hcont (isOpen_Ioi.mem_nhds hpositive)
  obtain ⟨x,hxpos,hx⟩ := (mem_closure_iff_nhds.mp hx₀) _ hposNhds
  have hlocal : (e : V → V) =ᶠ[𝓝 x] fExt := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact hread y hy
  have hdetEq : coordinateDeterminant b b
      (fderiv ℝ (e : V → V) x).toLinearMap =
      coordinateDeterminant b b (fderiv ℝ fExt x).toLinearMap := by
    rw [hlocal.fderiv_eq]
  have hpositive' : 0 < coordinateDeterminant b b
      (fderiv ℝ (e : V → V) x).toLinearMap := by
    rw [hdetEq]
    exact hxpos
  exact positive_smoothPartialEquiv_transition_of_one_point
    b e hf hinv hconn hx hpositive'

/-- The extension hypothesis above can be checked with the actual one-sided
derivative at the seam. Smoothness across a model neighborhood identifies
that relative derivative with the full derivative and supplies the
continuity needed to enter the open old/seam overlap. -/
theorem positive_smoothPartialEquiv_transition_of_positive_within_extension
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 2) ℝ V)
    (e : OpenPartialHomeomorph V V) (fExt : V → V) (left : Set V)
    {x₀ : V} (hUnique : UniqueDiffWithinAt ℝ left x₀)
    (hfExt : ContDiffAt ℝ 2 fExt x₀)
    (hwithin : 0 < coordinateDeterminant b b
      (fderivWithin ℝ fExt left x₀).toLinearMap)
    (hf : ContDiffOn ℝ 2 (e : V → V) e.source)
    (hinv : ContDiffOn ℝ 2 (e.symm : V → V) e.target)
    (hconn : IsPreconnected e.source)
    (hread : ∀ x, x ∈ e.source → e x = fExt x)
    (hx₀ : x₀ ∈ closure e.source) :
    ∀ x, x ∈ e.source →
      DifferentiableAt ℝ (e : V → V) x ∧
      0 < coordinateDeterminant b b
        (fderiv ℝ (e : V → V) x).toLinearMap := by
  have hfull := (hfExt.differentiableAt (by norm_num)).hasFDerivAt
  have hwithinDeriv := hfull.hasFDerivWithinAt (s := left)
  have hderivEq : fderivWithin ℝ fExt left x₀ = fderiv ℝ fExt x₀ :=
    hwithinDeriv.fderivWithin hUnique
  have hpositive : 0 < coordinateDeterminant b b
      (fderiv ℝ fExt x₀).toLinearMap := by
    rw [← hderivEq]
    exact hwithin
  have hdetContinuous : Continuous fun L : V →L[ℝ] V =>
      coordinateDeterminant b b L.toLinearMap := by
    convert ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := V) using 1
    ext L
    simp [coordinateDeterminant, LinearMap.det_toMatrix]
  have hcont := hdetContinuous.continuousAt.comp
    (hfExt.continuousAt_fderiv (by norm_num))
  exact positive_smoothPartialEquiv_transition_of_boundary_extension
    b e fExt hf hinv hconn hread hx₀ hcont hpositive

/-- The same sign propagation for a closed or one-sided chart domain. The
relative derivative remains continuous on a `UniqueDiffOn` model such as the
old half-collar, including its seam boundary. -/
theorem positive_fderivWithin_det_on_preconnected
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) {S : Set V}
    (hUnique : UniqueDiffOn ℝ S) (hS : IsPreconnected S) (f : V → V)
    (hf : ContDiffOn ℝ 2 f S)
    (hnonsingular : ∀ x ∈ S,
      coordinateDeterminant b b (fderivWithin ℝ f S x).toLinearMap ≠ 0)
    {x₀ : V} (hx₀ : x₀ ∈ S)
    (hpositive : 0 < coordinateDeterminant b b
      (fderivWithin ℝ f S x₀).toLinearMap) :
    ∀ x ∈ S, 0 < coordinateDeterminant b b
      (fderivWithin ℝ f S x).toLinearMap := by
  have hderiv : ContinuousOn (fderivWithin ℝ f S) S :=
    hf.continuousOn_fderivWithin hUnique (by norm_num)
  have hdet : Continuous fun L : V →L[ℝ] V =>
      coordinateDeterminant b b L.toLinearMap := by
    convert ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := V) using 1
    ext L
    simp [coordinateDeterminant, LinearMap.det_toMatrix]
  have hdetContinuous := hdet.continuousOn.comp hderiv
    (by intro x hx; exact Set.mem_univ _)
  exact positive_of_continuous_nonzero_on_preconnected hS
    (fun x => coordinateDeterminant b b (fderivWithin ℝ f S x).toLinearMap)
    hdetContinuous hnonsingular hx₀ hpositive

/- Propagate a determinant sign when the parameter basis and the target
basis differ. This is the form needed when a seam chart uses its article
coordinates while the selected old chart keeps the source-model frame. -/
set_option maxHeartbeats 800000 in
theorem positive_fderivWithin_det_on_preconnected_mixed
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (bSrc bTgt : Module.Basis (Fin 2) ℝ V) {S : Set V}
    (hUnique : UniqueDiffOn ℝ S) (hS : IsPreconnected S) (f : V → V)
    (hf : ContDiffOn ℝ 2 f S)
    (hnonsingular : ∀ x ∈ S,
      coordinateDeterminant bSrc bTgt
        (fderivWithin ℝ f S x).toLinearMap ≠ 0)
    {x₀ : V} (hx₀ : x₀ ∈ S)
    (hpositive : 0 < coordinateDeterminant bSrc bTgt
      (fderivWithin ℝ f S x₀).toLinearMap) :
    ∀ x ∈ S, 0 < coordinateDeterminant bSrc bTgt
      (fderivWithin ℝ f S x).toLinearMap := by
  have hderiv : ContinuousOn (fderivWithin ℝ f S) S :=
    hf.continuousOn_fderivWithin hUnique (by norm_num)
  have hsame : Continuous fun L : V →L[ℝ] V =>
      coordinateDeterminant bSrc bSrc L.toLinearMap := by
    convert ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := V) using 1
    ext L
    simp [coordinateDeterminant, LinearMap.det_toMatrix]
  let k : ℝ := coordinateDeterminant bSrc bTgt
    (LinearMap.id : V →ₗ[ℝ] V)
  have hformula : ∀ L : V →ₗ[ℝ] V,
      coordinateDeterminant bSrc bTgt L =
        k * coordinateDeterminant bSrc bSrc L := by
    intro L
    calc
      coordinateDeterminant bSrc bTgt L =
          coordinateDeterminant bSrc bTgt ((LinearMap.id : V →ₗ[ℝ] V).comp L) := by simp
      _ = coordinateDeterminant bSrc bTgt (LinearMap.id : V →ₗ[ℝ] V) *
          coordinateDeterminant bSrc bSrc L :=
        coordinateDeterminant_comp bSrc bSrc bTgt
          (LinearMap.id : V →ₗ[ℝ] V) L
      _ = k * coordinateDeterminant bSrc bSrc L := rfl
  have hdet : Continuous fun L : V →L[ℝ] V =>
      coordinateDeterminant bSrc bTgt L.toLinearMap := by
    have hEq : (fun L : V →L[ℝ] V =>
        coordinateDeterminant bSrc bTgt L.toLinearMap) =
        (fun L => k * coordinateDeterminant bSrc bSrc L.toLinearMap) := by
      funext L
      exact hformula L.toLinearMap
    rw [hEq]
    exact continuous_const.mul hsame
  have hdetContinuous : ContinuousOn
      (fun x => coordinateDeterminant bSrc bTgt
        (fderivWithin ℝ f S x).toLinearMap) S :=
    hdet.continuousOn.comp hderiv (by intro x hx; exact Set.mem_univ _)
  exact positive_of_continuous_nonzero_on_preconnected hS _ hdetContinuous
    hnonsingular hx₀ hpositive

/-- If every actual old/cap/reversed-seam family transition preserves the
chosen coordinate orientation, then the selected `extChartAt` transitions
of the installed attached atlas do too. The atlas, selector, carrier, and
basis are all explicit. -/
theorem positive_ext_chart_transitions_of_family
    {O C S Z : Type*} [TopologicalSpace Z]
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z (WithLp 2 Plane))
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hCover : ∀ z, (∃ o, z ∈ (old o).source) ∨
      (∃ c, z ∈ (cap c).source) ∨ ∃ s, z ∈ (seam s).target)
    (b : Module.Basis (Fin 2) ℝ Plane)
    (hpositive : ∀ i j (y : Plane),
      y ∈ ((family old cap seam i).symm.trans
        (family old cap seam j)).source →
      DifferentiableAt ℝ (fun x : Plane =>
        family old cap seam j ((family old cap seam i).symm x)) y ∧
      0 < coordinateDeterminant b b
        (fderiv ℝ (fun x : Plane =>
          family old cap seam j ((family old cap seam i).symm x)) y).toLinearMap) :
    let cs := chartedSpace old cap seam hCover
    letI := cs
    PositiveExtChartTransitions (I := 𝓘(ℝ, Plane)) (M := Z) b := by
  dsimp only [PositiveExtChartTransitions]
  letI : ChartedSpace Plane Z := chartedSpace old cap seam hCover
  intro c d y hy
  let i := selectedIndex old cap seam hCover c
  let j := selectedIndex old cap seam hCover d
  have hchart (z : Z) : chartAt Plane z = family old cap seam
      (selectedIndex old cap seam hCover z) := rfl
  have hsource : y ∈ ((family old cap seam i).symm.trans
      (family old cap seam j)).source := by
    have hy' : y ∈ (extChartAt 𝓘(ℝ, Plane) c).target ∧
        (extChartAt 𝓘(ℝ, Plane) c).symm y ∈
          (extChartAt 𝓘(ℝ, Plane) d).source := by
      simpa only [PartialEquiv.trans_source, PartialEquiv.symm_source,
        Set.mem_inter_iff, Set.mem_preimage] using hy
    refine ⟨?_, ?_⟩
    · simpa [extChartAt_target, hchart c, modelWithCornersSelf_coe,
        Set.range_id, Set.preimage_id_eq, Set.inter_univ] using hy'.1
    · simpa [extChartAt_source, hchart c, hchart d,
        extChartAt_coe_symm, modelWithCornersSelf_coe_symm] using hy'.2
  have hfun : (fun x : Plane => extChartAt 𝓘(ℝ, Plane) d
      ((extChartAt 𝓘(ℝ, Plane) c).symm x)) =
      (fun x : Plane => family old cap seam j
        ((family old cap seam i).symm x)) := by
    funext x
    simp [hchart, i, j]
  have h := hpositive i j y hsource
  constructor
  · rw [show (fun x : Plane => extChartAt 𝓘(ℝ, Plane) d
        ((extChartAt 𝓘(ℝ, Plane) c).symm x)) = _ from hfun]
    exact h.1
  · rw [show (fun x : Plane => extChartAt 𝓘(ℝ, Plane) d
        ((extChartAt 𝓘(ℝ, Plane) c).symm x)) = _ from hfun]
    exact h.2

/-- If the transitions selected by the positive-cap atlas preserve the chosen
orientation, then its `extChartAt` transitions do too. The hypothesis is
restricted to selected indices: the raw cap charts remain atlas members but
are intentionally not selected at cap points. -/
theorem positive_ext_chart_transitions_of_selected_positive_cap_family
    {O C S Z : Type*} [TopologicalSpace Z]
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z (WithLp 2 Plane))
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hCover : ∀ z, (∃ o, z ∈ (old o).source) ∨
      (∃ c, z ∈ (cap c).source) ∨ ∃ s, z ∈ (seam s).target)
    (b : Module.Basis (Fin 2) ℝ Plane)
    (hpositive : ∀ c d (y : Plane),
      y ∈ ((SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family
        old cap seam
        (SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.selectedIndex
          old cap seam hCover c)).symm.trans
        (SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family
          old cap seam
          (SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.selectedIndex
            old cap seam hCover d))).source →
      DifferentiableAt ℝ (fun x : Plane =>
        SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family
          old cap seam
          (SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.selectedIndex
            old cap seam hCover d)
          ((SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family
            old cap seam
            (SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.selectedIndex
              old cap seam hCover c)).symm x)) y ∧
      0 < coordinateDeterminant b b
        (fderiv ℝ (fun x : Plane =>
          SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family
            old cap seam
            (SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.selectedIndex
              old cap seam hCover d)
            ((SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family
              old cap seam
              (SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.selectedIndex
                old cap seam hCover c)).symm x)) y).toLinearMap) :
    let cs := SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.chartedSpace
      old cap seam hCover
    letI := cs
    PositiveExtChartTransitions (I := 𝓘(ℝ, Plane)) (M := Z) b := by
  dsimp only [PositiveExtChartTransitions]
  letI : ChartedSpace Plane Z :=
    SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.chartedSpace
      old cap seam hCover
  intro c d y hy
  let i := SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.selectedIndex
    old cap seam hCover c
  let j := SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.selectedIndex
    old cap seam hCover d
  have hchart (z : Z) : chartAt Plane z =
      SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family old cap seam
        (SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.selectedIndex
          old cap seam hCover z) := rfl
  have hsource : y ∈
      ((SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family
        old cap seam i).symm.trans
        (SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family
          old cap seam j)).source := by
    have hy' : y ∈ (extChartAt 𝓘(ℝ, Plane) c).target ∧
        (extChartAt 𝓘(ℝ, Plane) c).symm y ∈
          (extChartAt 𝓘(ℝ, Plane) d).source := by
      simpa only [PartialEquiv.trans_source, PartialEquiv.symm_source,
        Set.mem_inter_iff, Set.mem_preimage] using hy
    refine ⟨?_, ?_⟩
    · simpa [extChartAt_target, hchart c, modelWithCornersSelf_coe,
        Set.range_id, Set.preimage_id_eq, Set.inter_univ] using hy'.1
    · simpa [extChartAt_source, hchart c, hchart d,
        extChartAt_coe_symm, modelWithCornersSelf_coe_symm] using hy'.2
  have hfun : (fun x : Plane => extChartAt 𝓘(ℝ, Plane) d
      ((extChartAt 𝓘(ℝ, Plane) c).symm x)) =
      (fun x : Plane =>
        SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family old cap seam j
          ((SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.family
            old cap seam i).symm x)) := by
    funext x
    simp [hchart, i, j]
  have h := hpositive c d y hsource
  constructor
  · rw [show (fun x : Plane => extChartAt 𝓘(ℝ, Plane) d
        ((extChartAt 𝓘(ℝ, Plane) c).symm x)) = _ from hfun]
    exact h.1
  · rw [show (fun x : Plane => extChartAt 𝓘(ℝ, Plane) d
        ((extChartAt 𝓘(ℝ, Plane) c).symm x)) = _ from hfun]
    exact h.2

/-- Two reversed seam charts built from the same physical seam map have a
locally translational transition. The exact seam fibers force equal normal
coordinates and equal angles modulo `2 * pi`; the derivative is therefore
the identity and has determinant one. -/
theorem reversed_seam_seam_transition_determinant_one
    {Z : Type*} [TopologicalSpace Z] {r η : ℝ}
    (Φ : SteklovLean.PhysicalCapSeamMap.Domain r η → Z)
    (hfiber : ∀ p q : SteklovLean.PhysicalCapSeamMap.Domain r η,
      Φ p = Φ q → p.val.1 = q.val.1 ∧
        (p.val.2 : AddCircle (2 * Real.pi)) = q.val.2)
    (e f : OpenPartialHomeomorph Plane Z)
    (heD : e.source ⊆ SteklovLean.PhysicalCapSeamMap.Domain r η)
    (hfD : f.source ⊆ SteklovLean.PhysicalCapSeamMap.Domain r η)
    (heRead : ∀ q : SteklovLean.PhysicalCapSeamMap.Domain r η,
      q.val ∈ e.source → e q.val = Φ q)
    (hfRead : ∀ q : SteklovLean.PhysicalCapSeamMap.Domain r η,
      q.val ∈ f.source → f q.val = Φ q)
    {p : Plane}
    (hp : p ∈ ((SteklovLean.ChartLinearCoordinates.changeCoordinates e.symm
        reverseBoundaryCoordinate).symm.trans
      (SteklovLean.ChartLinearCoordinates.changeCoordinates f.symm
        reverseBoundaryCoordinate)).source) :
    coordinateDeterminant (Module.Basis.finTwoProd ℝ)
      (Module.Basis.finTwoProd ℝ)
      (fderiv ℝ (fun x : Plane =>
        ((SteklovLean.ChartLinearCoordinates.changeCoordinates e.symm
          reverseBoundaryCoordinate).symm.trans
          (SteklovLean.ChartLinearCoordinates.changeCoordinates f.symm
            reverseBoundaryCoordinate)) x) p).toLinearMap = 1 := by
  let rev := reverseBoundaryCoordinate
  let a := SteklovLean.ChartLinearCoordinates.changeCoordinates e.symm rev
  let b := SteklovLean.ChartLinearCoordinates.changeCoordinates f.symm rev
  let T : Plane → Plane := fun x => rev (f.symm (e (rev x)))
  have hrevSymm : ∀ x : Plane, rev.symm x = rev x := by
    intro x
    ext <;> simp [rev, reverseBoundaryCoordinate]
  have htransition : (fun x : Plane => (a.symm.trans b) x) = T := by
    funext x
    simp [T, a, b, rev, SteklovLean.ChartLinearCoordinates.changeCoordinates,
      OpenPartialHomeomorph.trans_apply, hrevSymm]
  have hsource (x : Plane) (hx : x ∈ (a.symm.trans b).source) :
      x ∈ a.target ∧ a.symm x ∈ b.source := by
    exact hx
  have hA : ∀ x : Plane, x ∈ a.target → rev x ∈ e.source := by
    intro x hx
    have htarget : rev.symm x ∈ e.source := by
      simpa [a, rev, SteklovLean.ChartLinearCoordinates.changeCoordinates] using hx
    rw [hrevSymm x] at htarget
    exact htarget
  have hSymm : ∀ x : Plane, a.symm x = e (rev x) := by
    intro x
    simp [a, rev, SteklovLean.ChartLinearCoordinates.changeCoordinates,
      hrevSymm]
  have hB : ∀ x : Plane, x ∈ (a.symm.trans b).source →
      e (rev x) ∈ f.target := by
    intro x hx
    have hpairs := hsource x hx
    rw [hSymm] at hpairs
    simpa [b, rev, SteklovLean.ChartLinearCoordinates.changeCoordinates] using hpairs.2
  have hlocal : ∀ᶠ x : Plane in 𝓝 p,
      (T x).1 = x.1 ∧ ((T x).2 : AddCircle (2 * Real.pi)) = x.2 := by
    filter_upwards [(a.symm.trans b).open_source.mem_nhds hp] with x hx
    have hxE := hA x (hsource x hx).1
    have hxF := f.map_target (hB x hx)
    let qE : SteklovLean.PhysicalCapSeamMap.Domain r η := ⟨rev x, heD hxE⟩
    let qF : SteklovLean.PhysicalCapSeamMap.Domain r η :=
      ⟨f.symm (e (rev x)), hfD hxF⟩
    have hsame : Φ ⟨rev x, heD hxE⟩ =
        Φ ⟨f.symm (e (rev x)), hfD hxF⟩ := by
      rw [← heRead qE hxE, ← hfRead qF hxF]
      exact (f.right_inv (hB x hx)).symm
    have hcoords := hfiber qE qF hsame
    constructor
    · have hradius := hcoords.1.symm
      simpa [T, qE, qF, rev, reverseBoundaryCoordinate] using hradius
    · have hangle := (congrArg Neg.neg hcoords.2).symm
      simpa [T, qE, qF, rev, reverseBoundaryCoordinate] using hangle
  have hcont : ContinuousAt T p := by
    rw [← htransition]
    exact (a.symm.trans b).continuousAt hp
  have hderiv := SteklovLean.SeamMetricTransition.fderiv_eq_id hcont hlocal
  rw [htransition, hderiv]
  have hid : coordinateDeterminant (Module.Basis.finTwoProd ℝ)
      (Module.Basis.finTwoProd ℝ)
      (ContinuousLinearMap.id ℝ Plane).toLinearMap = 1 := by
    simp [coordinateDeterminant]
  exact hid

/-- Distinct physical cap charts have no transition overlap; a cap chart
transition with itself is the identity. Hence every actual cap/cap overlap
in the reversed-seam family has determinant one. -/
theorem reversed_family_cap_cap_transition_determinant_one
    {O C S Z : Type*} [TopologicalSpace Z]
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z (WithLp 2 Plane))
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hdisjoint : ∀ {c d : C}, c ≠ d → Disjoint (cap c).source (cap d).source)
    {c d : C} {y : Plane}
    (hy : y ∈ ((SteklovLean.ThreeFamilySmoothAtlasReversedSeam.family
      old cap seam (.inr (.inl c))).symm.trans
        (SteklovLean.ThreeFamilySmoothAtlasReversedSeam.family
          old cap seam (.inr (.inl d)))).source) :
    coordinateDeterminant (Module.Basis.finTwoProd ℝ)
      (Module.Basis.finTwoProd ℝ)
      (fderiv ℝ (fun x : Plane =>
        SteklovLean.ThreeFamilySmoothAtlasReversedSeam.family old cap seam
          (.inr (.inl d))
          ((SteklovLean.ThreeFamilySmoothAtlasReversedSeam.family old cap seam
            (.inr (.inl c))).symm x)) y).toLinearMap = 1 := by
  let ec := SteklovLean.ThreeFamilySmoothAtlasReversedSeam.family old cap seam
    (.inr (.inl c))
  let ed := SteklovLean.ThreeFamilySmoothAtlasReversedSeam.family old cap seam
    (.inr (.inl d))
  have hpairs : y ∈ ec.target ∧ ec.symm y ∈ ed.source := by
    exact hy
  by_cases hcd : c = d
  · subst d
    have hlocal : (fun x : Plane => (ec.symm.trans ec) x) =ᶠ[𝓝 y] id := by
      filter_upwards [(ec.symm.trans ec).open_source.mem_nhds hy] with x hx
      have hx' : x ∈ ec.target := (show x ∈ ec.target ∧ ec.symm x ∈ ec.source from hx).1
      change ec (ec.symm x) = x
      exact ec.right_inv hx'
    have hderiv : fderiv ℝ (fun x : Plane => (ec.symm.trans ec) x) y =
        ContinuousLinearMap.id ℝ Plane := by
      rw [hlocal.fderiv_eq]
      exact fderiv_id
    change coordinateDeterminant (Module.Basis.finTwoProd ℝ)
      (Module.Basis.finTwoProd ℝ)
      (fderiv ℝ (fun x : Plane => (ec.symm.trans ec) x) y).toLinearMap = 1
    rw [hderiv]
    simp [coordinateDeterminant]
  · have hcapC : ec.symm y ∈ (cap c).source := by
      simpa [ec, SteklovLean.ThreeFamilySmoothAtlasReversedSeam.family,
        SteklovLean.ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
        SteklovLean.ThreeFamilySmoothAtlas.family] using ec.map_target hpairs.1
    have hcapD : ec.symm y ∈ (cap d).source := by
      simpa [ed, SteklovLean.ThreeFamilySmoothAtlasReversedSeam.family,
        SteklovLean.ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
        SteklovLean.ThreeFamilySmoothAtlas.family] using hpairs.2
    exact False.elim ((Set.disjoint_left.mp (hdisjoint hcd)) hcapC hcapD)

/-- The actual cap/seam transition in the installed reversed-seam family has
positive determinant. Reversing the boundary parameter on the seam chart
contributes the same orientation correction as reflecting the Cartesian cap
chart, while the constructor keeps its literal cap chart. -/
theorem reversed_family_cap_seam_transition_positive
    {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
    (R : Fin L → ℝ) (rim : B ≃ₜ SteklovLean.FinitePhysicalBoundaryCaps.RimFamily R)
    (i : C(B, M)) (hi : Function.Injective i) (l : Fin L) {r ε : ℝ}
    (hR : 0 < R l) (hε : ε < R l)
    (e : OpenPartialHomeomorph Plane
      (SteklovLean.PhysicalBoundaryCapPushout.attached i
        (SteklovLean.FinitePhysicalBoundaryCaps.boundaryToCaps R rim)))
    (heD : e.source ⊆ SteklovLean.PhysicalCapSeamMap.Domain r ε)
    (C : Plane → M)
    (ho : ∀ q : SteklovLean.PhysicalCapSeamMap.Domain r ε,
      q.val ∈ e.source → ∀ _ht : q.val.1 ≤ 0,
      e q.val = SteklovLean.PhysicalBoundaryCapPushout.oldInclusion i
        (SteklovLean.FinitePhysicalBoundaryCaps.boundaryToCaps R rim) (C q.val))
    (hc : ∀ q : SteklovLean.PhysicalCapSeamMap.Domain r ε,
      q.val ∈ e.source → 0 ≤ q.val.1 →
      e q.val = SteklovLean.PhysicalBoundaryCapPushout.capInclusion i
        (SteklovLean.FinitePhysicalBoundaryCaps.boundaryToCaps R rim)
        ⟨l, SteklovLean.PhysicalCapSeamMap.capPoint (R l) r ε hR hε q⟩)
    (k : OpenPartialHomeomorph
      (SteklovLean.PhysicalBoundaryCapPushout.attached i
        (SteklovLean.FinitePhysicalBoundaryCaps.boundaryToCaps R rim))
      (ThreeFamilySmoothAtlasReversedSeam.Cartesian))
    (hks : k.source = Set.range (fun p : Metric.ball (0 : ThreeFamilySmoothAtlasReversedSeam.Cartesian) (R l) =>
      SteklovLean.PhysicalBoundaryCapPushout.capInclusion i
        (SteklovLean.FinitePhysicalBoundaryCaps.boundaryToCaps R rim)
        ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩))
    (hkr : ∀ p : Metric.ball (0 : ThreeFamilySmoothAtlasReversedSeam.Cartesian) (R l),
      k (SteklovLean.PhysicalBoundaryCapPushout.capInclusion i
        (SteklovLean.FinitePhysicalBoundaryCaps.boundaryToCaps R rim)
        ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩) = p.val)
    {p : Plane}
    (hp : p ∈ ((ChartLinearCoordinates.changeCoordinates
        e.symm ThreeFamilySmoothAtlasReversedSeam.reverseBoundaryCoordinate).symm.trans
      (ChartLinearCoordinates.changeCoordinates k
        ChartLinearCoordinates.capCoordinates)).source) :
    0 < coordinateDeterminant (Module.Basis.finTwoProd ℝ)
      (Module.Basis.finTwoProd ℝ)
      (fderiv ℝ (fun q : Plane =>
        (ChartLinearCoordinates.changeCoordinates k
          ChartLinearCoordinates.capCoordinates)
          ((ChartLinearCoordinates.changeCoordinates e.symm
            ThreeFamilySmoothAtlasReversedSeam.reverseBoundaryCoordinate).symm q)) p).toLinearMap := by
  let rev := ThreeFamilySmoothAtlasReversedSeam.reverseBoundaryCoordinate
  let a := ChartLinearCoordinates.changeCoordinates e.symm rev
  let b := ChartLinearCoordinates.changeCoordinates k
    ChartLinearCoordinates.capCoordinates
  let T : Plane → Plane := fun q => b (a.symm q)
  have hparts : p ∈ a.target ∧ a.symm p ∈ b.source := hp
  have hrev : a.symm p = e (rev.symm p) := by
    simp [a, rev, ChartLinearCoordinates.changeCoordinates]
  have hbase : rev.symm p ∈ (e.trans k).source := by
    refine ⟨?_, ?_⟩
    · simpa [a, rev, ChartLinearCoordinates.changeCoordinates] using hparts.1
    · rw [hrev] at hparts
      simpa [b, ChartLinearCoordinates.changeCoordinates] using hparts.2
  have hformula : ∀ q, q ∈ (a.symm.trans b).source →
      T q = HuberH3ReflectedCapSeamOrientation.reflectedCartesianTransition (R l) q := by
    intro q hq
    have hqparts : q ∈ a.target ∧ a.symm q ∈ b.source := hq
    have hqrev : a.symm q = e (rev.symm q) := by
      simp [a, rev, ChartLinearCoordinates.changeCoordinates]
    have hqbase : rev.symm q ∈ (e.trans k).source := by
      refine ⟨?_, ?_⟩
      · simpa [a, rev, ChartLinearCoordinates.changeCoordinates] using hqparts.1
      · rw [hqrev] at hqparts
        simpa [b, ChartLinearCoordinates.changeCoordinates] using hqparts.2
    have hqr := PhysicalCapCartesianTransition.overlap_reading
      R rim i hi l hR hε e heD C ho hc k hks hkr hqbase
    have hqr' : k (e (rev.symm q)) = toCartesian (R l) (rev.symm q) := hqr.2
    change capCoordinates (k (e (rev.symm q))) = _
    rw [hqr']
    have hcoords : capCoordinates (toCartesian (R l) (rev.symm q)) =
        HuberH3ReflectedCapSeamOrientation.reflectedCartesianTransition (R l) q := by
      rw [HuberH3ReflectedCapSeamOrientation.reflectedCartesianTransition_eq]
      have hrevpoint : rev.symm q = (q.1, -q.2) := by
        simp [rev, ThreeFamilySmoothAtlasReversedSeam.reverseBoundaryCoordinate]
      rw [hrevpoint]
      simp [ChartLinearCoordinates.capCoordinates, CartesianSeamInverse.toCartesian,
        PolarCoverGeometry.polarMap, RegularEndGraph.polarBase,
        Real.cos_neg, Real.sin_neg]
      ring
    exact hcoords
  have hlocal : T =ᶠ[𝓝 p]
      HuberH3ReflectedCapSeamOrientation.reflectedCartesianTransition (R l) := by
    filter_upwards [(a.symm.trans b).open_source.mem_nhds hp] with q hq
    exact hformula q hq
  have hderiv : fderiv ℝ T p = fderiv ℝ
      (HuberH3ReflectedCapSeamOrientation.reflectedCartesianTransition (R l)) p :=
    hlocal.fderiv_eq
  rw [hderiv]
  exact HuberH3ReflectedCapSeamOrientation.reflectedCartesianTransition_jacobian
    (R l) (by
      have hfirst := (heD hbase.1).1.2
      have hfirst' : p.1 < ε := by simpa [rev,
        ThreeFamilySmoothAtlasReversedSeam.reverseBoundaryCoordinate] using hfirst
      exact hfirst'.trans hε)

/-- Exact restricted charts transferred from the original source inherit its
positive transition signs pairwise. This is the old/old family case needed
when the attached selector retains the exact extended-chart readings. -/
theorem old_family_transitions_positive_of_exact_readings
    {E H M C O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [TopologicalSpace C]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (bE : Module.Basis (Fin 2) ℝ E) (bW : Module.Basis (Fin 2) ℝ Plane)
    (A : E ≃L[ℝ] Plane)
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (j : M → C) (hj : Function.Injective j)
    (centers : O → M)
    (orig : O → OpenPartialHomeomorph M Plane)
    (old : O → OpenPartialHomeomorph C Plane)
    (hOldTarget : ∀ o, (old o).target = (orig o).target)
    (hOldSource : ∀ o, (old o).source = j '' (orig o).source)
    (hOldRead : ∀ o x, x ∈ (orig o).source → old o (j x) = orig o x)
    (hOrigTarget : ∀ o, (orig o).target = A.symm ⁻¹'
      interior (extChartAt I (centers o)).target)
    (hOrigSymm : ∀ o, (orig o).symm = (extChartAt I (centers o)).symm ∘ A.symm)
    (hOrigSource : ∀ o, (orig o).source = (extChartAt I (centers o)).source ∩
      (extChartAt I (centers o)) ⁻¹' interior (extChartAt I (centers o)).target)
    (hOrig : ∀ o, (orig o : M → Plane) = A ∘ extChartAt I (centers o))
    (hcompat : ∀ o p, ContDiffOn ℝ ∞ ((old o).symm.trans (old p))
      ((old o).symm.trans (old p)).source) :
    ∀ o p (y : Plane), y ∈ ((old o).symm.trans (old p)).source →
      DifferentiableAt ℝ (fun x : Plane => old p ((old o).symm x)) y ∧
      0 < coordinateDeterminant bW bW
        (fderiv ℝ (fun x : Plane => old p ((old o).symm x)) y).toLinearMap := by
  intro o p y hy
  have hdiff : DifferentiableAt ℝ
      (fun x : Plane => old p ((old o).symm x)) y := by
    exact ((hcompat o p).contDiffAt
      (((old o).symm.trans (old p)).open_source.mem_nhds hy)).differentiableAt (by norm_num)
  have hdet := transferred_restricted_transition_det_pos
    I bE bW A hsource j hj (centers o) (centers p) (orig o) (orig p)
    (old o) (old p) (hOldTarget o) (hOldSource o) (hOldRead o)
    (hOldSource p) (hOldRead p) (hOrigTarget o) (hOrigSymm o)
    (hOrigSource p) (hOrig p) hy
  exact ⟨hdiff, hdet⟩

/-- The source orientation fixes the sign of the old-chart factor in a
reversed-seam-to-old transition. The remaining factor is the actual Fermi
seam map, whose positive determinant is an explicit geometric input. Exact
old-chart readings and the attached inclusion are retained. -/
theorem reversed_seam_old_transition_positive_of_factorization_mixed
    {E H M C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [TopologicalSpace C]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (bE : Module.Basis (Fin 2) ℝ E)
    (bSrc bW : Module.Basis (Fin 2) ℝ Plane)
    (A : E ≃L[ℝ] Plane)
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (j : M → C)
    (oldCenter seamCenter : M)
    (orig : OpenPartialHomeomorph M Plane)
    (old : OpenPartialHomeomorph C Plane)
    (hOldRead : ∀ x, x ∈ orig.source → old (j x) = orig x)
    (hOrigSource : orig.source = (extChartAt I oldCenter).source ∩
      (extChartAt I oldCenter) ⁻¹' interior (extChartAt I oldCenter).target)
    (hOrig : (orig : M → Plane) = A ∘ extChartAt I oldCenter)
    (F : Plane → M) (rev : Plane ≃L[ℝ] Plane) (S : Set Plane)
    (hSopen : IsOpen S)
    (hFsource : ∀ q ∈ S, F (rev q) ∈ orig.source)
    (hSeamChart : ∀ q ∈ S,
      F (rev q) ∈ (extChartAt I seamCenter).source)
    (hg : ∀ q, q ∈ S → DifferentiableAt ℝ
      (fun y => A (extChartAt I seamCenter (F (rev y)))) q)
    (hdetg : ∀ q, q ∈ S → 0 < coordinateDeterminant bSrc bW
      (fderiv ℝ (fun y => A (extChartAt I seamCenter (F (rev y)))) q).toLinearMap) :
    ∀ q, q ∈ S →
      DifferentiableAt ℝ (fun y => old (j (F (rev y)))) q ∧
      0 < coordinateDeterminant bSrc bW
        (fderiv ℝ (fun y => old (j (F (rev y)))) q).toLinearMap := by
  intro q hq
  let τ : E → E := fun x => extChartAt I oldCenter
    ((extChartAt I seamCenter).symm x)
  let T : Plane → Plane := fun y => A (τ (A.symm y))
  let g : Plane → Plane := fun y => A (extChartAt I seamCenter (F (rev y)))
  let f : Plane → Plane := fun y => old (j (F (rev y)))
  have hFsourceChart : F (rev q) ∈ (extChartAt I oldCenter).source := by
    rw [hOrigSource] at hFsource
    exact (hFsource q hq).1
  have hx : extChartAt I seamCenter (F (rev q)) ∈
      ((extChartAt I seamCenter).symm.trans (extChartAt I oldCenter)).source := by
    change extChartAt I seamCenter (F (rev q)) ∈
        (extChartAt I seamCenter).target ∧
          (extChartAt I seamCenter).symm (extChartAt I seamCenter (F (rev q))) ∈
            (extChartAt I oldCenter).source
    refine ⟨(extChartAt I seamCenter).map_source (hSeamChart q hq), ?_⟩
    rw [(extChartAt I seamCenter).left_inv (hSeamChart q hq)]
    exact hFsourceChart
  have hτdiff : DifferentiableAt ℝ τ (extChartAt I seamCenter (F (rev q))) :=
    (hsource seamCenter oldCenter _ hx).1
  have hsymm : A.symm (g q) = extChartAt I seamCenter (F (rev q)) := by
    simp [g]
  have hτdiff' : DifferentiableAt ℝ τ (A.symm (g q)) := by
    rw [hsymm]
    exact hτdiff
  have hτA : DifferentiableAt ℝ (fun y : Plane => τ (A.symm y)) (g q) :=
    hτdiff'.comp (g q) A.symm.differentiableAt
  have hTdiff : DifferentiableAt ℝ T (g q) := by
    change DifferentiableAt ℝ (fun y : Plane => A (τ (A.symm y))) (g q)
    exact A.differentiableAt.comp (g q) hτA
  have hTdet : 0 < coordinateDeterminant bW bW (fderiv ℝ T (g q)).toLinearMap := by
    have h := source_extended_transition_conjugate_det_pos I bE bW A hsource
      seamCenter oldCenter (extChartAt I seamCenter (F (rev q))) hx
    simpa [T, τ, g] using h
  have hcompdiff : DifferentiableAt ℝ (fun y : Plane => T (g y)) q :=
    hTdiff.comp q (by simpa [g] using hg q hq)
  have hdetcomp : 0 < coordinateDeterminant bSrc bW
      (fderiv ℝ (fun y : Plane => T (g y)) q).toLinearMap := by
    change 0 < coordinateDeterminant bSrc bW
      (fderiv ℝ (T ∘ g) q).toLinearMap
    exact coordinateDeterminant_fderiv_comp_pos_of_pos bSrc bW bW
      hTdiff (by simpa [g] using hg q hq) hTdet (hdetg q hq)
  have hlocal : f =ᶠ[𝓝 q] (fun y : Plane => T (g y)) := by
    filter_upwards [hSopen.mem_nhds hq] with y hy
    have hySource : F (rev y) ∈ orig.source := hFsource y hy
    have hread : old (j (F (rev y))) = A (extChartAt I oldCenter (F (rev y))) := by
      rw [hOldRead (F (rev y)) hySource]
      rw [hOrig]
      rfl
    change old (j (F (rev y))) =
      A (extChartAt I oldCenter
        ((extChartAt I seamCenter).symm
          (A.symm (A (extChartAt I seamCenter (F (rev y)))))))
    rw [A.symm_apply_apply,
      (extChartAt I seamCenter).left_inv (hSeamChart y hy)]
    exact hread
  have hfdiff : DifferentiableAt ℝ f q := hcompdiff.congr_of_eventuallyEq hlocal
  have hdetf : 0 < coordinateDeterminant bSrc bW (fderiv ℝ f q).toLinearMap := by
    rw [hlocal.fderiv_eq]
    exact hdetcomp
  exact ⟨hfdiff, hdetf⟩

/- Same-coordinate-basis specialization of the source/target-basis
factorization theorem. -/
theorem reversed_seam_old_transition_positive_of_factorization
    {E H M C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [TopologicalSpace C]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (bE : Module.Basis (Fin 2) ℝ E) (bW : Module.Basis (Fin 2) ℝ Plane)
    (A : E ≃L[ℝ] Plane)
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (j : M → C)
    (oldCenter seamCenter : M)
    (orig : OpenPartialHomeomorph M Plane)
    (old : OpenPartialHomeomorph C Plane)
    (hOldRead : ∀ x, x ∈ orig.source → old (j x) = orig x)
    (hOrigSource : orig.source = (extChartAt I oldCenter).source ∩
      (extChartAt I oldCenter) ⁻¹' interior (extChartAt I oldCenter).target)
    (hOrig : (orig : M → Plane) = A ∘ extChartAt I oldCenter)
    (F : Plane → M) (rev : Plane ≃L[ℝ] Plane) (S : Set Plane)
    (hSopen : IsOpen S)
    (hFsource : ∀ q ∈ S, F (rev q) ∈ orig.source)
    (hSeamChart : ∀ q ∈ S,
      F (rev q) ∈ (extChartAt I seamCenter).source)
    (hg : ∀ q, q ∈ S → DifferentiableAt ℝ
      (fun y => A (extChartAt I seamCenter (F (rev y)))) q)
    (hdetg : ∀ q, q ∈ S → 0 < coordinateDeterminant bW bW
      (fderiv ℝ (fun y => A (extChartAt I seamCenter (F (rev y)))) q).toLinearMap) :
    ∀ q, q ∈ S →
      DifferentiableAt ℝ (fun y => old (j (F (rev y)))) q ∧
      0 < coordinateDeterminant bW bW
        (fderiv ℝ (fun y => old (j (F (rev y)))) q).toLinearMap := by
  exact reversed_seam_old_transition_positive_of_factorization_mixed
    I bE bW bW A hsource j oldCenter seamCenter orig old hOldRead
    hOrigSource hOrig F rev S hSopen hFsource hSeamChart hg hdetg

/-- The old/seam factorization needs only one positive reference point when
the Fermi factor is smooth, nonsingular, and its overlap is preconnected. -/
theorem reversed_seam_old_transition_positive_of_connected_factorization
    {E H M C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [TopologicalSpace C]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (bE : Module.Basis (Fin 2) ℝ E) (bW : Module.Basis (Fin 2) ℝ Plane)
    (A : E ≃L[ℝ] Plane)
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (j : M → C)
    (oldCenter seamCenter : M)
    (orig : OpenPartialHomeomorph M Plane)
    (old : OpenPartialHomeomorph C Plane)
    (hOldRead : ∀ x, x ∈ orig.source → old (j x) = orig x)
    (hOrigSource : orig.source = (extChartAt I oldCenter).source ∩
      (extChartAt I oldCenter) ⁻¹' interior (extChartAt I oldCenter).target)
    (hOrig : (orig : M → Plane) = A ∘ extChartAt I oldCenter)
    (F : Plane → M) (rev : Plane ≃L[ℝ] Plane) (S : Set Plane)
    (hSopen : IsOpen S) (hS : IsPreconnected S)
    (hFsource : ∀ q ∈ S, F (rev q) ∈ orig.source)
    (hSeamChart : ∀ q ∈ S,
      F (rev q) ∈ (extChartAt I seamCenter).source)
    (hg : ContDiffOn ℝ 2
      (fun y => A (extChartAt I seamCenter (F (rev y)))) S)
    (gInv : Plane → Plane)
    (hgInvDiff : ∀ q, q ∈ S → DifferentiableAt ℝ gInv
      (A (extChartAt I seamCenter (F (rev q)))) )
    (hgLeftInv : ∀ q, q ∈ S →
      gInv (A (extChartAt I seamCenter (F (rev q)))) = q)
    {q₀ : Plane} (hq₀ : q₀ ∈ S)
    (hdetg₀ : 0 < coordinateDeterminant bW bW
      (fderiv ℝ (fun y => A (extChartAt I seamCenter (F (rev y)))) q₀).toLinearMap) :
    ∀ q, q ∈ S →
      DifferentiableAt ℝ (fun y => old (j (F (rev y)))) q ∧
      0 < coordinateDeterminant bW bW
        (fderiv ℝ (fun y => old (j (F (rev y)))) q).toLinearMap := by
  have hdetgNonzero : ∀ q, q ∈ S → coordinateDeterminant bW bW
      (fderiv ℝ (fun y => A (extChartAt I seamCenter (F (rev y)))) q).toLinearMap ≠ 0 := by
    intro q hq
    have hpointDiff : DifferentiableAt ℝ
        (fun y => A (extChartAt I seamCenter (F (rev y)))) q :=
      (hg.contDiffAt (hSopen.mem_nhds hq)).differentiableAt (by norm_num)
    have hleft : gInv ∘
        (fun y => A (extChartAt I seamCenter (F (rev y)))) =ᶠ[𝓝 q] id := by
      filter_upwards [hSopen.mem_nhds hq] with y hy
      simpa only [Function.comp_apply, id] using hgLeftInv y hy
    exact coordinateDeterminant_ne_zero_of_eventually_leftInverse
      bW hpointDiff (hgInvDiff q hq) hleft
  have hdetg : ∀ q, q ∈ S → 0 < coordinateDeterminant bW bW
      (fderiv ℝ (fun y => A (extChartAt I seamCenter (F (rev y)))) q).toLinearMap := by
    intro q hq
    exact positive_fderiv_det_on_preconnected bW hSopen hS
      (fun y => A (extChartAt I seamCenter (F (rev y)))) hg hdetgNonzero
      hq₀ hdetg₀ q hq
  have hpointDiff : ∀ q, q ∈ S → DifferentiableAt ℝ
      (fun y => A (extChartAt I seamCenter (F (rev y)))) q := by
    intro q hq
    exact (hg.contDiffAt (hSopen.mem_nhds hq)).differentiableAt (by norm_num)
  exact reversed_seam_old_transition_positive_of_factorization I bE bW A hsource
    j oldCenter seamCenter orig old hOldRead hOrigSource hOrig F rev S hSopen
    hFsource hSeamChart hpointDiff hdetg

/-- A positive one-sided determinant at a boundary point orients a smooth
local diffeomorphism on a connected open side. The inverse identity on the
open side supplies nonsingularity, so only the relative boundary sign is
needed as orientation data. -/
theorem positive_fderiv_det_on_preconnected_of_boundary_extension
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) {S left : Set V}
    (hSopen : IsOpen S) (hS : IsPreconnected S) (f finv : V → V)
    (hf : ContDiffOn ℝ 2 f S)
    (hfinv : ∀ x, x ∈ S → DifferentiableAt ℝ finv (f x))
    (hleftInv : ∀ x, x ∈ S → finv (f x) = x)
    {x₀ : V} (hx₀ : x₀ ∈ closure S)
    (hUnique : UniqueDiffWithinAt ℝ left x₀)
    (hfExt : ContDiffAt ℝ 2 f x₀)
    (hwithin : 0 < coordinateDeterminant b b
      (fderivWithin ℝ f left x₀).toLinearMap) :
    ∀ x, x ∈ S → DifferentiableAt ℝ f x ∧
      0 < coordinateDeterminant b b (fderiv ℝ f x).toLinearMap := by
  have hfull := (hfExt.differentiableAt (by norm_num)).hasFDerivAt
  have hwithinDeriv := hfull.hasFDerivWithinAt (s := left)
  have hderivEq : fderivWithin ℝ f left x₀ = fderiv ℝ f x₀ :=
    hwithinDeriv.fderivWithin hUnique
  have hpositive : 0 < coordinateDeterminant b b
      (fderiv ℝ f x₀).toLinearMap := by
    rw [← hderivEq]
    exact hwithin
  have hdetContinuous : Continuous fun L : V →L[ℝ] V =>
      coordinateDeterminant b b L.toLinearMap := by
    convert ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := V) using 1
    ext L
    simp [coordinateDeterminant, LinearMap.det_toMatrix]
  have hcont := hdetContinuous.continuousAt.comp
    (hfExt.continuousAt_fderiv (by norm_num))
  have hposNhds : {x | 0 < coordinateDeterminant b b
      (fderiv ℝ f x).toLinearMap} ∈ 𝓝 x₀ :=
    hcont (isOpen_Ioi.mem_nhds hpositive)
  obtain ⟨x₁, hx₁, hpositive₁⟩ :=
    (mem_closure_iff_nhds.mp hx₀) _ hposNhds
  have hnonzero : ∀ x, x ∈ S → coordinateDeterminant b b
      (fderiv ℝ f x).toLinearMap ≠ 0 := by
    intro x hx
    have hfdiff : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (hSopen.mem_nhds hx)).differentiableAt (by norm_num)
    have hleft : finv ∘ f =ᶠ[𝓝 x] id := by
      filter_upwards [hSopen.mem_nhds hx] with y hy
      simpa only [Function.comp_apply, id] using hleftInv y hy
    exact coordinateDeterminant_ne_zero_of_eventually_leftInverse
      b hfdiff (hfinv x hx) hleft
  have hpositiveOnS := positive_fderiv_det_on_preconnected b hSopen hS f hf
    hnonzero hpositive₁ hx₁
  intro x hx
  exact ⟨(hf.contDiffAt (hSopen.mem_nhds hx)).differentiableAt (by norm_num),
    hpositiveOnS x hx⟩

/-- The actual reversed-seam to old-chart transition is positive throughout
its connected overlap once the retained Fermi chart gives a positive
one-sided derivative at the seam. The source extended-chart orientation,
exact old-chart reading, and the Fermi chart's local inverse are explicit. -/
theorem reversed_seam_old_transition_positive_of_boundary_factorization
    {E H M C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [TopologicalSpace C]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (bE : Module.Basis (Fin 2) ℝ E) (bW : Module.Basis (Fin 2) ℝ Plane)
    (A : E ≃L[ℝ] Plane)
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (j : M → C)
    (oldCenter seamCenter : M)
    (orig : OpenPartialHomeomorph M Plane)
    (old : OpenPartialHomeomorph C Plane)
    (hOldRead : ∀ x, x ∈ orig.source → old (j x) = orig x)
    (hOrigSource : orig.source = (extChartAt I oldCenter).source ∩
      (extChartAt I oldCenter) ⁻¹' interior (extChartAt I oldCenter).target)
    (hOrig : (orig : M → Plane) = A ∘ extChartAt I oldCenter)
    (F : Plane → M) (rev : Plane ≃L[ℝ] Plane) (S left : Set Plane)
    (hSopen : IsOpen S) (hS : IsPreconnected S)
    (hFsource : ∀ q, q ∈ S → F (rev q) ∈ orig.source)
    (hSeamChart : ∀ q, q ∈ S → F (rev q) ∈ (extChartAt I seamCenter).source)
    (hg : ContDiffOn ℝ 2
      (fun y => A (extChartAt I seamCenter (F (rev y)))) S)
    (gInv : Plane → Plane)
    (hgInvDiff : ∀ q, q ∈ S → DifferentiableAt ℝ gInv
      (A (extChartAt I seamCenter (F (rev q)))) )
    (hgLeftInv : ∀ q, q ∈ S →
      gInv (A (extChartAt I seamCenter (F (rev q)))) = q)
    {q₀ : Plane} (hq₀ : q₀ ∈ closure S)
    (hUnique : UniqueDiffWithinAt ℝ left q₀)
    (hgExt : ContDiffAt ℝ 2
      (fun y => A (extChartAt I seamCenter (F (rev y)))) q₀)
    (hwithin : 0 < coordinateDeterminant bW bW
      (fderivWithin ℝ
        (fun y => A (extChartAt I seamCenter (F (rev y)))) left q₀).toLinearMap) :
    ∀ q, q ∈ S →
      DifferentiableAt ℝ (fun y => old (j (F (rev y)))) q ∧
      0 < coordinateDeterminant bW bW
        (fderiv ℝ (fun y => old (j (F (rev y)))) q).toLinearMap := by
  have hdetg := positive_fderiv_det_on_preconnected_of_boundary_extension
    bW hSopen hS
    (fun y => A (extChartAt I seamCenter (F (rev y)))) gInv hg
    hgInvDiff hgLeftInv hq₀ hUnique hgExt hwithin
  have hdiffg : ∀ q, q ∈ S → DifferentiableAt ℝ
      (fun y => A (extChartAt I seamCenter (F (rev y)))) q := by
    intro q hq
    exact (hg.contDiffAt (hSopen.mem_nhds hq)).differentiableAt (by norm_num)
  have hdetg' : ∀ q, q ∈ S → 0 < coordinateDeterminant bW bW
      (fderiv ℝ (fun y => A (extChartAt I seamCenter (F (rev y)))) q).toLinearMap := by
    intro q hq
    exact (hdetg q hq).2
  exact reversed_seam_old_transition_positive_of_factorization I bE bW A hsource
    j oldCenter seamCenter orig old hOldRead hOrigSource hOrig F rev S hSopen
    hFsource hSeamChart hdiffg hdetg'

/-- A one-sided positive determinant propagates across a connected open side
when nonsingularity is known directly. This version needs no chosen inverse
map on the whole overlap. -/
theorem positive_fderiv_det_on_preconnected_of_boundary_extension_of_nonsingular
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) {S left : Set V}
    (hSopen : IsOpen S) (hS : IsPreconnected S) (f : V → V)
    (hf : ContDiffOn ℝ 2 f S)
    (hnonsingular : ∀ x, x ∈ S → coordinateDeterminant b b
      (fderiv ℝ f x).toLinearMap ≠ 0)
    {x₀ : V} (hx₀ : x₀ ∈ closure S)
    (hUnique : UniqueDiffWithinAt ℝ left x₀)
    (hfExt : ContDiffAt ℝ 2 f x₀)
    (hwithin : 0 < coordinateDeterminant b b
      (fderivWithin ℝ f left x₀).toLinearMap) :
    ∀ x, x ∈ S → DifferentiableAt ℝ f x ∧
      0 < coordinateDeterminant b b (fderiv ℝ f x).toLinearMap := by
  have hfull := (hfExt.differentiableAt (by norm_num)).hasFDerivAt
  have hwithinDeriv := hfull.hasFDerivWithinAt (s := left)
  have hderivEq : fderivWithin ℝ f left x₀ = fderiv ℝ f x₀ :=
    hwithinDeriv.fderivWithin hUnique
  have hpositive : 0 < coordinateDeterminant b b
      (fderiv ℝ f x₀).toLinearMap := by
    rw [← hderivEq]
    exact hwithin
  have hdetContinuous : Continuous fun L : V →L[ℝ] V =>
      coordinateDeterminant b b L.toLinearMap := by
    convert ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := V) using 1
    ext L
    simp [coordinateDeterminant, LinearMap.det_toMatrix]
  have hcont := hdetContinuous.continuousAt.comp
    (hfExt.continuousAt_fderiv (by norm_num))
  have hposNhds : {x | 0 < coordinateDeterminant b b
      (fderiv ℝ f x).toLinearMap} ∈ 𝓝 x₀ :=
    hcont (isOpen_Ioi.mem_nhds hpositive)
  obtain ⟨x₁, hpositive₁, hx₁⟩ :=
    (mem_closure_iff_nhds.mp hx₀) _ hposNhds
  have hpositiveOnS := positive_fderiv_det_on_preconnected b hSopen hS f hf
    hnonsingular hx₁ hpositive₁
  intro x hx
  exact ⟨(hf.contDiffAt (hSopen.mem_nhds hx)).differentiableAt (by norm_num),
    hpositiveOnS x hx⟩

/-- The article boundary sign propagates through the actual seam/old
factorization when the source collar differential is known nonsingular on the
connected overlap. The inverse witness is not needed for that sign transfer. -/
theorem reversed_seam_old_transition_positive_of_boundary_factorization_of_nonsingular
    {E H M C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [TopologicalSpace C]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (bE : Module.Basis (Fin 2) ℝ E) (bW : Module.Basis (Fin 2) ℝ Plane)
    (A : E ≃L[ℝ] Plane)
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (j : M → C)
    (oldCenter seamCenter : M)
    (orig : OpenPartialHomeomorph M Plane)
    (old : OpenPartialHomeomorph C Plane)
    (hOldRead : ∀ x, x ∈ orig.source → old (j x) = orig x)
    (hOrigSource : orig.source = (extChartAt I oldCenter).source ∩
      (extChartAt I oldCenter) ⁻¹' interior (extChartAt I oldCenter).target)
    (hOrig : (orig : M → Plane) = A ∘ extChartAt I oldCenter)
    (F : Plane → M) (rev : Plane ≃L[ℝ] Plane) (S left : Set Plane)
    (hSopen : IsOpen S) (hS : IsPreconnected S)
    (hFsource : ∀ q, q ∈ S → F (rev q) ∈ orig.source)
    (hSeamChart : ∀ q, q ∈ S → F (rev q) ∈ (extChartAt I seamCenter).source)
    (hg : ContDiffOn ℝ 2
      (fun y => A (extChartAt I seamCenter (F (rev y)))) S)
    (hdetgNe : ∀ q, q ∈ S →
      coordinateDeterminant bW bW
        (fderiv ℝ (fun y => A (extChartAt I seamCenter (F (rev y)))) q).toLinearMap ≠ 0)
    {q₀ : Plane} (hq₀ : q₀ ∈ closure S)
    (hUnique : UniqueDiffWithinAt ℝ left q₀)
    (hgExt : ContDiffAt ℝ 2
      (fun y => A (extChartAt I seamCenter (F (rev y)))) q₀)
    (hwithin : 0 < coordinateDeterminant bW bW
      (fderivWithin ℝ
        (fun y => A (extChartAt I seamCenter (F (rev y)))) left q₀).toLinearMap) :
    ∀ q, q ∈ S →
      DifferentiableAt ℝ (fun y => old (j (F (rev y)))) q ∧
      0 < coordinateDeterminant bW bW
        (fderiv ℝ (fun y => old (j (F (rev y)))) q).toLinearMap := by
  let g : Plane → Plane := fun y => A (extChartAt I seamCenter (F (rev y)))
  have hdetg := positive_fderiv_det_on_preconnected_of_boundary_extension_of_nonsingular
    bW hSopen hS g hg hdetgNe hq₀ hUnique hgExt hwithin
  have hdiffg : ∀ q, q ∈ S → DifferentiableAt ℝ g q := by
    intro q hq
    exact (hg.contDiffAt (hSopen.mem_nhds hq)).differentiableAt (by norm_num)
  have hdetg' : ∀ q, q ∈ S → 0 < coordinateDeterminant bW bW
      (fderiv ℝ g q).toLinearMap := fun q hq => (hdetg q hq).2
  exact reversed_seam_old_transition_positive_of_factorization I bE bW A hsource
    j oldCenter seamCenter orig old hOldRead hOrigSource hOrig F rev S hSopen
    hFsource hSeamChart hdiffg hdetg'

/-- The inverse of a positively oriented smooth partial transition is also
positive. This removes the need to prove the opposite sign independently for
the same old/seam or cap/seam overlap. -/
theorem positive_partial_transition_symm_of_pos
    (b : Module.Basis (Fin 2) ℝ Plane)
    (e : OpenPartialHomeomorph Plane Plane)
    {y : Plane} (hy : y ∈ e.target)
    (hforward : DifferentiableAt ℝ (e : Plane → Plane) (e.symm y))
    (hinverse : DifferentiableAt ℝ (e.symm : Plane → Plane) y)
    (hdet : 0 < coordinateDeterminant b b
      (fderiv ℝ (e : Plane → Plane) (e.symm y)).toLinearMap) :
    DifferentiableAt ℝ (e.symm : Plane → Plane) y ∧
      0 < coordinateDeterminant b b
        (fderiv ℝ (e.symm : Plane → Plane) y).toLinearMap := by
  exact ⟨hinverse,
    coordinateDeterminant_fderiv_localInverse_pos_of_pos b b
      hforward hinverse (e.eventually_right_inverse hy) hdet⟩

/-- Assemble the six overlap classes of the installed reversed-seam atlas.
The old/old and both mixed seam classes carry their proved pointwise signs;
cap/cap and seam/seam carry their exact determinant-one calculations; and
old/cap is excluded by source disjointness. Smooth compatibility is kept as
an explicit premise for the actual installed family. -/
theorem positive_ext_chart_transitions_of_reversed_family_pairwise
    {O C S Z : Type*} [TopologicalSpace Z]
    (old : O → OpenPartialHomeomorph Z Plane)
    (cap : C → OpenPartialHomeomorph Z (WithLp 2 Plane))
    (seam : S → OpenPartialHomeomorph Plane Z)
    (hCover : ∀ z, (∃ o, z ∈ (old o).source) ∨
      (∃ c, z ∈ (cap c).source) ∨ ∃ s, z ∈ (seam s).target)
    (b : Module.Basis (Fin 2) ℝ Plane)
    (hb : b = Module.Basis.finTwoProd ℝ)
    (hOO : ∀ o p (y : Plane),
      y ∈ ((family old cap seam (.inl o)).symm.trans
        (family old cap seam (.inl p))).source →
      DifferentiableAt ℝ (fun x : Plane =>
        family old cap seam (.inl p) ((family old cap seam (.inl o)).symm x)) y ∧
      0 < coordinateDeterminant b b
        (fderiv ℝ (fun x : Plane =>
          family old cap seam (.inl p) ((family old cap seam (.inl o)).symm x)) y).toLinearMap)
    (hCapDisjoint : ∀ {c d : C}, c ≠ d →
      Disjoint (cap c).source (cap d).source)
    (hSeamDet : ∀ s t (y : Plane),
      y ∈ ((family old cap seam (.inr (.inr s))).symm.trans
        (family old cap seam (.inr (.inr t)))).source →
      coordinateDeterminant (Module.Basis.finTwoProd ℝ)
        (Module.Basis.finTwoProd ℝ)
        (fderiv ℝ (fun x : Plane =>
          family old cap seam (.inr (.inr t))
            ((family old cap seam (.inr (.inr s))).symm x)) y).toLinearMap = 1)
    (hOldCapDisjoint : ∀ o c,
      Disjoint (family old cap seam (.inl o)).source
        (family old cap seam (.inr (.inl c))).source)
    (hSeamOld : ∀ s o (y : Plane),
      y ∈ ((family old cap seam (.inr (.inr s))).symm.trans
        (family old cap seam (.inl o))).source →
      DifferentiableAt ℝ (fun x : Plane =>
        family old cap seam (.inl o)
          ((family old cap seam (.inr (.inr s))).symm x)) y ∧
      0 < coordinateDeterminant b b
        (fderiv ℝ (fun x : Plane =>
          family old cap seam (.inl o)
            ((family old cap seam (.inr (.inr s))).symm x)) y).toLinearMap)
    (hCapSeam : ∀ c s (y : Plane),
      y ∈ ((family old cap seam (.inr (.inl c))).symm.trans
        (family old cap seam (.inr (.inr s)))).source →
      DifferentiableAt ℝ (fun x : Plane =>
        family old cap seam (.inr (.inr s))
          ((family old cap seam (.inr (.inl c))).symm x)) y ∧
      0 < coordinateDeterminant b b
        (fderiv ℝ (fun x : Plane =>
          family old cap seam (.inr (.inr s))
            ((family old cap seam (.inr (.inl c))).symm x)) y).toLinearMap)
    (hCompat : ∀ i j, ContDiffOn ℝ ∞
      ((family old cap seam i).symm.trans (family old cap seam j))
      ((family old cap seam i).symm.trans (family old cap seam j)).source) :
    let cs := chartedSpace old cap seam hCover
    letI := cs
    PositiveExtChartTransitions (I := 𝓘(ℝ, Plane)) (M := Z) b := by
  subst b
  apply positive_ext_chart_transitions_of_family old cap seam hCover
    (Module.Basis.finTwoProd ℝ)
  intro i j y hy
  rcases i with o | c | s <;> rcases j with p | d | t
  · exact hOO o p y hy
  · have hpairs : y ∈ (family old cap seam (.inl o)).target ∧
        (family old cap seam (.inl o)).symm y ∈
          (family old cap seam (.inr (.inl d))).source := hy
    have hsource := (family old cap seam (.inl o)).map_target hpairs.1
    exact False.elim ((Set.disjoint_left.mp (hOldCapDisjoint o d))
      hsource hpairs.2)
  · let e := (family old cap seam (.inr (.inr t))).symm.trans
      (family old cap seam (.inl o))
    have hyTarget : y ∈ e.target := by
      simpa [e, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using hy
    have hsource : e.symm y ∈ e.source := e.map_target hyTarget
    have hforward : DifferentiableAt ℝ (e : Plane → Plane) (e.symm y) :=
      ((hCompat (.inr (.inr t)) (.inl o)).contDiffAt
        (e.open_source.mem_nhds hsource)).differentiableAt (by norm_num)
    have hinverse : DifferentiableAt ℝ (e.symm : Plane → Plane) y := by
      have h := (hCompat (.inl o) (.inr (.inr t))).contDiffAt
        (((family old cap seam (.inl o)).symm.trans
          (family old cap seam (.inr (.inr t)))).open_source.mem_nhds hy)
      exact h.differentiableAt (by norm_num)
    have hpositive := hSeamOld t o (e.symm y) hsource
    have hresult := positive_partial_transition_symm_of_pos
      (Module.Basis.finTwoProd ℝ) e hyTarget
      hforward hinverse hpositive.2
    change DifferentiableAt ℝ (fun x : Plane =>
        family old cap seam (.inr (.inr t))
          ((family old cap seam (.inl o)).symm x)) y ∧ _
    exact hresult
  · have hpairs : y ∈ (family old cap seam (.inr (.inl c))).target ∧
        (family old cap seam (.inr (.inl c))).symm y ∈
          (family old cap seam (.inl p)).source := hy
    have hsource := (family old cap seam (.inr (.inl c))).map_target hpairs.1
    exact False.elim ((Set.disjoint_left.mp (hOldCapDisjoint p c).symm)
      hsource hpairs.2)
  · have hdet := reversed_family_cap_cap_transition_determinant_one
      old cap seam hCapDisjoint hy
    have hdiff : DifferentiableAt ℝ
        ((family old cap seam (.inr (.inl c))).symm.trans
          (family old cap seam (.inr (.inl d)))) y :=
      ((hCompat (.inr (.inl c)) (.inr (.inl d))).contDiffAt
        (((family old cap seam (.inr (.inl c))).symm.trans
          (family old cap seam (.inr (.inl d)))).open_source.mem_nhds hy)).differentiableAt
            (by norm_num)
    change DifferentiableAt ℝ (fun x : Plane =>
        family old cap seam (.inr (.inl d))
          ((family old cap seam (.inr (.inl c))).symm x)) y ∧ _
    constructor
    · exact hdiff
    · change 0 < coordinateDeterminant (Module.Basis.finTwoProd ℝ)
        (Module.Basis.finTwoProd ℝ)
        (fderiv ℝ (fun x : Plane =>
          family old cap seam (.inr (.inl d))
            ((family old cap seam (.inr (.inl c))).symm x)) y).toLinearMap
      rw [hdet]
      norm_num
  · exact hCapSeam c t y hy
  · exact hSeamOld s p y hy
  · let e := (family old cap seam (.inr (.inl d))).symm.trans
      (family old cap seam (.inr (.inr s)))
    have hyTarget : y ∈ e.target := by
      simpa [e, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using hy
    have hsource : e.symm y ∈ e.source := e.map_target hyTarget
    have hforward : DifferentiableAt ℝ (e : Plane → Plane) (e.symm y) :=
      ((hCompat (.inr (.inl d)) (.inr (.inr s))).contDiffAt
        (e.open_source.mem_nhds hsource)).differentiableAt (by norm_num)
    have hinverse : DifferentiableAt ℝ (e.symm : Plane → Plane) y := by
      have h := (hCompat (.inr (.inr s)) (.inr (.inl d))).contDiffAt
        (((family old cap seam (.inr (.inr s))).symm.trans
          (family old cap seam (.inr (.inl d)))).open_source.mem_nhds hy)
      exact h.differentiableAt (by norm_num)
    have hpositive := hCapSeam d s (e.symm y) hsource
    have hresult := positive_partial_transition_symm_of_pos
      (Module.Basis.finTwoProd ℝ) e hyTarget
      hforward hinverse hpositive.2
    change DifferentiableAt ℝ (fun x : Plane =>
        family old cap seam (.inr (.inl d))
          ((family old cap seam (.inr (.inr s))).symm x)) y ∧ _
    exact hresult
  · have hdiff : DifferentiableAt ℝ
        ((family old cap seam (.inr (.inr s))).symm.trans
          (family old cap seam (.inr (.inr t)))) y :=
      ((hCompat (.inr (.inr s)) (.inr (.inr t))).contDiffAt
        (((family old cap seam (.inr (.inr s))).symm.trans
          (family old cap seam (.inr (.inr t)))).open_source.mem_nhds hy)).differentiableAt
            (by norm_num)
    change DifferentiableAt ℝ (fun x : Plane =>
        family old cap seam (.inr (.inr t))
          ((family old cap seam (.inr (.inr s))).symm x)) y ∧ _
    constructor
    · exact hdiff
    · change 0 < coordinateDeterminant (Module.Basis.finTwoProd ℝ)
        (Module.Basis.finTwoProd ℝ)
        (fderiv ℝ (fun x : Plane =>
          family old cap seam (.inr (.inr t))
            ((family old cap seam (.inr (.inr s))).symm x)) y).toLinearMap
      rw [hSeamDet s t y hy]
      norm_num

end SteklovLean.HuberH3ReversedSeamAtlasOrientation

section AxiomCheck
open SteklovLean.HuberH3ReversedSeamAtlasOrientation
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.coordinateDeterminant_ne_zero_of_eventually_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateDeterminant_ne_zero_of_eventually_leftInverse
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.coordinateDeterminant_ne_zero_of_smoothPartialEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateDeterminant_ne_zero_of_smoothPartialEquiv
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_smoothPartialEquiv_transition_of_one_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_smoothPartialEquiv_transition_of_one_point
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_smoothPartialEquiv_transition_of_boundary_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_smoothPartialEquiv_transition_of_boundary_extension
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_smoothPartialEquiv_transition_of_positive_within_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_smoothPartialEquiv_transition_of_positive_within_extension
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_of_continuous_nonzero_on_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_of_continuous_nonzero_on_preconnected
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_on_open_side_of_boundary_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_on_open_side_of_boundary_sign
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.continuousOn_coordinateDeterminant_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_coordinateDeterminant_fderiv
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_fderiv_det_on_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_fderiv_det_on_preconnected
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_fderivWithin_det_on_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_fderivWithin_det_on_preconnected
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_ext_chart_transitions_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_ext_chart_transitions_of_family
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_ext_chart_transitions_of_selected_positive_cap_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_ext_chart_transitions_of_selected_positive_cap_family
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.reversed_seam_seam_transition_determinant_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reversed_seam_seam_transition_determinant_one
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.reversed_family_cap_cap_transition_determinant_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reversed_family_cap_cap_transition_determinant_one
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.reversed_family_cap_seam_transition_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reversed_family_cap_seam_transition_positive
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.old_family_transitions_positive_of_exact_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms old_family_transitions_positive_of_exact_readings
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.reversed_seam_old_transition_positive_of_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reversed_seam_old_transition_positive_of_factorization
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.reversed_seam_old_transition_positive_of_connected_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reversed_seam_old_transition_positive_of_connected_factorization
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_fderiv_det_on_preconnected_of_boundary_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_fderiv_det_on_preconnected_of_boundary_extension
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.reversed_seam_old_transition_positive_of_boundary_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reversed_seam_old_transition_positive_of_boundary_factorization
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_fderiv_det_on_preconnected_of_boundary_extension_of_nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_fderiv_det_on_preconnected_of_boundary_extension_of_nonsingular
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.reversed_seam_old_transition_positive_of_boundary_factorization_of_nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reversed_seam_old_transition_positive_of_boundary_factorization_of_nonsingular
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_ext_chart_transitions_of_reversed_family_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_ext_chart_transitions_of_reversed_family_pairwise
/-- info: 'SteklovLean.HuberH3ReversedSeamAtlasOrientation.positive_partial_transition_symm_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_partial_transition_symm_of_pos
end AxiomCheck
