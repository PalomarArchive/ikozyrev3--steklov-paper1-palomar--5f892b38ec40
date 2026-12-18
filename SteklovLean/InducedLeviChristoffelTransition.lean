module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CovariantHessianTransition
public import SteklovLean.ImmersionExtrinsicConnection
public import SteklovLean.RiemannianVolume

@[expose] public section

/-!
# Actual Levi--Civita Christoffel coefficients and their chart transition

This file reads a genuine bundled covariant derivative in a tangent-chart trivialization.  Its
Christoffel coefficient is the tensorial difference between that connection and the chart-flat
connection.  The inhomogeneous chart-transition law is then derived from the actual second
derivative of the extended coordinate change.
-/

noncomputable section

open Bundle Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.InducedLeviChristoffelTransition

open CovariantHessianTransition
open ImmersionCoordinates ImmersionLeviCivita ImmersionPullbackMetric
open ImmersionPointwiseSecondFundamentalForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]

/-- The tangent field whose coordinates in the chart based at `x` are the constant vector `w`.
Only its germ on the chart source is used. -/
def chartConstantField (x : M) (w : E) : (q : M) → TangentSpace I q :=
  fun q ↦ chartFrameFib I x q w

theorem chartConstantField_mdifferentiableAt (x p : M) (w : E)
    (hp : p ∈ (chartAt H x).source) :
    MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, chartConstantField (I := I) x w q⟩ : TangentBundle I M)) p := by
  let τ := trivializationAt E (TangentSpace I (M := M)) x
  apply (τ.mdifferentiableAt_section_iff I (chartConstantField (I := I) x w) hp).mpr
  apply mdifferentiableAt_const.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hp] with q hq
  have hframe : chartConstantField (I := I) x w q = τ.symmL ℝ q w := by
    exact DFunLike.congr_fun (chartFrame_eq_symmL I hq) w
  change ((τ ⟨q, chartConstantField (I := I) x w q⟩).2 : E) = w
  rw [hframe, ← τ.continuousLinearMapAt_apply_of_mem ℝ hq,
    τ.continuousLinearMapAt_symmL hq]

theorem trivializationCoords_chartConstantField (x p : M) (w : E)
    (hp : p ∈ (chartAt H x).source) :
    ChartConnection.trivializationCoords I x (chartConstantField (I := I) x w) p = w := by
  let τ := trivializationAt E (TangentSpace I (M := M)) x
  have hframe : chartConstantField (I := I) x w p = τ.symmL ℝ p w := by
    exact DFunLike.congr_fun (chartFrame_eq_symmL I hp) w
  change ((τ ⟨p, chartConstantField (I := I) x w p⟩).2 : E) = w
  rw [hframe, ← τ.continuousLinearMapAt_apply_of_mem ℝ hp,
    τ.continuousLinearMapAt_symmL hp]

theorem trivializationCoords_chartConstantField_eventually (x p : M) (w : E)
    (hp : p ∈ (chartAt H x).source) :
    ChartConnection.trivializationCoords I x (chartConstantField (I := I) x w) =ᶠ[𝓝 p]
      (fun _ ↦ w) := by
  filter_upwards [(chartAt H x).open_source.mem_nhds hp] with q hq
  exact trivializationCoords_chartConstantField (I := I) x q w hq

theorem flatOnTrivialization_chartConstantField_eq_zero (x p : M) (w : E)
    (hp : p ∈ (chartAt H x).source) :
    ChartConnection.flatOnTrivialization I x (chartConstantField (I := I) x w) p = 0 := by
  apply ContinuousLinearMap.ext
  intro V
  let X := tangentExtension (I := I) p V
  have hX : X p = V := tangentExtension_apply_self p V
  rw [← hX]
  rw [ChartConnection.flatOnTrivialization_apply_eq_symmL_mfderiv I x p
    (chartConstantField (I := I) x w) X
    (chartConstantField_mdifferentiableAt (I := I) x p w hp) hp]
  rw [(trivializationCoords_chartConstantField_eventually (I := I) x p w hp).mfderiv_eq,
    mfderiv_const]
  change (trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p (0 : E) = 0
  exact map_zero _

/-- At an interior overlap point, the ordinary first derivative used by the Hessian-transition
module is exactly Mathlib's tangent-bundle coordinate change. -/
theorem extCoordChangeFirst_eq_tangentCoordChange (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source) :
    extCoordChangeFirst (I := I) x x' y =
      tangentCoordChange I x' x ((extChartAt I x').symm y) := by
  let S := ((extChartAt I x').symm.trans (extChartAt I x)).source
  have hS : S ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  calc
    extCoordChangeFirst (I := I) x x' y =
        fderivWithin ℝ (↑(extChartAt I x) ∘ ↑(extChartAt I x').symm) S y := by
      exact (fderivWithin_of_mem_nhds hS).symm
    _ = tangentCoordChange I x' x ((extChartAt I x').symm y) :=
      fderivWithin_ext_coord_change_eq_tangentCoordChange I x x' (interior_subset hy)

/-- The constant frame field of the source chart has, at an overlap point, the coordinates
obtained by applying the actual first derivative of the coordinate change. -/
theorem chartConstantField_transition (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (w : E) :
    chartConstantField (I := I) x' w ((extChartAt I x').symm y) =
      chartConstantField (I := I) x (extCoordChangeFirst (I := I) x x' y w)
        ((extChartAt I x').symm y) := by
  let p := (extChartAt I x').symm y
  have hyS := interior_subset hy
  have hpx : p ∈ (extChartAt I x).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
    exact hyS.2
  have hpx' : p ∈ (extChartAt I x').source := by
    have hytarget : y ∈ (extChartAt I x').target := by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
      exact hyS.1
    exact (extChartAt I x').map_target hytarget
  change chartFrame I x' p w =
    chartFrame I x p (extCoordChangeFirst (I := I) x x' y w)
  rw [chartFrame_comp I hpx hpx', extCoordChangeFirst_eq_tangentCoordChange x x' hy]
  rfl

/-- The coordinate reading in the target chart of a source-chart constant field is the actual
first derivative of the coordinate change. -/
theorem trivializationCoords_chartConstantField_transition (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (w : E) :
    ChartConnection.trivializationCoords I x (chartConstantField (I := I) x' w)
        ((extChartAt I x').symm y) =
      extCoordChangeFirst (I := I) x x' y w := by
  let p := (extChartAt I x').symm y
  have hyS := interior_subset hy
  have hpx : p ∈ (chartAt H x).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
    have hpx' : p ∈ (extChartAt I x).source := hyS.2
    rwa [extChartAt_source] at hpx'
  simp only [ChartConnection.trivializationCoords]
  rw [chartConstantField_transition (I := I) x x' hy w]
  change ChartConnection.trivializationCoords I x
      (chartConstantField (I := I) x (extCoordChangeFirst (I := I) x x' y w)) p = _
  exact trivializationCoords_chartConstantField (I := I) x p _ hpx

/-- Vector-valued version of the fixed-chart differential dictionary.  Mathlib's scalar version
is `ChartDerivComp.hasFDerivWithinAt_comp_chart`; the proof is unchanged, but this form is needed
to differentiate tangent-frame coordinates. -/
theorem hasFDerivWithinAt_comp_chart_vector {f : M → E} {x₀ p : M}
    (hp : p ∈ (chartAt H x₀).source) (hf : MDifferentiableAt I 𝓘(ℝ, E) f p) :
    HasFDerivWithinAt (f ∘ (extChartAt I x₀).symm)
      ((mvfderiv I f p : E →L[ℝ] E).comp (tangentCoordChange I x₀ p p))
      (range I) (extChartAt I x₀ p) := by
  have hpsrc : p ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  set y₀ : E := extChartAt I x₀ p with hy₀def
  have hy₀symm : (extChartAt I x₀).symm y₀ = p := (extChartAt I x₀).left_inv hpsrc
  have hy₀range : y₀ ∈ range I :=
    extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hpsrc)
  set s : Set E := range I ∩ ((extChartAt I x₀).symm ⁻¹' (chartAt H p).source) with hsdef
  have hsnhds : s ∈ 𝓝[range I] y₀ :=
    inter_mem_nhdsWithin _ (extChartAt_preimage_mem_nhds' hpsrc
      ((chartAt H p).open_source.mem_nhds (mem_chart_source H p)))
  have hsmem : ∀ z ∈ s, (extChartAt I x₀).symm z ∈ (extChartAt I p).source := by
    intro z hz
    rw [extChartAt_source]
    exact hz.2
  have hy₀s : y₀ ∈ s := by
    refine ⟨hy₀range, ?_⟩
    show (extChartAt I x₀).symm y₀ ∈ (chartAt H p).source
    rw [hy₀symm]
    exact mem_chart_source H p
  have hin : HasFDerivWithinAt ((extChartAt I p) ∘ (extChartAt I x₀).symm)
      (tangentCoordChange I x₀ p p) (range I) y₀ :=
    hasFDerivWithinAt_tangentCoordChange ⟨hpsrc, mem_extChartAt_source p⟩
  have hwritten : writtenInExtChartAt I 𝓘(ℝ, E) p f = f ∘ (extChartAt I p).symm := by
    funext z
    simp [writtenInExtChartAt, chartAt_self_eq]
  have hout : HasFDerivWithinAt (f ∘ (extChartAt I p).symm)
      (mvfderiv I f p : E →L[ℝ] E) (range I) (extChartAt I p p) := by
    have h1 := hf.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
    rw [hwritten] at h1
    have h2 : fderivWithin ℝ (f ∘ (extChartAt I p).symm) (range I)
        (extChartAt I p p) = mvfderiv I f p := by
      apply ContinuousLinearMap.ext
      intro z
      show _ = (NormedSpace.fromTangentSpace (f p)).toContinuousLinearMap
        (mfderiv I 𝓘(ℝ, E) f p z)
      rw [hf.mfderiv, hwritten]
      rfl
    rwa [h2] at h1
  have hmapsto : MapsTo ((extChartAt I p) ∘ (extChartAt I x₀).symm) s (range I) := by
    intro z hz
    exact extChartAt_target_subset_range p ((extChartAt I p).map_source (hsmem z hz))
  have hpt : ((extChartAt I p) ∘ (extChartAt I x₀).symm) y₀ = extChartAt I p p := by
    show (extChartAt I p) ((extChartAt I x₀).symm y₀) = extChartAt I p p
    rw [hy₀symm]
  have hcomp : HasFDerivWithinAt ((f ∘ (extChartAt I p).symm) ∘
      ((extChartAt I p) ∘ (extChartAt I x₀).symm))
      ((mvfderiv I f p : E →L[ℝ] E).comp (tangentCoordChange I x₀ p p)) s y₀ := by
    refine HasFDerivWithinAt.comp y₀ ?_ (hin.mono inter_subset_left) hmapsto
    rw [hpt]
    exact hout
  have hcongr : HasFDerivWithinAt (f ∘ (extChartAt I x₀).symm)
      ((mvfderiv I f p : E →L[ℝ] E).comp (tangentCoordChange I x₀ p p)) s y₀ := by
    refine hcomp.congr (fun z hz ↦ ?_) ?_
    · show f ((extChartAt I x₀).symm z) =
          f ((extChartAt I p).symm ((extChartAt I p) ((extChartAt I x₀).symm z)))
      rw [(extChartAt I p).left_inv (hsmem z hz)]
    · show f ((extChartAt I x₀).symm y₀) =
          f ((extChartAt I p).symm ((extChartAt I p) ((extChartAt I x₀).symm y₀)))
      rw [(extChartAt I p).left_inv (hsmem y₀ hy₀s)]
  exact hcongr.mono_of_mem_nhdsWithin hsnhds

theorem trivializationCoords_chartConstantField_transition_eventually (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (w : E) :
    (fun z ↦ ChartConnection.trivializationCoords I x
        (chartConstantField (I := I) x' w) ((extChartAt I x').symm z)) =ᶠ[𝓝 y]
      (fun z ↦ extCoordChangeFirst (I := I) x x' z w) := by
  filter_upwards [isOpen_interior.mem_nhds hy] with z hz
  exact trivializationCoords_chartConstantField_transition (I := I) x x' hz w

section GenericConnection

/-- The target-chart flat derivative of a source-chart constant field is exactly the
inhomogeneous second-derivative term of the coordinate change. -/
theorem flatOnTrivialization_chartConstantField_transition (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I)) (v w : E) :
    (trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ
        ((extChartAt I x').symm y)
      (ChartConnection.flatOnTrivialization I x (chartConstantField (I := I) x' w)
        ((extChartAt I x').symm y)
        (chartConstantField (I := I) x' v ((extChartAt I x').symm y))) =
      extCoordChangeSecond (I := I) x x' y v w := by
  let p := (extChartAt I x').symm y
  let g : M → E := ChartConnection.trivializationCoords I x
    (chartConstantField (I := I) x' w)
  have hyS := interior_subset hy
  have hpx : p ∈ (chartAt H x).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
    have hpx' : p ∈ (extChartAt I x).source := hyS.2
    rwa [extChartAt_source] at hpx'
  have hpx' : p ∈ (chartAt H x').source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
    have hytarget : y ∈ (extChartAt I x').target := hyS.1
    have hp' := (extChartAt I x').map_target hytarget
    rwa [extChartAt_source] at hp'
  have hfield := chartConstantField_mdifferentiableAt (I := I) x' p w hpx'
  have hg : MDifferentiableAt I 𝓘(ℝ, E) g p :=
    ChartConnection.trivializationCoords_mdifferentiableAt I x p
      (chartConstantField (I := I) x' w) hfield hpx
  rw [ChartConnection.flatOnTrivialization_apply_eq_symmL_mfderiv I x p
    (chartConstantField (I := I) x' w) (chartConstantField (I := I) x' v)
    hfield hpx]
  change (trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p
      ((trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p
        (mvfderiv I g p (chartConstantField (I := I) x' v p))) = _
  rw [(trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt_symmL hpx]
  have hpsrc' : p ∈ (extChartAt I x').source := by rwa [extChartAt_source]
  have hycoord : extChartAt I x' p = y := by
    exact (extChartAt I x').right_inv hyS.1
  have hhas := hasFDerivWithinAt_comp_chart_vector (I := I) hpx' hg
  have hyint' : extChartAt I x' p ∈ interior (range I) := by rwa [hycoord]
  have hderiv := hhas.fderivWithin (I.uniqueDiffOn _ (interior_subset hyint'))
  have hEq := trivializationCoords_chartConstantField_transition_eventually
    (I := I) x x' hy w
  have hfderiv :
      fderiv ℝ (g ∘ (extChartAt I x').symm) y =
        fderiv ℝ (fun z ↦ extCoordChangeFirst (I := I) x x' z w) y := by
    exact hEq.fderiv_eq
  have hwithin :
      fderivWithin ℝ (g ∘ (extChartAt I x').symm) (range I) y =
        fderiv ℝ (g ∘ (extChartAt I x').symm) y := by
    exact fderivWithin_of_mem_nhds
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hyint) interior_subset)
  have happly := congrArg (fun L : E →L[ℝ] E ↦ L v) hderiv
  rw [hycoord, hwithin, hfderiv] at happly
  have hframe : tangentCoordChange I x' p p v =
      chartConstantField (I := I) x' v p := by
    rfl
  change (mvfderiv I g p : E →L[ℝ] E) (chartConstantField (I := I) x' v p) = _
  change _ = (mvfderiv I g p : E →L[ℝ] E) (tangentCoordChange I x' p p v) at happly
  rw [hframe] at happly
  exact happly.symm.trans (by rfl)

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-- The actual tensorial difference between a bundled connection and the flat connection in the
chart at `x`.  Outside the chart source Mathlib's local difference is defined to be zero. -/
def chartFlatDifference
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)) (x p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p :=
  (cov.isCovariantDerivativeOn (s := (chartAt H x).source)).difference
    (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I x) p

/-- The Christoffel coefficient of an actual bundled connection in the tangent trivialization
based at `x`, evaluated at `p`.  The first input is the differentiating direction and the second
is the differentiated vector. -/
def chartChristoffel
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)) (x p : M) :
    E →L[ℝ] E →L[ℝ] E :=
  let τ := trivializationAt E (TangentSpace I (M := M)) x
  let sx : E →L[ℝ] TangentSpace I p := τ.symmL ℝ p
  let cx : TangentSpace I p →L[ℝ] E := τ.continuousLinearMapAt ℝ p
  (ContinuousLinearMap.postcomp E cx).comp
    ((chartFlatDifference cov x p).flip.bilinearComp sx sx)

@[simp]
theorem chartChristoffel_apply
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)) (x p : M) (v w : E) :
    chartChristoffel cov x p v w =
      (trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p
        (chartFlatDifference cov x p
          ((trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p w)
          ((trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p v)) := by
  simp only [chartChristoffel, chartFlatDifference, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.postcomp_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.flip_apply]

/-- On the chart source, the Christoffel coefficient is the coordinate reading of the actual
connection applied to the chart-constant field; the chart-flat derivative of that field vanishes
by proof, not by a premise. -/
theorem chartChristoffel_apply_eq_connection
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)) (x p : M) (v w : E)
    (hp : p ∈ (chartAt H x).source) :
    chartChristoffel cov x p v w =
      (trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p
        (cov (chartConstantField (I := I) x w) p
          ((trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p v)) := by
  rw [chartChristoffel_apply]
  have hfield :
      (trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p w =
        chartConstantField (I := I) x w p := by
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hp) w).symm
  rw [hfield]
  unfold chartFlatDifference
  rw [IsCovariantDerivativeOn.difference_apply
    (cov.isCovariantDerivativeOn (s := (chartAt H x).source))
    (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I x) hp
    (chartConstantField_mdifferentiableAt (I := I) x p w hp)]
  rw [flatOnTrivialization_chartConstantField_eq_zero (I := I) x p w hp]
  simp

/-- Coordinates of an actual tangent vector transform by the genuine first derivative of the
extended chart transition. -/
theorem extCoordChangeFirst_trivializationCoords (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (z : TangentSpace I ((extChartAt I x').symm y)) :
    extCoordChangeFirst (I := I) x x' y
        ((trivializationAt E (TangentSpace I (M := M)) x').continuousLinearMapAt ℝ
          ((extChartAt I x').symm y) z) =
      (trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ
        ((extChartAt I x').symm y) z := by
  let p := (extChartAt I x').symm y
  let cx' := (trivializationAt E (TangentSpace I (M := M)) x').continuousLinearMapAt ℝ p
  let sx' := (trivializationAt E (TangentSpace I (M := M)) x').symmL ℝ p
  let cx := (trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p
  let sx := (trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p
  have hyS := interior_subset hy
  have hpx : p ∈ (chartAt H x).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
    have hpx' : p ∈ (extChartAt I x).source := hyS.2
    rwa [extChartAt_source] at hpx'
  have hpx' : p ∈ (chartAt H x').source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
    have hp' := (extChartAt I x').map_target hyS.1
    rwa [extChartAt_source] at hp'
  have hsource : sx' (cx' z) = z := by
    exact (trivializationAt E (TangentSpace I (M := M)) x').symmL_continuousLinearMapAt hpx' z
  have htransition : sx' (cx' z) = sx
      (extCoordChangeFirst (I := I) x x' y (cx' z)) := by
    have ht := chartConstantField_transition (I := I) x x' hy (cx' z)
    change chartFrame I x' p (cx' z) =
      chartFrame I x p (extCoordChangeFirst (I := I) x x' y (cx' z)) at ht
    rw [DFunLike.congr_fun (chartFrame_eq_symmL I hpx') (cx' z),
      DFunLike.congr_fun (chartFrame_eq_symmL I hpx)
        (extCoordChangeFirst (I := I) x x' y (cx' z))] at ht
    exact ht
  calc
    extCoordChangeFirst (I := I) x x' y (cx' z) =
        cx (sx (extCoordChangeFirst (I := I) x x' y (cx' z))) := by
      rw [(trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt_symmL hpx]
    _ = cx (sx' (cx' z)) := by rw [← htransition]
    _ = cx z := by rw [hsource]

/-- The Christoffel symbols read from any actual covariant derivative obey the inhomogeneous
transition law.  The second-derivative term is computed from the target-chart flat derivative,
not assumed. -/
theorem chartChristoffel_transform
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I)) :
    ChristoffelTransformAt (extCoordChangeFirst (I := I) x x' y)
      (extCoordChangeSecond (I := I) x x' y)
      (chartChristoffel cov x ((extChartAt I x').symm y))
      (chartChristoffel cov x' ((extChartAt I x').symm y)) := by
  intro v w
  let p := (extChartAt I x').symm y
  let sx' := (trivializationAt E (TangentSpace I (M := M)) x').symmL ℝ p
  let sx := (trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p
  let cx := (trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p
  have hyS := interior_subset hy
  have hpx : p ∈ (chartAt H x).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
    have hpx' : p ∈ (extChartAt I x).source := hyS.2
    rwa [extChartAt_source] at hpx'
  have hpx' : p ∈ (chartAt H x').source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
    have hp' := (extChartAt I x').map_target hyS.1
    rwa [extChartAt_source] at hp'
  have hw : chartConstantField (I := I) x' w p =
      chartConstantField (I := I) x (extCoordChangeFirst (I := I) x x' y w) p :=
    chartConstantField_transition (I := I) x x' hy w
  have hv : chartConstantField (I := I) x' v p =
      chartConstantField (I := I) x (extCoordChangeFirst (I := I) x x' y v) p :=
    chartConstantField_transition (I := I) x x' hy v
  have hsw : sx' w = chartConstantField (I := I) x' w p := by
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hpx') w).symm
  have hsv : sx' v = chartConstantField (I := I) x' v p := by
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hpx') v).symm
  have htw : sx (extCoordChangeFirst (I := I) x x' y w) =
      chartConstantField (I := I) x (extCoordChangeFirst (I := I) x x' y w) p := by
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hpx) _).symm
  have htv : sx (extCoordChangeFirst (I := I) x x' y v) =
      chartConstantField (I := I) x (extCoordChangeFirst (I := I) x x' y v) p := by
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hpx) _).symm
  have hmdiff := chartConstantField_mdifferentiableAt (I := I) x' p w hpx'
  rw [chartChristoffel_apply]
  rw [extCoordChangeFirst_trivializationCoords (I := I) x x' hy]
  rw [hsw, hsv]
  unfold chartFlatDifference
  rw [IsCovariantDerivativeOn.difference_apply
    (cov.isCovariantDerivativeOn (s := (chartAt H x').source))
    (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I x') hpx' hmdiff]
  rw [flatOnTrivialization_chartConstantField_eq_zero (I := I) x' p w hpx']
  simp only [sub_zero]
  have htarget := IsCovariantDerivativeOn.difference_apply
    (cov.isCovariantDerivativeOn (s := (chartAt H x).source))
    (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I x) hpx hmdiff
  have hflat := flatOnTrivialization_chartConstantField_transition
    (I := I) x x' hy hyint v w
  rw [chartChristoffel_apply]
  rw [htw, htv]
  rw [← hw, ← hv]
  unfold chartFlatDifference
  rw [htarget]
  rw [sub_apply, map_sub, hflat]
  abel

end GenericConnection

/-- The actual induced Levi--Civita Christoffel coefficient. -/
def inducedLeviChristoffel
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M] [IsManifold I ∞ M]
    (F : C2Immersion (M := M) I) (x p : M) : E →L[ℝ] E →L[ℝ] E :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  chartChristoffel (inducedLeviConnection F) x p

/-- The actual Christoffel coefficients of the induced Levi--Civita connection satisfy the
inhomogeneous transition law, with no coordinate-law premise. -/
theorem inducedLeviChristoffel_transform
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M] [IsManifold I ∞ M]
    (F : C2Immersion (M := M) I) (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I)) :
    ChristoffelTransformAt (extCoordChangeFirst (I := I) x x' y)
      (extCoordChangeSecond (I := I) x x' y)
      (inducedLeviChristoffel F x ((extChartAt I x').symm y))
      (inducedLeviChristoffel F x' ((extChartAt I x').symm y)) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  change ChristoffelTransformAt (extCoordChangeFirst (I := I) x x' y)
    (extCoordChangeSecond (I := I) x x' y)
    (chartChristoffel (inducedLeviConnection F) x ((extChartAt I x').symm y))
    (chartChristoffel (inducedLeviConnection F) x' ((extChartAt I x').symm y))
  exact chartChristoffel_transform (I := I) (inducedLeviConnection F) x x' hy hyint

/-- Paper-facing smooth overlap theorem: the corrected Hessian formed with the actual induced
Levi--Civita connection is tensorial across the project's extended charts.  In particular, the
caller supplies neither a Christoffel transition law nor any raw-second-derivative tensoriality
premise. -/
theorem correctedChartHessian_inducedLevi_ext_coord_change_of_mem_interior_source
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M] [IsManifold I ∞ M]
    (F : C2Immersion (M := M) I) (x x' : M) {u : M → ℝ}
    (hchart : ContDiff ℝ 2 (ClosableManifold.chartRep I x u))
    (hchart' : ContDiff ℝ 2 (ClosableManifold.chartRep I x' u)) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I)) :
    correctedChartHessian
        (fderiv ℝ (ClosableManifold.chartRep I x' u) y)
        (ChartLocalH2.chartSecondDerivative I x' u y)
        (inducedLeviChristoffel F x' ((extChartAt I x').symm y)) =
      pullbackBilinear (extCoordChangeFirst (I := I) x x' y)
        (correctedChartHessian
          (fderiv ℝ (ClosableManifold.chartRep I x u)
            (((extChartAt I x').symm.trans (extChartAt I x)) y))
          (ChartLocalH2.chartSecondDerivative I x u
            (((extChartAt I x').symm.trans (extChartAt I x)) y))
          (inducedLeviChristoffel F x ((extChartAt I x').symm y))) := by
  exact correctedChartHessian_ext_coord_change_of_mem_interior_source
    (I := I) x x' hchart hchart' hy hyint _ _
    (inducedLeviChristoffel_transform (I := I) F x x' hy hyint)

end SteklovLean.InducedLeviChristoffelTransition

section AxiomCheck

/-- info: 'SteklovLean.InducedLeviChristoffelTransition.flatOnTrivialization_chartConstantField_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedLeviChristoffelTransition.flatOnTrivialization_chartConstantField_transition

/-- info: 'SteklovLean.InducedLeviChristoffelTransition.chartChristoffel_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedLeviChristoffelTransition.chartChristoffel_transform

/-- info: 'SteklovLean.InducedLeviChristoffelTransition.inducedLeviChristoffel_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedLeviChristoffelTransition.inducedLeviChristoffel_transform

/-- info: 'SteklovLean.InducedLeviChristoffelTransition.correctedChartHessian_inducedLevi_ext_coord_change_of_mem_interior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedLeviChristoffelTransition.correctedChartHessian_inducedLevi_ext_coord_change_of_mem_interior_source

end AxiomCheck
