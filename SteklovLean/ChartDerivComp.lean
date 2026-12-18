module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ChartDeriv

@[expose] public section

/-!
# The derivative of the coordinate representation, in a fixed chart

`SteklovLean.ChartDeriv` identifies the differential of a function on a manifold with the Fréchet
derivative of its coordinate representation **at the centre of the chart**, where the chart frame
is the identity.  The closability argument needs the same identity at *nearby* points of one fixed
chart — a single chart has to serve a whole neighbourhood, since the Euclidean theorem is applied
once on a fixed piece of the model space.

That is the chain rule.  The inner map is the change of coordinates, whose derivative is Mathlib's
`tangentCoordChange`; the outer map is the coordinate representation in the chart at `p`, handled
as in `ChartDeriv`.  The composition is honest only where the two chart domains meet, so it is
performed on a neighbourhood within `range I` and then extended.

Everything here is stated **without a Riemannian metric in scope**: the equation is between real
numbers, and the metric instance on `TangentSpace` would create a diamond that breaks composition
of continuous linear maps.

## Main results

* `hasFDerivWithinAt_comp_chart` — the coordinate representation is differentiable within
  `range I`, with the derivative named.
* `fderivWithin_comp_chart_apply` — `∂ᵥ (f ∘ chart⁻¹) (chart p) = df_p (chartFrame p v)`.
-/

open Bundle Set Module Filter
open scoped Topology Manifold ContDiff

noncomputable section

namespace SteklovLean.ChartDerivComp

open SteklovLean

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]

/-- **The derivative of the coordinate representation in a fixed chart, at a nearby point.**  It is
the differential of `f` there, applied to the chart frame — which at the centre of the chart is the
identity, recovering `SteklovLean.ChartDeriv.mvfderiv_eq_fderivWithin`. -/
theorem hasFDerivWithinAt_comp_chart {f : M → ℝ} {x₀ p : M}
    (hp : p ∈ (chartAt H x₀).source) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    HasFDerivWithinAt (f ∘ (extChartAt I x₀).symm)
      ((mvfderiv I f p : E →L[ℝ] ℝ).comp (tangentCoordChange I x₀ p p))
      (range I) (extChartAt I x₀ p) := by
  have hpsrc : p ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  set y₀ : E := extChartAt I x₀ p with hy₀def
  have hy₀symm : (extChartAt I x₀).symm y₀ = p := (extChartAt I x₀).left_inv hpsrc
  have hy₀range : y₀ ∈ range I :=
    extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hpsrc)
  -- the neighbourhood on which the composition of charts is honest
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
  -- the inner map: the change of coordinates
  have hin : HasFDerivWithinAt ((extChartAt I p) ∘ (extChartAt I x₀).symm)
      (tangentCoordChange I x₀ p p) (range I) y₀ :=
    hasFDerivWithinAt_tangentCoordChange ⟨hpsrc, mem_extChartAt_source p⟩
  -- the outer map: the coordinate representation in the chart at `p`
  have hwritten : writtenInExtChartAt I 𝓘(ℝ, ℝ) p f = f ∘ (extChartAt I p).symm := by
    funext z
    simp [writtenInExtChartAt, chartAt_self_eq]
  have hout : HasFDerivWithinAt (f ∘ (extChartAt I p).symm)
      ((mvfderiv I f p : E →L[ℝ] ℝ)) (range I) (extChartAt I p p) := by
    have h1 := hf.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
    rw [hwritten] at h1
    have h2 : fderivWithin ℝ (f ∘ (extChartAt I p).symm) (range I) (extChartAt I p p)
        = (mvfderiv I f p : E →L[ℝ] ℝ) := by
      ext w
      exact (ChartDeriv.mvfderiv_eq_fderivWithin I hf w).symm
    rwa [h2] at h1
  -- compose
  have hmapsto : MapsTo ((extChartAt I p) ∘ (extChartAt I x₀).symm) s (range I) := by
    intro z hz
    exact extChartAt_target_subset_range p ((extChartAt I p).map_source (hsmem z hz))
  have hpt : ((extChartAt I p) ∘ (extChartAt I x₀).symm) y₀ = extChartAt I p p := by
    show (extChartAt I p) ((extChartAt I x₀).symm y₀) = extChartAt I p p
    rw [hy₀symm]
  have hcomp : HasFDerivWithinAt ((f ∘ (extChartAt I p).symm) ∘
      ((extChartAt I p) ∘ (extChartAt I x₀).symm))
      ((mvfderiv I f p : E →L[ℝ] ℝ).comp (tangentCoordChange I x₀ p p)) s y₀ := by
    refine HasFDerivWithinAt.comp y₀ ?_ (hin.mono inter_subset_left) hmapsto
    rw [hpt]
    exact hout
  -- the composite is the direct coordinate representation
  have hcongr : HasFDerivWithinAt (f ∘ (extChartAt I x₀).symm)
      ((mvfderiv I f p : E →L[ℝ] ℝ).comp (tangentCoordChange I x₀ p p)) s y₀ := by
    refine hcomp.congr (fun z hz ↦ ?_) ?_
    · show f ((extChartAt I x₀).symm z)
          = f ((extChartAt I p).symm ((extChartAt I p) ((extChartAt I x₀).symm z)))
      rw [(extChartAt I p).left_inv (hsmem z hz)]
    · show f ((extChartAt I x₀).symm y₀)
          = f ((extChartAt I p).symm ((extChartAt I p) ((extChartAt I x₀).symm y₀)))
      rw [(extChartAt I p).left_inv (hsmem y₀ hy₀s)]
  -- extend from the neighbourhood to `range I` and read off the derivative
  have hfinal : HasFDerivWithinAt (f ∘ (extChartAt I x₀).symm)
      ((mvfderiv I f p : E →L[ℝ] ℝ).comp (tangentCoordChange I x₀ p p)) (range I) y₀ :=
    hcongr.mono_of_mem_nhdsWithin hsnhds
  exact hfinal

/-- the same, read off as a `fderivWithin` applied to a vector -/
theorem fderivWithin_comp_chart_apply {f : M → ℝ} {x₀ p : M}
    (hp : p ∈ (chartAt H x₀).source) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (v : E) :
    fderivWithin ℝ (f ∘ (extChartAt I x₀).symm) (range I) (extChartAt I x₀ p) v
      = mvfderiv I f p (chartFrame I x₀ p v) := by
  have hpsrc : p ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hy₀range : extChartAt I x₀ p ∈ range I :=
    extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hpsrc)
  rw [(hasFDerivWithinAt_comp_chart I hp hf).fderivWithin (I.uniqueDiffOn _ hy₀range)]
  rfl

end SteklovLean.ChartDerivComp

section AxiomCheck
/-- info: 'SteklovLean.ChartDerivComp.fderivWithin_comp_chart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartDerivComp.fderivWithin_comp_chart_apply
end AxiomCheck
