module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.ChartConstantFields
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

/-! # Literal first and second derivatives in actual coordinate fields -/

noncomputable section
open Bundle Manifold Filter
open scoped Bundle ContDiff Manifold Topology

namespace SteklovLean.ChartDirectionalDerivatives

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem first_reading (e : OpenPartialHomeomorph M G)
    (he : e.MDifferentiable I 𝓘(ℝ, G)) {p : M} (hp : p ∈ e.source)
    {f : M → ℝ} {u : G → ℝ} (hu : DifferentiableAt ℝ u (e p))
    (hf : f =ᶠ[𝓝 p] u ∘ e) (v : G) :
    mvfderiv I f p (ChartConstantFields.field I e v p) = fderiv ℝ u (e p) v := by
  have h := hf.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
  unfold mvfderiv
  rw [h, mfderiv_comp p hu.mdifferentiableAt (he.mdifferentiableAt hp),
    mfderiv_eq_fderiv]
  change fderiv ℝ u (e p)
    (mfderiv I 𝓘(ℝ, G) e p (ChartConstantFields.field I e v p)) = _
  rw [ChartConstantFields.derivative_field I e he hp]

theorem second_reading (e : OpenPartialHomeomorph M G)
    (he : e.MDifferentiable I 𝓘(ℝ, G)) {p : M} (hp : p ∈ e.source)
    {f : M → ℝ} {u : G → ℝ} (hu : ContDiffOn ℝ 2 u e.target)
    (hf : Set.EqOn f (u ∘ e) e.source) (v w : G) :
    mvfderiv I (fun q ↦ mvfderiv I f q (ChartConstantFields.field I e w q)) p
      (ChartConstantFields.field I e v p) =
        fderiv ℝ (fderiv ℝ u) (e p) v w := by
  have hloc : (fun q ↦ mvfderiv I f q (ChartConstantFields.field I e w q)) =ᶠ[𝓝 p]
      (fun y ↦ fderiv ℝ u y w) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    apply first_reading I e he hq
      ((hu.contDiffAt (e.open_target.mem_nhds (e.map_source hq))).differentiableAt
        (by norm_num))
    exact Filter.mem_of_superset (e.open_source.mem_nhds hq) (fun z hz ↦ hf hz)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) (e p) :=
    ((hu.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hw := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w (e p))
  rw [first_reading I e he hp hw.differentiableAt hloc v, hw.fderiv]
  simp

end SteklovLean.ChartDirectionalDerivatives

/-- info: 'SteklovLean.ChartDirectionalDerivatives.first_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartDirectionalDerivatives.first_reading

/-- info: 'SteklovLean.ChartDirectionalDerivatives.second_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartDirectionalDerivatives.second_reading
