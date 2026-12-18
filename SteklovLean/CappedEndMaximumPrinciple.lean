module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SteklovLean.FlatDiskWeakMaximumPrinciple
public import SteklovLean.RegularEndPoleHarmonicIff

@[expose] public section

/-! # A bare topological-space capping scaffold for the end-puncture maximum principle

**Scope and limitations, read before the results.** This file does **not** prove a Riemannian weak
maximum principle, does **not** prove the removable-singularity extension of an arbitrary kernel
element across an end's puncture, and does **not** touch `normalization_unique`,
`PrincipalPartCorrectionData`, or any `PAPER1_ALIGNMENT.json` row. It is pure scaffolding: the
topology/case-split shape recommended by
`docs/agent-reports/normalization-unique-maxprinciple-scope.md` for row 11 (`finrank_Kdir`)'s
residual `normalization_unique` obligation, built so that a future wave can plug in (i) the
still-missing general Riemannian weak maximum principle at ordinary interior points, and (ii) the
still-missing removable-singularity extension of a kernel element across the puncture, without
redoing the topology bookkeeping.

That report's assessment (`normalization-unique-maxprinciple-scope.md`, section 2) is that a full
`IsManifold`/`ChartedSpace` instance on the capped space is very likely unnecessary: a bare
compact topological space, `IsCompact.exists_isMaxOn`/`exists_isMinOn`
(`Mathlib.Topology.Order.Compact`) plus a case-split at the capping point suffices. This file
implements exactly that shape, using Mathlib's `OnePoint M` (one-point compactification) as the
capped space rather than a bespoke `M ⊕ Unit` type: `OnePoint M` is unconditionally a
`CompactSpace` for any `TopologicalSpace M` (no properness or single-endedness hypothesis is
needed for *that* fact), and its added point `∞` is, by construction, never the image of a point
of `M` — in particular never a member of the coercion of any declared subset of `M`, so capping
never manufactures new boundary. (Whether `∞`'s neighbourhood filter matches the specific end's
tail filter, so that "continuous at `∞`" means the same thing as "extends across this one
puncture," is a fact about a *specific* function on a *specific* manifold, not about the
topological space `OnePoint M` itself; that correspondence is supplied at each call site by the
hypotheses of `pt_shares_value_of_isMaxOn` below, not derived here.)

The main deliverable is `eq_zero_of_capped_weak_maximum_principle`: given a continuous function on
`OnePoint M` that vanishes on a declared boundary set, together with (c) a "value-sharing" fact at
the capping point `∞` and (d) the analogous fact at every other point of `M` outside the boundary,
the function vanishes everywhere. Item (d) is left as an explicit hypothesis parameter — it is the
still-missing general Riemannian weak maximum principle, out of scope for this file by the task's
own instruction. Item (c) is discharged, not merely assumed, by `pt_shares_value_of_isMaxOn` /
`pt_shares_value_of_isMinOn`, which transport the already-built
`FlatDiskWeakMaximumPrinciple.exists_isMaxOn_sphere` / `exists_isMinOn_sphere` through an abstract
puncture chart into `M`, taking as their own explicit hypothesis only the fact that the function
*already* extends continuously and harmonically across the puncture in that chart — the
not-yet-built removable-singularity step for an arbitrary kernel element, which this file does not
attempt.
-/

noncomputable section

open Set Filter Topology
open scoped OnePoint

namespace SteklovLean.CappedEndMaximumPrinciple

/-! ## The capped space: `OnePoint M`, compact, with the capping point disjoint from any declared
boundary -/

section CappedSpace

variable {M : Type*} [TopologicalSpace M]

/-- The one-point-compactified space is compact, unconditionally (no properness or
single-endedness of `M` is needed for this fact alone). -/
theorem isCompact_capped_univ : IsCompact (Set.univ : Set (OnePoint M)) :=
  isCompact_univ

omit [TopologicalSpace M] in
/-- The point added by capping is never the coercion of a point of `M`, in particular never a
member of the coerced image of any declared subset of `M` (e.g. a physical boundary). This is the
whole "capping adds no new boundary point, `pt` is interior by construction" content available at
the bare-topological-space level: the added point is disjoint from anything already present in
`M`. The deeper fact — that a genuine end's puncture chart identifies a punctured neighbourhood of
`∞` with a flat punctured disk — is supplied separately, per call site, by
`RegularEndPoleHarmonicIff.exists_original_pole_harmonic_iff`; see the concrete section below. -/
theorem infty_notMem_coe_image (bdry : Set M) :
    (∞ : OnePoint M) ∉ ((↑) '' bdry : Set (OnePoint M)) :=
  OnePoint.infty_notMem_image_coe

section AxiomCheckCappedSpace

/-- info: 'SteklovLean.CappedEndMaximumPrinciple.isCompact_capped_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_capped_univ

/-- info: 'SteklovLean.CappedEndMaximumPrinciple.infty_notMem_coe_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms infty_notMem_coe_image

end AxiomCheckCappedSpace

end CappedSpace

/-! ## The case-split assembly theorem

Fully general over a bare topological space `M`: no manifold, Riemannian metric, or Laplacian
appears in this section at all. Hypotheses (c) and (d) are exactly the two "no strict interior
extremum" facts identified by the scoping report — one at the capping point, one everywhere else —
each phrased as "if this point is a global maximizer/minimizer, its value is already shared with
some point of the declared boundary." -/

section Assembly

variable {M : Type*} [TopologicalSpace M]

/-- **Capped weak maximum principle, assembly shape.** If `u : OnePoint M → ℝ` is continuous,
vanishes on a declared boundary set `bdry ⊆ M`, and both (c) a global maximizer/minimizer at the
capping point `∞` and (d) a global maximizer/minimizer at any other point of `M` outside `bdry`
already share their value with some point of `bdry`, then `u` vanishes everywhere on `OnePoint M`.

Hypotheses `hpt_max`/`hpt_min` (item (c)) are discharged, for a genuine end's puncture, by
`pt_shares_value_of_isMaxOn`/`pt_shares_value_of_isMinOn` below. Hypotheses `hint_max`/`hint_min`
(item (d)) are **not** discharged anywhere in this tree: they are exactly the still-missing general
Riemannian weak maximum principle at ordinary interior points, left as explicit parameters per this
task's scope. -/
theorem eq_zero_of_capped_weak_maximum_principle
    {u : OnePoint M → ℝ} {bdry : Set M}
    (hu_cont : Continuous u)
    (hu_bdry : ∀ b ∈ bdry, u (b : OnePoint M) = 0)
    (hpt_max : IsMaxOn u Set.univ (∞ : OnePoint M) →
      ∃ q : M, u (q : OnePoint M) = u (∞ : OnePoint M))
    (hpt_min : IsMinOn u Set.univ (∞ : OnePoint M) →
      ∃ q : M, u (q : OnePoint M) = u (∞ : OnePoint M))
    (hint_max : ∀ q : M, q ∉ bdry → IsMaxOn u Set.univ (q : OnePoint M) →
      ∃ b ∈ bdry, u (b : OnePoint M) = u (q : OnePoint M))
    (hint_min : ∀ q : M, q ∉ bdry → IsMinOn u Set.univ (q : OnePoint M) →
      ∃ b ∈ bdry, u (b : OnePoint M) = u (q : OnePoint M)) :
    ∀ x : OnePoint M, u x = 0 := by
  have hne : (Set.univ : Set (OnePoint M)).Nonempty := ⟨(∞ : OnePoint M), Set.mem_univ _⟩
  obtain ⟨xmax, -, hxmax⟩ :=
    isCompact_capped_univ.exists_isMaxOn hne hu_cont.continuousOn
  obtain ⟨xmin, -, hxmin⟩ :=
    isCompact_capped_univ.exists_isMinOn hne hu_cont.continuousOn
  have hshare_max : ∃ b ∈ bdry, u (b : OnePoint M) = u xmax := by
    rcases eq_or_ne xmax (∞ : OnePoint M) with hx | hx
    · subst hx
      obtain ⟨q, hq⟩ := hpt_max hxmax
      by_cases hqb : q ∈ bdry
      · exact ⟨q, hqb, hq⟩
      · have hqmax : IsMaxOn u Set.univ (q : OnePoint M) :=
          isMaxOn_iff.mpr (fun y hy => by rw [hq]; exact isMaxOn_iff.mp hxmax y hy)
        obtain ⟨b, hb, hbq⟩ := hint_max q hqb hqmax
        exact ⟨b, hb, hbq.trans hq⟩
    · obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.mp hx
      subst hq
      by_cases hqb : q ∈ bdry
      · exact ⟨q, hqb, rfl⟩
      · exact hint_max q hqb hxmax
  have hshare_min : ∃ b ∈ bdry, u (b : OnePoint M) = u xmin := by
    rcases eq_or_ne xmin (∞ : OnePoint M) with hx | hx
    · subst hx
      obtain ⟨q, hq⟩ := hpt_min hxmin
      by_cases hqb : q ∈ bdry
      · exact ⟨q, hqb, hq⟩
      · have hqmin : IsMinOn u Set.univ (q : OnePoint M) :=
          isMinOn_iff.mpr (fun y hy => by rw [hq]; exact isMinOn_iff.mp hxmin y hy)
        obtain ⟨b, hb, hbq⟩ := hint_min q hqb hqmin
        exact ⟨b, hb, hbq.trans hq⟩
    · obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.mp hx
      subst hq
      by_cases hqb : q ∈ bdry
      · exact ⟨q, hqb, rfl⟩
      · exact hint_min q hqb hxmin
  obtain ⟨bmax, hbmax, hbmaxeq⟩ := hshare_max
  obtain ⟨bmin, hbmin, hbmineq⟩ := hshare_min
  have hmax0 : u xmax = 0 := by rw [← hbmaxeq]; exact hu_bdry bmax hbmax
  have hmin0 : u xmin = 0 := by rw [← hbmineq]; exact hu_bdry bmin hbmin
  intro x
  have h1 : u x ≤ u xmax := isMaxOn_iff.mp hxmax x (Set.mem_univ x)
  have h2 : u xmin ≤ u x := isMinOn_iff.mp hxmin x (Set.mem_univ x)
  linarith

section AxiomCheckAssembly

/-- info: 'SteklovLean.CappedEndMaximumPrinciple.eq_zero_of_capped_weak_maximum_principle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_capped_weak_maximum_principle

end AxiomCheckAssembly

end Assembly

/-! ## Discharging the capping-point hypothesis via the flat-disk maximum principle

Still fully general over a bare topological space `M`: `p : OpenPartialHomeomorph M ℂ` only needs
`TopologicalSpace M` to be stated. The hypotheses `hv_eq`/`hv0`/`hv_cont`/`hv_harm` bundle exactly
the "already extends continuously and harmonically across the puncture" fact — the
removable-singularity content this file does not attempt to build for an arbitrary kernel
element. -/

section PuncturePropagation

variable {M : Type*} [TopologicalSpace M]

/-- If `p` identifies a punctured neighbourhood of the capping point `∞` with the punctured disk
`{z ≠ 0, ‖z‖ < ρ}` in `ℂ`, and some `v : ℂ → ℝ` already agrees with `u` transported through
`p.symm` off `0`, equals `u ∞` at `0`, and is already known to extend continuously and harmonically
across the puncture on a slightly smaller closed disk, then a global maximizer of `u` at `∞` is
also attained at some ordinary point of `M`.

The proof is: apply the already-built `FlatDiskWeakMaximumPrinciple.exists_isMaxOn_sphere` to `v`
on `Metric.closedBall 0 (ρ / 2)` to get a maximizer `x₀` of `v` on the sphere `‖z‖ = ρ / 2`; since
`v 0 = u ∞` is itself a global bound on `u` (hence on `v`), `x₀`'s value equals `v 0`, and
`p.symm x₀ ∈ M` is the desired point. -/
theorem pt_shares_value_of_isMaxOn
    {p : OpenPartialHomeomorph M ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hptarget : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < ρ})
    {u : OnePoint M → ℝ} {v : ℂ → ℝ}
    (hv_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) (ρ / 2), z ≠ 0 →
      v z = u ((p.symm z : M) : OnePoint M))
    (hv0 : v 0 = u (∞ : OnePoint M))
    (hv_cont : ContinuousOn v (Metric.closedBall (0 : ℂ) (ρ / 2)))
    (hv_harm : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) (ρ / 2))) :
    IsMaxOn u Set.univ (∞ : OnePoint M) → ∃ q : M, u (q : OnePoint M) = u (∞ : OnePoint M) := by
  intro hmax
  have hρ2 : (0 : ℝ) < ρ / 2 := by linarith
  obtain ⟨x₀, hx₀mem, hx₀max⟩ :=
    FlatDiskWeakMaximumPrinciple.exists_isMaxOn_sphere hρ2 hv_cont hv_harm
  have hx₀ne0 : x₀ ≠ 0 := by
    intro h0
    rw [h0, Metric.mem_sphere, dist_self] at hx₀mem
    exact absurd hx₀mem.symm hρ2.ne'
  have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (ρ / 2) := by
    simp [Metric.mem_closedBall, hρ2.le]
  have hle : v 0 ≤ v x₀ := isMaxOn_iff.mp hx₀max 0 h0mem
  have hx₀norm : ‖x₀‖ < ρ := by
    have hd : dist x₀ 0 = ρ / 2 := Metric.mem_sphere.mp hx₀mem
    have hnorm : ‖x₀‖ = ρ / 2 := by rwa [dist_eq_norm, sub_zero] at hd
    rw [hnorm]; linarith
  have hzmem : x₀ ∈ p.target := by rw [hptarget]; exact ⟨hx₀ne0, hx₀norm⟩
  refine ⟨p.symm x₀, ?_⟩
  have hux0 : u ((p.symm x₀ : M) : OnePoint M) = v x₀ :=
    (hv_eq x₀ (Metric.sphere_subset_closedBall hx₀mem) hx₀ne0).symm
  have h1 : u ((p.symm x₀ : M) : OnePoint M) ≤ u (∞ : OnePoint M) := isMaxOn_iff.mp hmax _ (Set.mem_univ _)
  rw [hux0] at h1 ⊢
  linarith [hle, hv0, h1]

/-- **Minimum** counterpart of `pt_shares_value_of_isMaxOn`, via
`FlatDiskWeakMaximumPrinciple.exists_isMinOn_sphere`. -/
theorem pt_shares_value_of_isMinOn
    {p : OpenPartialHomeomorph M ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hptarget : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < ρ})
    {u : OnePoint M → ℝ} {v : ℂ → ℝ}
    (hv_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) (ρ / 2), z ≠ 0 →
      v z = u ((p.symm z : M) : OnePoint M))
    (hv0 : v 0 = u (∞ : OnePoint M))
    (hv_cont : ContinuousOn v (Metric.closedBall (0 : ℂ) (ρ / 2)))
    (hv_harm : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) (ρ / 2))) :
    IsMinOn u Set.univ (∞ : OnePoint M) → ∃ q : M, u (q : OnePoint M) = u (∞ : OnePoint M) := by
  intro hmin
  have hρ2 : (0 : ℝ) < ρ / 2 := by linarith
  obtain ⟨x₀, hx₀mem, hx₀min⟩ :=
    FlatDiskWeakMaximumPrinciple.exists_isMinOn_sphere hρ2 hv_cont hv_harm
  have hx₀ne0 : x₀ ≠ 0 := by
    intro h0
    rw [h0, Metric.mem_sphere, dist_self] at hx₀mem
    exact absurd hx₀mem.symm hρ2.ne'
  have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (ρ / 2) := by
    simp [Metric.mem_closedBall, hρ2.le]
  have hge : v x₀ ≤ v 0 := isMinOn_iff.mp hx₀min 0 h0mem
  have hx₀norm : ‖x₀‖ < ρ := by
    have hd : dist x₀ 0 = ρ / 2 := Metric.mem_sphere.mp hx₀mem
    have hnorm : ‖x₀‖ = ρ / 2 := by rwa [dist_eq_norm, sub_zero] at hd
    rw [hnorm]; linarith
  have hzmem : x₀ ∈ p.target := by rw [hptarget]; exact ⟨hx₀ne0, hx₀norm⟩
  refine ⟨p.symm x₀, ?_⟩
  have hux0 : u ((p.symm x₀ : M) : OnePoint M) = v x₀ :=
    (hv_eq x₀ (Metric.sphere_subset_closedBall hx₀mem) hx₀ne0).symm
  have h1 : u (∞ : OnePoint M) ≤ u ((p.symm x₀ : M) : OnePoint M) := isMinOn_iff.mp hmin _ (Set.mem_univ _)
  rw [hux0] at h1 ⊢
  linarith [hge, hv0, h1]

section AxiomCheckPuncturePropagation

/-- info: 'SteklovLean.CappedEndMaximumPrinciple.pt_shares_value_of_isMaxOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pt_shares_value_of_isMaxOn

/-- info: 'SteklovLean.CappedEndMaximumPrinciple.pt_shares_value_of_isMinOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pt_shares_value_of_isMinOn

end AxiomCheckPuncturePropagation

end PuncturePropagation

/-! ## Specializing to the original end's pole chart

This section matches `RegularEndPoleHarmonicIff`'s own variable block exactly, so that its output
composes directly. `RegularEndPoleHarmonicIff.exists_original_pole_harmonic_iff D hE hminimal`
produces (among ~30 conjuncts) a chart `p` whose 22nd conjunct is literally
`p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹}` — exactly the shape `hptarget` above needs,
with `ρ := (targetRadius D)⁻¹`. `targetRadius_pos` below supplies the accompanying positivity fact
directly from `targetRadius`'s definition (`derivativeRadius D + 3 * valueConstant D`, with
`derivativeRadius D ≥ 1` and `valueConstant D ≥ 0`), independently of that theorem. -/

section OriginalEndInstance

open SteklovLean.ImmersionCoordinates SteklovLean.RegularEndCompactCore
open RegularEndConformalEmbedding RegularEndConjugateAsymptotics

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] in
/-- `targetRadius D` (hence its reciprocal) is strictly positive: `derivativeRadius D` is a `max`
whose first branch is itself `max (2 * D.R) 1 ≥ 1`, and `valueConstant D ≥ 0`
(`RegularEndConjugateAsymptotics.valueConstant_nonneg`). Proved directly from the definitions,
independently of `exists_original_pole_harmonic_iff`. -/
theorem targetRadius_pos (D : ExteriorRegularGraphEnd F) : 0 < targetRadius D := by
  have hR : (1 : ℝ) ≤ derivativeRadius D := by
    unfold derivativeRadius
    exact le_trans (le_max_right (2 * D.R) 1) (le_max_left _ _)
  have hK : (0 : ℝ) ≤ valueConstant D := valueConstant_nonneg D
  unfold targetRadius
  linarith

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] in
/-- **Concrete instantiation of `pt_shares_value_of_isMaxOn`** at the radius
`(targetRadius D)⁻¹` produced by `RegularEndPoleHarmonicIff.exists_original_pole_harmonic_iff`'s
`p.target` conjunct. The caller supplies that conjunct as `hptarget` (together with the
still-missing harmonic-extension data `hv_eq`/`hv0`/`hv_cont`/`hv_harm`, exactly as for the
abstract lemma); this corollary only removes the need to separately establish positivity of the
radius. -/
theorem pt_shares_value_of_isMaxOn_original_end
    (D : ExteriorRegularGraphEnd F) {p : OpenPartialHomeomorph M ℂ}
    (hptarget : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹})
    {u : OnePoint M → ℝ} {v : ℂ → ℝ}
    (hv_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) ((targetRadius D)⁻¹ / 2), z ≠ 0 →
      v z = u ((p.symm z : M) : OnePoint M))
    (hv0 : v 0 = u (∞ : OnePoint M))
    (hv_cont : ContinuousOn v (Metric.closedBall (0 : ℂ) ((targetRadius D)⁻¹ / 2)))
    (hv_harm : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) ((targetRadius D)⁻¹ / 2))) :
    IsMaxOn u Set.univ (∞ : OnePoint M) → ∃ q : M, u (q : OnePoint M) = u (∞ : OnePoint M) :=
  pt_shares_value_of_isMaxOn (inv_pos.mpr (targetRadius_pos D)) hptarget hv_eq hv0 hv_cont hv_harm

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] in
/-- **Minimum** counterpart of `pt_shares_value_of_isMaxOn_original_end`. -/
theorem pt_shares_value_of_isMinOn_original_end
    (D : ExteriorRegularGraphEnd F) {p : OpenPartialHomeomorph M ℂ}
    (hptarget : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹})
    {u : OnePoint M → ℝ} {v : ℂ → ℝ}
    (hv_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) ((targetRadius D)⁻¹ / 2), z ≠ 0 →
      v z = u ((p.symm z : M) : OnePoint M))
    (hv0 : v 0 = u (∞ : OnePoint M))
    (hv_cont : ContinuousOn v (Metric.closedBall (0 : ℂ) ((targetRadius D)⁻¹ / 2)))
    (hv_harm : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) ((targetRadius D)⁻¹ / 2))) :
    IsMinOn u Set.univ (∞ : OnePoint M) → ∃ q : M, u (q : OnePoint M) = u (∞ : OnePoint M) :=
  pt_shares_value_of_isMinOn (inv_pos.mpr (targetRadius_pos D)) hptarget hv_eq hv0 hv_cont hv_harm

section AxiomCheckOriginalEndInstance

/-- info: 'SteklovLean.CappedEndMaximumPrinciple.targetRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms targetRadius_pos

/-- info: 'SteklovLean.CappedEndMaximumPrinciple.pt_shares_value_of_isMaxOn_original_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pt_shares_value_of_isMaxOn_original_end

/-- info: 'SteklovLean.CappedEndMaximumPrinciple.pt_shares_value_of_isMinOn_original_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pt_shares_value_of_isMinOn_original_end

end AxiomCheckOriginalEndInstance

end OriginalEndInstance

end SteklovLean.CappedEndMaximumPrinciple
