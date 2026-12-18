module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.FlatDiskWeakMaximumPrinciple
public import SteklovLean.HarmonicPlaneRegularity

@[expose] public section

/-!
# Local strong maximum principle on an isometric Euclidean plane

The mean-value argument in `FlatDiskWeakMaximumPrinciple` is stated on `ℂ`.  This file transports
its local-constancy conclusion across a supplied real linear isometry.  In particular it applies
to the `EuclideanSpace ℝ (Fin 2)` coordinates produced by the physical harmonic-chart pipeline.
-/

noncomputable section

open Filter Metric Set
open scoped Topology

namespace SteklovLean.FlatPlaneStrongMaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A global maximum of a harmonic scalar on a Euclidean plane makes it locally constant. -/
theorem eventuallyEq_const_of_isMaxOn_univ
    (e : ℂ ≃ₗᵢ[ℝ] E) {u : E → ℝ} {p : E} {R : ℝ} (hR : 0 < R)
    (hu_cont : ContinuousOn u (closedBall p R))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (ball p R))
    (hmax : IsMaxOn u Set.univ p) :
    u =ᶠ[𝓝 p] Function.const E (u p) := by
  let x : ℂ := e.symm p
  have hepx : e x = p := e.apply_symm_apply p
  have hmaps_closed : MapsTo e (closedBall x R) (closedBall p R) := by
    intro z hz
    rw [mem_closedBall, ← hepx, e.dist_map]
    exact mem_closedBall.mp hz
  have hcont : ContinuousOn (u ∘ e) (closedBall x R) :=
    hu_cont.comp e.continuous.continuousOn hmaps_closed
  have hharm : InnerProductSpace.HarmonicOnNhd (u ∘ e) (ball x R) := by
    intro z hz
    apply HarmonicPlaneRegularity.harmonicAt_isometry e
    apply hu_harm
    rw [mem_ball, ← hepx, e.dist_map]
    exact mem_ball.mp hz
  have hcmax : IsMaxOn (u ∘ e) Set.univ x := by
    rw [isMaxOn_iff]
    intro z _
    change u (e z) ≤ u (e x)
    rw [hepx]
    exact isMaxOn_iff.mp hmax (e z) (Set.mem_univ _)
  have hc := FlatDiskWeakMaximumPrinciple.eventuallyEq_const_of_isMaxOn_univ
    hR hcont hharm hcmax
  have hc' : (u ∘ e) =ᶠ[𝓝 x] Function.const ℂ (u p) := by
    simpa only [Function.comp_apply, Function.const_apply, hepx] using hc
  have hback := e.symm.continuous.continuousAt.eventually hc'
  filter_upwards [hback] with q hq
  simpa [Function.comp_apply, Function.const_apply] using hq

/-- The corresponding local-constancy conclusion at a global minimum. -/
theorem eventuallyEq_const_of_isMinOn_univ
    (e : ℂ ≃ₗᵢ[ℝ] E) {u : E → ℝ} {p : E} {R : ℝ} (hR : 0 < R)
    (hu_cont : ContinuousOn u (closedBall p R))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (ball p R))
    (hmin : IsMinOn u Set.univ p) :
    u =ᶠ[𝓝 p] Function.const E (u p) := by
  have hmax : IsMaxOn (-u) Set.univ p := by
    rw [isMinOn_iff] at hmin
    rw [isMaxOn_iff]
    intro z hz
    simpa only [Pi.neg_apply, neg_le_neg_iff] using hmin z hz
  have hneg := eventuallyEq_const_of_isMaxOn_univ e hR hu_cont.neg hu_harm.neg hmax
  filter_upwards [hneg] with q hq
  simpa only [Pi.neg_apply, Function.const_apply, neg_inj] using hq

/-- Local strong maximum principle on an open subset of an isometric Euclidean plane. -/
theorem eventuallyEq_const_of_isMaxOn
    (e : ℂ ≃ₗᵢ[ℝ] E) {u : E → ℝ} {V : Set E} {p : E}
    (hV : IsOpen V) (hp : p ∈ V)
    (hu_harm : InnerProductSpace.HarmonicOnNhd u V)
    (hmax : IsMaxOn u V p) :
    u =ᶠ[𝓝 p] Function.const E (u p) := by
  let x : ℂ := e.symm p
  have hepx : e x = p := e.apply_symm_apply p
  have hxc : x ∈ e ⁻¹' V := by
    change e x ∈ V
    rw [hepx]
    exact hp
  have hharm : InnerProductSpace.HarmonicOnNhd (u ∘ e) (e ⁻¹' V) := by
    intro z hz
    exact HarmonicPlaneRegularity.harmonicAt_isometry e (hu_harm (e z) hz)
  have hcmax : IsMaxOn (u ∘ e) (e ⁻¹' V) x := by
    rw [isMaxOn_iff]
    intro z hz
    change u (e z) ≤ u (e x)
    rw [hepx]
    exact isMaxOn_iff.mp hmax (e z) hz
  have hc := FlatDiskWeakMaximumPrinciple.eventuallyEq_const_of_isMaxOn
    (hV.preimage e.continuous) hxc hharm hcmax
  have hc' : (u ∘ e) =ᶠ[𝓝 x] Function.const ℂ (u p) := by
    simpa only [Function.comp_apply, Function.const_apply, hepx] using hc
  have hback := e.symm.continuous.continuousAt.eventually hc'
  filter_upwards [hback] with q hq
  simpa [Function.comp_apply, Function.const_apply] using hq

/-- Local strong minimum principle on an open subset of an isometric Euclidean plane. -/
theorem eventuallyEq_const_of_isMinOn
    (e : ℂ ≃ₗᵢ[ℝ] E) {u : E → ℝ} {V : Set E} {p : E}
    (hV : IsOpen V) (hp : p ∈ V)
    (hu_harm : InnerProductSpace.HarmonicOnNhd u V)
    (hmin : IsMinOn u V p) :
    u =ᶠ[𝓝 p] Function.const E (u p) := by
  have hmax : IsMaxOn (-u) V p := by
    rw [isMinOn_iff] at hmin
    rw [isMaxOn_iff]
    intro z hz
    simpa only [Pi.neg_apply, neg_le_neg_iff] using hmin z hz
  have hneg := eventuallyEq_const_of_isMaxOn e hV hp hu_harm.neg hmax
  filter_upwards [hneg] with q hq
  simpa only [Pi.neg_apply, Function.const_apply, neg_inj] using hq

end SteklovLean.FlatPlaneStrongMaximumPrinciple

section AxiomCheck

/-- info: 'SteklovLean.FlatPlaneStrongMaximumPrinciple.eventuallyEq_const_of_isMaxOn_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatPlaneStrongMaximumPrinciple.eventuallyEq_const_of_isMaxOn_univ

/-- info: 'SteklovLean.FlatPlaneStrongMaximumPrinciple.eventuallyEq_const_of_isMinOn_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatPlaneStrongMaximumPrinciple.eventuallyEq_const_of_isMinOn_univ

/-- info: 'SteklovLean.FlatPlaneStrongMaximumPrinciple.eventuallyEq_const_of_isMaxOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatPlaneStrongMaximumPrinciple.eventuallyEq_const_of_isMaxOn

/-- info: 'SteklovLean.FlatPlaneStrongMaximumPrinciple.eventuallyEq_const_of_isMinOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatPlaneStrongMaximumPrinciple.eventuallyEq_const_of_isMinOn

end AxiomCheck
