module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

/-!
# Compactness of uniformly bounded Lipschitz families

This packages the Arzelà--Ascoli step needed for the low-frequency half of Rellich compactness.
On a compact source, a uniformly bounded family of bounded continuous functions with a common
Lipschitz constant has compact closure in the uniform norm, provided the target is finite
dimensional.
-/

open Metric Set
open scoped BoundedContinuousFunction Topology

noncomputable section

namespace SteklovLean.BoundedLipschitzCompact

variable {X F : Type*} [PseudoMetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The uniformly bounded members of a common Lipschitz class. -/
def family (B C : ℝ) : Set (X →ᵇ F) :=
  {f | ‖f‖ ≤ B ∧ LipschitzWith (Real.toNNReal (max C 0)) f}

private theorem family_range (B C : ℝ) (f : X →ᵇ F) (x : X)
    (hf : f ∈ family B C) : f x ∈ closedBall (0 : F) (max B 0) := by
  rw [mem_closedBall, dist_zero_right]
  exact (f.norm_coe_le_norm x).trans (hf.1.trans (le_max_left _ _))

private theorem family_equicontinuous (B C : ℝ) :
    Equicontinuous ((↑) : family (X := X) (F := F) B C → X → F) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let L : ℝ := max C 0
  have hL0 : 0 ≤ L := by exact le_max_right C 0
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨ε / (L + 1), div_pos hε hL1, ?_⟩
  intro y hy f
  have hLip := f.2.2.dist_le_mul x y
  have hL : L < L + 1 := lt_add_one L
  change dist (f.1 x) (f.1 y) ≤ (Real.toNNReal (max C 0) : ℝ) * dist x y at hLip
  rw [Real.coe_toNNReal _ (le_max_right C 0)] at hLip
  calc
    dist (f.1 x) (f.1 y) ≤ L * dist x y := by simpa only [L] using hLip
    _ ≤ L * (ε / (L + 1)) :=
      mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hy.le) hL0
    _ < (L + 1) * (ε / (L + 1)) :=
      mul_lt_mul_of_pos_right hL (div_pos hε hL1)
    _ = ε := by field_simp [hL1.ne']

/-- A uniformly bounded family with a common Lipschitz constant is relatively compact in the
uniform norm on a compact source. -/
theorem isCompact_closure_family (B C : ℝ) :
    IsCompact (closure (family (X := X) (F := F) B C)) := by
  apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : F) (max B 0))
    (isCompact_closedBall (0 : F) (max B 0)) (family B C)
  · exact family_range B C
  · exact family_equicontinuous B C

end SteklovLean.BoundedLipschitzCompact

section AxiomCheck

/-- info: 'SteklovLean.BoundedLipschitzCompact.isCompact_closure_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundedLipschitzCompact.isCompact_closure_family

end AxiomCheck
