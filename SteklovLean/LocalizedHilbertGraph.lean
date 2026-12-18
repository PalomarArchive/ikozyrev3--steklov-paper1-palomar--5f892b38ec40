module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

/-!
# A complete quadratic space of physical fields with local Hilbert data

A bounded physical localization and a bounded synthesis of local data define
a closed compatibility subspace of their quadratic product. Injective synthesis
makes its physical projection injective. A bounded left inverse to localization
controls the full graph norm by the local-data norm. The abstract hypotheses
are explicit and must be constructed in each geometric application.
-/

noncomputable section

open Function
open scoped Topology

namespace SteklovLean.LocalizedHilbertGraph

variable {X G Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (L : X →L[ℝ] Y) (J : G →L[ℝ] Y)

/-- Physical/local compatibility, as a closed subspace of the quadratic product. -/
def graph : Submodule ℝ (WithLp 2 (X × G)) :=
  (L.comp (WithLp.fstL 2 ℝ X G) - J.comp (WithLp.sndL 2 ℝ X G)).ker

/-- The compatibility subspace inherits the actual quadratic Hilbert structure. -/
instance innerProductSpace : InnerProductSpace ℝ (graph L J) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := WithLp 2 (X × G)) (graph L J)

/-- Membership is exactly equality of actual localization and actual synthesis. -/
theorem mem_graph (v : WithLp 2 (X × G)) : v ∈ graph L J ↔ L v.fst = J v.snd := by
  change (L v.fst - J v.snd = 0) ↔ L v.fst = J v.snd
  exact sub_eq_zero

/-- Compatibility is a closed condition in the quadratic ambient space. -/
theorem isClosed_graph : IsClosed (graph L J : Set (WithLp 2 (X × G))) :=
  ContinuousLinearMap.isClosed_ker _

/-- Complete physical and local Hilbert spaces give a complete compatibility space. -/
instance completeSpace [CompleteSpace X] [CompleteSpace G] : CompleteSpace (graph L J) :=
  (isClosed_graph L J).completeSpace_coe

/-- The actual physical field, with its inherited continuous linear inclusion. -/
def physical : graph L J →L[ℝ] X :=
  (WithLp.fstL 2 ℝ X G).comp (graph L J).subtypeL

/-- The uniquely constrained local Hilbert data. -/
def localData : graph L J →L[ℝ] G :=
  (WithLp.sndL 2 ℝ X G).comp (graph L J).subtypeL

/-- The two bounded projections satisfy the genuine compatibility equation. -/
theorem compatible (v : graph L J) : L (physical L J v) = J (localData L J v) :=
  (mem_graph L J v.1).mp v.2

/-- The norm is quadratic, with the physical energy and the local energy. -/
theorem norm_sq (v : graph L J) :
    ‖v‖ ^ 2 = ‖physical L J v‖ ^ 2 + ‖localData L J v‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 v.1

/-- Physical inclusion is a contraction for the actual graph norm. -/
theorem norm_physical_le (v : graph L J) : ‖physical L J v‖ ≤ ‖v‖ :=
  WithLp.norm_fst_le X v.1

/-- Local data projection is also a contraction. -/
theorem norm_localData_le (v : graph L J) : ‖localData L J v‖ ≤ ‖v‖ :=
  WithLp.norm_snd_le X v.1

/-- Injective local synthesis rules out additional data over the same physical field. -/
theorem physical_injective (hJ : Injective J) : Injective (physical L J) := by
  intro v w hvw
  apply Subtype.ext
  apply (WithLp.equiv 2 (X × G)).injective
  apply Prod.ext hvw
  exact hJ ((compatible L J v).symm.trans ((congrArg L hvw).trans (compatible L J w)))

/-- A physical field belongs precisely when it has compatible local Hilbert data. -/
theorem mem_range_physical (v : X) :
    v ∈ Set.range (physical L J) ↔ ∃ g : G, L v = J g := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨localData L J w, compatible L J w⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨WithLp.toLp 2 (v, g), (mem_graph L J _).mpr hg⟩, rfl⟩

variable {W : Type*} [NormedAddCommGroup W] [Module ℝ W]
  (V : W →L[ℝ] X) (D : W →L[ℝ] G) (hVD : ∀ w, L (V w) = J (D w))

/-- Compatible bounded physical and local operators lift to the complete graph.
No NormedSpace assumption is added to the original input module. -/
def lift : W →L[ℝ] graph L J :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ X G).symm.toContinuousLinearMap).comp (V.prod D)).codRestrict
    (graph L J) (fun w ↦ (mem_graph L J _).mpr (hVD w))

/-- Lifting preserves the actual physical operator. -/
theorem physical_lift (w : W) : physical L J (lift L J V D hVD w) = V w := rfl

/-- Lifting preserves exactly the prescribed local data. -/
theorem localData_lift (w : W) : localData L J (lift L J V D hVD w) = D w := rfl

/-- The lifted operator has the exact quadratic norm of its two inputs. -/
theorem norm_lift_sq (w : W) : ‖lift L J V D hVD w‖ ^ 2 = ‖V w‖ ^ 2 + ‖D w‖ ^ 2 :=
  norm_sq L J _

section MapLocal

variable {G' : Type*} [NormedAddCommGroup G'] [InnerProductSpace ℝ G']
  (J' : G' →L[ℝ] Y) (T : G' →L[ℝ] G) (hT : ∀ g, J (T g) = J' g)

/-- A compatible bounded change of local data preserves the physical field. -/
def mapLocal : graph L J' →L[ℝ] graph L J :=
  lift L J (physical L J') (T.comp (localData L J')) (fun v ↦
    (compatible L J' v).trans (hT (localData L J' v)).symm)

/-- Changing local data leaves the physical projection unchanged. -/
theorem physical_mapLocal (v : graph L J') :
    physical L J (mapLocal L J J' T hT v) = physical L J' v := rfl

/-- The new local data are exactly the given bounded transformation. -/
theorem localData_mapLocal (v : graph L J') :
    localData L J (mapLocal L J J' T hT v) = T (localData L J' v) := rfl

end MapLocal

/-- A bounded physical reconstruction makes the graph norm equivalent to
the local-data norm, with an explicit upper bound derived from actual operators. -/
theorem norm_sq_le_localData (R : Y →L[ℝ] X)
    (hR : R.comp L = ContinuousLinearMap.id ℝ X) (v : graph L J) :
    ‖v‖ ^ 2 ≤ ((‖R‖ * ‖J‖) ^ 2 + 1) * ‖localData L J v‖ ^ 2 := by
  have hr : R (L (physical L J v)) = physical L J v :=
    congrArg (fun T : X →L[ℝ] X ↦ T (physical L J v)) hR
  have hp : ‖physical L J v‖ ≤ (‖R‖ * ‖J‖) * ‖localData L J v‖ := by
    rw [← hr, compatible L J v]
    exact (R.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (J.le_opNorm _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [norm_sq L J v]
  nlinarith [hs]

end SteklovLean.LocalizedHilbertGraph

section AxiomCheck

/-- info: 'SteklovLean.LocalizedHilbertGraph.graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.graph

/-- info: 'SteklovLean.LocalizedHilbertGraph.mem_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.mem_graph

/-- info: 'SteklovLean.LocalizedHilbertGraph.isClosed_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.isClosed_graph

/-- info: 'SteklovLean.LocalizedHilbertGraph.completeSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.completeSpace

/-- info: 'SteklovLean.LocalizedHilbertGraph.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.physical

/-- info: 'SteklovLean.LocalizedHilbertGraph.localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.localData

/-- info: 'SteklovLean.LocalizedHilbertGraph.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.compatible

/-- info: 'SteklovLean.LocalizedHilbertGraph.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.norm_sq

/-- info: 'SteklovLean.LocalizedHilbertGraph.norm_physical_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.norm_physical_le

/-- info: 'SteklovLean.LocalizedHilbertGraph.norm_localData_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.norm_localData_le

/-- info: 'SteklovLean.LocalizedHilbertGraph.physical_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.physical_injective

/-- info: 'SteklovLean.LocalizedHilbertGraph.mem_range_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.mem_range_physical

/-- info: 'SteklovLean.LocalizedHilbertGraph.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.lift

/-- info: 'SteklovLean.LocalizedHilbertGraph.physical_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.physical_lift

/-- info: 'SteklovLean.LocalizedHilbertGraph.localData_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.localData_lift

/-- info: 'SteklovLean.LocalizedHilbertGraph.norm_lift_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.norm_lift_sq

/-- info: 'SteklovLean.LocalizedHilbertGraph.norm_sq_le_localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.norm_sq_le_localData

/-- info: 'SteklovLean.LocalizedHilbertGraph.innerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.innerProductSpace

/-- info: 'SteklovLean.LocalizedHilbertGraph.mapLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.mapLocal

/-- info: 'SteklovLean.LocalizedHilbertGraph.physical_mapLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.physical_mapLocal

/-- info: 'SteklovLean.LocalizedHilbertGraph.localData_mapLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.localData_mapLocal

end AxiomCheck
