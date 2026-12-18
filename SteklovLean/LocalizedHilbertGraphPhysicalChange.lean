module

public import SteklovLean.LocalizedHilbertGraph

@[expose] public section

/-!
# Isometric physical carrier transport for a localized Hilbert graph

An actual physical linear isometry intertwining the two localizations lifts
to a linear isometry of the full compatibility graphs. The local data are
unchanged. In applications the intertwining must be proved from real readings.
-/

noncomputable section

open Function

namespace SteklovLean.LocalizedHilbertGraph

variable {X X' G Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup X'] [InnerProductSpace ℝ X']
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (L : X →L[ℝ] Y) (L' : X' →L[ℝ] Y) (J : G →L[ℝ] Y)
  (I : X ≃ₗᵢ[ℝ] X') (hI : ∀ x, L' (I x) = L x)

/-- Transport only the physical slot, preserving its norm and all original local data. -/
def physicalEquiv : graph L J ≃ₗᵢ[ℝ] graph L' J := by
  let Z := I.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ G)
  refine {
    toFun := fun v ↦ ⟨Z v.1, ?_⟩
    invFun := fun v ↦ ⟨Z.symm v.1, ?_⟩
    left_inv := fun v ↦ Subtype.ext (Z.symm_apply_apply v.1)
    right_inv := fun v ↦ Subtype.ext (Z.apply_symm_apply v.1)
    map_add' := fun v w ↦ Subtype.ext (Z.map_add v.1 w.1)
    map_smul' := fun c v ↦ Subtype.ext (Z.map_smul c v.1)
    norm_map' := fun v ↦ Z.norm_map v.1 }
  · apply (mem_graph L' J _).mpr
    change L' (I v.1.fst) = J v.1.snd
    rw [hI]
    exact (mem_graph L J v.1).mp v.2
  · apply (mem_graph L J _).mpr
    change L (I.symm v.1.fst) = J v.1.snd
    rw [← hI, I.apply_symm_apply]
    exact (mem_graph L' J v.1).mp v.2

/-- The graph transport has exactly the prescribed physical reading. -/
theorem physical_physicalEquiv (v : graph L J) :
    physical L' J (physicalEquiv L L' J I hI v) = I (physical L J v) := rfl

/-- The original local Sobolev data are literally unchanged by this transport. -/
theorem localData_physicalEquiv (v : graph L J) :
    localData L' J (physicalEquiv L L' J I hI v) = localData L J v := rfl

end SteklovLean.LocalizedHilbertGraph

section AxiomCheck

/-- info: 'SteklovLean.LocalizedHilbertGraph.physicalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.physicalEquiv

/-- info: 'SteklovLean.LocalizedHilbertGraph.physical_physicalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.physical_physicalEquiv

/-- info: 'SteklovLean.LocalizedHilbertGraph.localData_physicalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertGraph.localData_physicalEquiv

end AxiomCheck
