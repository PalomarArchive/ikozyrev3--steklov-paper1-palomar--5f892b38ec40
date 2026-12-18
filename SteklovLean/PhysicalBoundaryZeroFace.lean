module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

/-!
# The boundary face of the two-dimensional half-space model

The zero face of `EuclideanHalfSpace 2` is explicitly homeomorphic to the
real line. This is the local topological model needed to obtain connected
boundary charts from the original surface atlas. Transferring the source
charts to the physical boundary remains a separate geometric step.
-/

noncomputable section
set_option autoImplicit false
open scoped Manifold

namespace SteklovLean.PhysicalBoundaryZeroFace

/-- The boundary face in the actual two-dimensional half-space chart model. -/
abbrev ZeroFace := {p : EuclideanHalfSpace 2 // p.1 0 = 0}

/-- A point of the model boundary with tangential coordinate `t`. -/
def point (t : ℝ) : ZeroFace :=
  ⟨⟨WithLp.toLp 2 ![(0 : ℝ), t], by simp⟩, by simp⟩

/-- The model boundary is a real line, by its second coordinate. -/
def homeoReal : ZeroFace ≃ₜ ℝ where
  toFun p := p.1.1 1
  invFun := point
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [point, p.property]
  right_inv t := by simp [point]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

/-- The boundary face has connected local neighborhoods. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace ZeroFace :=
  homeoReal.symm.locallyPathConnectedSpace

end SteklovLean.PhysicalBoundaryZeroFace

/-- info: 'SteklovLean.PhysicalBoundaryZeroFace.homeoReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryZeroFace.homeoReal

/-- info: 'SteklovLean.PhysicalBoundaryZeroFace.locallyPathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryZeroFace.locallyPathConnectedSpace
