module

public import SteklovLean.PhysicalBoundaryChartFace
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

/-!
# Local path-connectedness of the actual physical boundary

The boundary of the transported model used by the original exterior FBMS
is locally homeomorphic to an open subset of the zero face of the standard
half-space. The latter is a real line, hence locally path-connected.
-/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Manifold Set Filter
open scoped Manifold ContDiff Topology
open SteklovLean.PhysicalBoundaryChartFace
open SteklovLean.PhysicalBoundaryZeroFace

namespace SteklovLean.PhysicalBoundaryLocallyPathConnected

universe u

private theorem lpc_of_local_open {X : Type u} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ LocallyPathConnectedSpace U) :
    LocallyPathConnectedSpace X := by
  refine ⟨fun x => ?_⟩
  rw [hasBasis_self]
  intro S hS
  obtain ⟨U, hUopen, hxU, hUlpc⟩ := h x
  letI : LocallyPathConnectedSpace U := hUlpc
  have hpre : (Subtype.val : U → X) ⁻¹' S ∈ 𝓝 (⟨x, hxU⟩ : U) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hS
  obtain ⟨T, ⟨hTopen, hxT, hTpc⟩, hTS⟩ :=
    (isOpen_isPathConnected_basis (⟨x, hxU⟩ : U)).mem_iff.mp hpre
  refine ⟨Subtype.val '' T, ?_, ?_, ?_⟩
  · exact (hUopen.isOpenEmbedding_subtypeVal.isOpenMap T hTopen).mem_nhds
      ⟨_, hxT, rfl⟩
  · exact hTpc.image continuous_subtype_val
  · rintro y ⟨z, hzT, rfl⟩
    exact hTS hzT

public def faceOpenHomeo (U : Set (EuclideanHalfSpace 2)) :
    ↥{z : ZeroFace | z.1 ∈ U} ≃ₜ
    ↥({q : EuclideanHalfSpace 2 | q.1 0 = 0} ∩ U) where
  toFun z := ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
  invFun q := ⟨⟨q.1, q.2.1⟩, q.2.2⟩
  left_inv z := by cases z; rfl
  right_inv q := by cases q; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem faceOpen_lpc (U : Set (EuclideanHalfSpace 2)) (hU : IsOpen U) :
    LocallyPathConnectedSpace ↥({q : EuclideanHalfSpace 2 | q.1 0 = 0} ∩ U) := by
  letI : LocallyPathConnectedSpace ZeroFace := locallyPathConnectedSpace
  have hOpen : IsOpen {z : ZeroFace | z.1 ∈ U} := hU.preimage continuous_subtype_val
  letI : LocallyPathConnectedSpace ↥{z : ZeroFace | z.1 ∈ U} := hOpen.locallyPathConnectedSpace
  exact (faceOpenHomeo U).locallyPathConnectedSpace

public def boundaryOpenHomeo {M : Type*} [TopologicalSpace M] (B U : Set M) :
    ↥{b : B | b.1 ∈ U} ≃ₜ ↥(B ∩ U) where
  toFun b := ⟨b.1.1, ⟨b.1.2, b.2⟩⟩
  invFun p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (frame : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv frame) ∞ M]

/-- The entire physical boundary of the transported manifold model is locally
path-connected, with no geometric hypotheses beyond the actual smooth atlas. -/
theorem actualBoundary_lpc :
    LocallyPathConnectedSpace ((((𝓡∂ 2).transContinuousLinearEquiv frame).boundary M)) := by
  let B : Set M := ((𝓡∂ 2).transContinuousLinearEquiv frame).boundary M
  apply lpc_of_local_open
  intro b
  let x : M := b.1
  let U : Set B := {b | b.1 ∈ (chartAt (EuclideanHalfSpace 2) x).source}
  have hUopen : IsOpen U :=
    (chartAt (EuclideanHalfSpace 2) x).open_source.preimage continuous_subtype_val
  have hxU : b ∈ U := mem_chart_source (EuclideanHalfSpace 2) x
  have hTarget : LocallyPathConnectedSpace
      ↥({q : EuclideanHalfSpace 2 | q.1 0 = 0} ∩
        (chartAt (EuclideanHalfSpace 2) x).target) :=
    faceOpen_lpc _ (chartAt (EuclideanHalfSpace 2) x).open_target
  letI := hTarget
  have hSource : LocallyPathConnectedSpace
      ↥(B ∩ (chartAt (EuclideanHalfSpace 2) x).source) :=
    (boundaryChartHomeo frame x).symm.locallyPathConnectedSpace
  letI := hSource
  refine ⟨U, hUopen, hxU, ?_⟩
  exact (boundaryOpenHomeo B (chartAt (EuclideanHalfSpace 2) x).source).symm.locallyPathConnectedSpace

/-- An actual boundary-chart neighborhood is homeomorphic to an open
subset of the zero face, with no replacement of the transported boundary. -/
def boundaryChartFaceHomeo (x : M) :
    ↥{b : (((𝓡∂ 2).transContinuousLinearEquiv frame).boundary M) |
      b.1 ∈ (chartAt (EuclideanHalfSpace 2) x).source} ≃ₜ
    ↥{z : ZeroFace | z.1 ∈ (chartAt (EuclideanHalfSpace 2) x).target} :=
  (boundaryOpenHomeo _ _).trans
    ((boundaryChartHomeo frame x).trans
      (faceOpenHomeo (chartAt (EuclideanHalfSpace 2) x).target).symm)

end SteklovLean.PhysicalBoundaryLocallyPathConnected

/-- info: 'SteklovLean.PhysicalBoundaryLocallyPathConnected.actualBoundary_lpc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryLocallyPathConnected.actualBoundary_lpc

/-- info: 'SteklovLean.PhysicalBoundaryLocallyPathConnected.boundaryChartFaceHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryLocallyPathConnected.boundaryChartFaceHomeo
