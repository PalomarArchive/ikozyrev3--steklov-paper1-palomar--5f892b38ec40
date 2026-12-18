module

public import SteklovLean.HalfSpaceTraceLocality

@[expose] public section

/-! # Support of genuine weak Green first traces
The original Green-locality proof is independent of geometry and immersion.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
namespace SteklovLean.HalfSpaceGreenTraceSupport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTraceLocality

/-- Green's identity transfers the support of the actual first and second
fields to their boundary first trace. No classical boundary restriction is assumed. -/
theorem firstTrace_zero_off_closed {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Q : UpperGreenW22Data f J H) {K : Set CoordinatePlane} (hK : IsClosed K)
    (hJ : ∀ i, tsupport (J i) ⊆ K) (hH : ∀ i j, tsupport (H i j) ⊆ K) (i : Fin 2) :
    ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∉ K → Q.firstTrace i t = 0 := by
  apply trace_ae_eq_on_of_green
    (f' := fun _ : CoordinatePlane ↦ 0) (g' := fun _ : CoordinatePlane ↦ 0)
    (b' := fun _ : ℝ ↦ 0) (Q.firstTrace_memLp i) MemLp.zero'
    (fun φ hφ hφc ↦ by simpa only [ite_true] using Q.secondGreen i 0 φ hφ hφc)
    (fun φ _ _ ↦ by simp [boundaryPairing]) hK.isOpen_compl
  · exact .of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hJ i hm))
  · exact .of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hH i 0 hm))

end SteklovLean.HalfSpaceGreenTraceSupport

/-- info: 'SteklovLean.HalfSpaceGreenTraceSupport.firstTrace_zero_off_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenTraceSupport.firstTrace_zero_off_closed
