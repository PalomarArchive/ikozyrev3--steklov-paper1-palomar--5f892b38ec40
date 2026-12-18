module

public import SteklovLean.HalfSpaceGreenSmoothSequence
public import SteklovLean.HalfSpaceTraceLocality

@[expose] public section

/-! # Smooth approximation retaining the original weak Green traces

The existing extension and Meyers--Serrin sequence converges in all seven
interior slots. Boundary completeness and uniqueness of the normal Green
identity identify its three boundary limits with the original data.
No approximation or boundary convergence is assumed.
-/

noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace SteklovLean.HalfSpaceGreenFullApproximation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceGreenDensityTransfer HalfSpaceBoundaryLimits HalfSpaceTraceLocality

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- A compact genuine Green jet admits a full smooth approximation with
exactly its original value and first-derivative trace representatives. -/
theorem exists_approx (G : UpperGreenW22Data f g h)
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      f x = 0 ∧ (∀ i, g i x = 0) ∧ ∀ i j, h i j x = 0) :
    ∃ A : UpperHalfW22Approx f g h,
      A.valueTrace = G.valueTrace ∧ A.firstTrace = G.firstTrace := by
  obtain ⟨v, hv, hc, h₀, h₁, h₂⟩ :=
    HalfSpaceGreenSmoothSequence.exists_smooth_sequence G hK hz
  let B : InteriorApprox f g h :=
    ⟨v, hv, hc, G.value_memLp, G.first_memLp, G.second_memLp, h₀, h₁, h₂⟩
  let Q := HalfSpaceBoundaryLimits.toUpperGreenW22Data B
  have he₀ : Q.valueTrace =ᵐ[volume] G.valueTrace := by
    have he := trace_ae_eq_on_of_green Q.valueTrace_memLp G.valueTrace_memLp
      (fun φ hφ hc ↦ by simpa only [ite_true] using Q.firstGreen 0 φ hφ hc)
      (fun φ hφ hc ↦ by simpa only [ite_true] using G.firstGreen 0 φ hφ hc)
      (U := univ) isOpen_univ
      (Eventually.of_forall fun _ _ ↦ rfl) (Eventually.of_forall fun _ _ ↦ rfl)
    exact he.mono fun t ht ↦ ht (mem_univ _)
  have he₁ (i : Fin 2) : Q.firstTrace i =ᵐ[volume] G.firstTrace i := by
    have he := trace_ae_eq_on_of_green (Q.firstTrace_memLp i) (G.firstTrace_memLp i)
      (fun φ hφ hc ↦ by simpa only [ite_true] using Q.secondGreen i 0 φ hφ hc)
      (fun φ hφ hc ↦ by simpa only [ite_true] using G.secondGreen i 0 φ hφ hc)
      (U := univ) isOpen_univ
      (Eventually.of_forall fun _ _ ↦ rfl) (Eventually.of_forall fun _ _ ↦ rfl)
    exact he.mono fun t ht ↦ ht (mem_univ _)
  let A₀ := HalfSpaceBoundaryLimits.toUpperHalfW22Approx B
  refine ⟨{ A₀ with
    valueTrace := G.valueTrace
    firstTrace := G.firstTrace
    valueTrace_memLp := G.valueTrace_memLp
    firstTrace_memLp := G.firstTrace_memLp
    tendsto_valueTrace := ?_
    tendsto_firstTrace := ?_ }, rfl, rfl⟩
  · refine A₀.tendsto_valueTrace.congr fun n ↦ congrArg ENNReal.toReal ?_
    apply eLpNorm_congr_ae
    exact he₀.mono fun t ht ↦ congrArg (fun b ↦ v n (boundaryPoint t) - b) ht
  · intro i
    refine (A₀.tendsto_firstTrace i).congr fun n ↦ congrArg ENNReal.toReal ?_
    apply eLpNorm_congr_ae
    exact (he₁ i).mono fun t ht ↦
      congrArg (fun b ↦ fderiv ℝ (v n) (boundaryPoint t) (coordinateAxis i) - b) ht

end SteklovLean.HalfSpaceGreenFullApproximation

/-- info: 'SteklovLean.HalfSpaceGreenFullApproximation.exists_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenFullApproximation.exists_approx
