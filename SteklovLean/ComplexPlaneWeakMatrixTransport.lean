module

public import SteklovLean.LinearWeakHarmonicTransport

@[expose] public section

/-! Transport an actual scalar weak matrix equation, including its actual
weak derivative slots, between the complex plane and the product plane.
The two volume measures are compared by the proved Haar transport theorem. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff BigOperators
namespace SteklovLean.ComplexPlaneWeakMatrixTransport
open WeakDeriv

abbrev comparison : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM

def complexDirection (i : Fin 2) : ℂ := if i=0 then 1 else Complex.I

def direction (i : Fin 2) : ℝ × ℝ := if i=0 then (1,0) else (0,1)

@[simp] theorem comparison_direction (i : Fin 2) :
    comparison (complexDirection i)=direction i := by
  fin_cases i <;> simp [complexDirection,direction,comparison]

/-- No replacement scalar or flux is chosen: every target field is the
literal composition of the original field with the fixed inverse comparison. -/
theorem transport {U : Set ℂ} {u : ℂ → ℝ} {G : Fin 2 → ℂ → ℝ}
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ i,HasWeakLineDerivAtOnLocallyL2 volume u (G i) (complexDirection i) U)
    (H : ∀ φ : ℂ → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ i,Integrable (fun z ↦ (∑ j : Fin 2,A z i j*G j z)*
        fderiv ℝ φ z (complexDirection i))) ∧
      (∑ i : Fin 2,∫ z : ℂ,(∑ j : Fin 2,A z i j*G j z)*
        fderiv ℝ φ z (complexDirection i))=0) :
    (∀ i,HasWeakLineDerivAtOnLocallyL2 volume (u ∘ comparison.symm)
      (G i ∘ comparison.symm) (direction i) (comparison '' U)) ∧
    ∀ φ : ℝ × ℝ → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ comparison '' U →
      Integrable (fun y ↦ ∑ i : Fin 2,(∑ j : Fin 2,
        A (comparison.symm y) i j*G j (comparison.symm y))*fderiv ℝ φ y (direction i)) ∧
      (∫ y : ℝ × ℝ,∑ i : Fin 2,(∑ j : Fin 2,
        A (comparison.symm y) i j*G j (comparison.symm y))*fderiv ℝ φ y (direction i))=0 := by
  constructor
  · intro i
    simpa only [comparison_direction] using
      LinearWeakHarmonicTransport.weak_graph volume volume comparison (hG i)
  · have hs : ∀ φ : ℂ → ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        Integrable (fun z ↦ ∑ i : Fin 2,(∑ j : Fin 2,A z i j*G j z)*
          fderiv ℝ φ z (complexDirection i)) ∧
        (∫ z : ℂ,∑ i : Fin 2,(∑ j : Fin 2,A z i j*G j z)*
          fderiv ℝ φ z (complexDirection i))=0 := by
      intro φ hφ hc hU
      obtain ⟨hi,he⟩ := H φ hφ hc hU
      exact ⟨integrable_finsetSum _ (fun i _ ↦ hi i),
        (integral_finsetSum _ (fun i _ ↦ hi i)).trans he⟩
    simpa only [comparison_direction] using
      LinearWeakHarmonicTransport.gradient_identity_of_order volume volume comparison
        (by simp : (1 : WithTop ℕ∞) ≤ ∞) hs

end SteklovLean.ComplexPlaneWeakMatrixTransport
/-- info: 'SteklovLean.ComplexPlaneWeakMatrixTransport.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ComplexPlaneWeakMatrixTransport.transport
