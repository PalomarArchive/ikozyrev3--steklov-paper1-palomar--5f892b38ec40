module

public import SteklovLean.C1WeakHarmonic
public import SteklovLean.LinearWeakHarmonicTransport
public import SteklovLean.WeakLocalCutoffGlobal
public import SteklovLean.VariableEllipticWeakJetState

@[expose] public section

/-! Classical derivatives of the same local scalar representative.
The source and target Haar measures and exact linear image are explicit. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace SteklovLean.SmoothRepresentativeWeakGradient
open WeakDeriv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Local weak uniqueness identifies the derivative of an actual C1 representative. -/
theorem identify {f g u : E → ℝ} {v : E} {U : Set E}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (H : HasWeakLineDerivAtOnLocallyL2 volume f g v U)
    (heq : f =ᵐ[volume.restrict U] u) :
    g =ᵐ[volume.restrict U] (fun x ↦ fderiv ℝ u x v) := by
  have heq' : ∀ᵐ x ∂volume, x ∈ U → f x = u x :=
    (ae_restrict_iff' hU.measurableSet).mp heq
  have H' := H.congr_ae_on heq' (Filter.Eventually.of_forall fun _ _ ↦ rfl)
  exact (ae_restrict_iff' hU.measurableSet).mpr
    (H'.unique_on hU (C1WeakHarmonic.weak_graph hU hu v))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

/-- Actual global weak state, transported by its true linear equivalence, has
classical gradient slots on the stated open representative domain. -/
theorem transported_state (μ : Measure P) [μ.IsAddHaarMeasure]
    (L : P ≃L[ℝ] E) (w : Fin 2 → P)
    (state : VariableEllipticWeakJetState.GlobalWeakH2State μ w)
    {U : Set E} {u : E → ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (heq : (state.value ∘ L.symm) =ᵐ[volume.restrict U] u) (i : Fin 2) :
    (state.gradient i ∘ L.symm) =ᵐ[volume.restrict U]
      (fun x ↦ fderiv ℝ u x (L (w i))) := by
  have H : HasWeakLineDerivAtOnLocallyL2 μ state.value (state.gradient i) (w i)
      (L.symm '' U) :=
    (state.first i).toOnLocallyL2 state.value_memLp (state.gradient_memLp i)
  have ht := LinearWeakHarmonicTransport.weak_graph μ volume L H
  have himage : L '' (L.symm '' U) = U := by
    ext x
    simp
  rw [himage] at ht
  exact identify hU hu ht heq
/-- The actual matrix flux equation survives classical gradient identification.
The matrix is pulled back literally; no constant-coefficient equation is used. -/
theorem transported_equation (μ : Measure P) [μ.IsAddHaarMeasure]
    (L : P ≃L[ℝ] E) (w : Fin 2 → P)
    (state : VariableEllipticWeakJetState.GlobalWeakH2State μ w)
    (a : Fin 2 → Fin 2 → P → ℝ) {V : Set P} {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hUV : L.symm '' U ⊆ V) (hu : ContDiffOn ℝ 1 u U)
    (heq : (state.value ∘ L.symm) =ᵐ[volume.restrict U] u)
    (hPDE : ∀ φ : P → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
      Integrable (fun y ↦ ∑ i : Fin 2, (∑ j : Fin 2, a i j y * state.gradient j y) *
        fderiv ℝ φ y (w i)) μ ∧
      (∫ y, ∑ i : Fin 2, (∑ j : Fin 2, a i j y * state.gradient j y) *
        fderiv ℝ φ y (w i) ∂μ) = 0) :
    ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i : Fin 2,
        (∑ j : Fin 2, a i j (L.symm x) * fderiv ℝ u x (L (w j))) *
        fderiv ℝ φ x (L (w i))) ∧
      (∫ x, ∑ i : Fin 2,
        (∑ j : Fin 2, a i j (L.symm x) * fderiv ℝ u x (L (w j))) *
        fderiv ℝ φ x (L (w i))) = 0 := by
  have ht := LinearWeakHarmonicTransport.gradient_identity_of_order μ volume L
    (n := 1) (by rfl) (fun φ hφ hc hs ↦ hPDE φ hφ hc (hs.trans hUV))
  have himage : L '' (L.symm '' U) = U := by ext x; simp
  rw [himage] at ht
  have hg : ∀ᵐ x ∂volume, x ∈ U → ∀ j : Fin 2,
      state.gradient j (L.symm x) = fderiv ℝ u x (L (w j)) := by
    have hj (j : Fin 2) : ∀ᵐ x ∂volume, x ∈ U →
        state.gradient j (L.symm x) = fderiv ℝ u x (L (w j)) :=
      (ae_restrict_iff' hU.measurableSet).mp
        (transported_state μ L w state hU hu heq j)
    filter_upwards [hj 0, hj 1] with x h0 h1 hxU j
    fin_cases j
    · exact h0 hxU
    · exact h1 hxU
  intro φ hφ hc hs
  obtain ⟨hi, hz⟩ := ht φ hφ hc hs
  have he : (fun x ↦ ∑ i : Fin 2,
        (∑ j : Fin 2, a i j (L.symm x) * state.gradient j (L.symm x)) *
        fderiv ℝ φ x (L (w i))) =ᵐ[volume]
      (fun x ↦ ∑ i : Fin 2,
        (∑ j : Fin 2, a i j (L.symm x) * fderiv ℝ u x (L (w j))) *
        fderiv ℝ φ x (L (w i))) := by
    filter_upwards [hg] with x hx
    by_cases hxin : x ∈ U
    · simp only [hx hxin]
    · have hd : fderiv ℝ φ x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h ↦ hxin (hs h))
      simp only [hd, zero_apply, mul_zero, Finset.sum_const_zero]
  exact ⟨hi.congr he, (integral_congr_ae he).symm.trans hz⟩
end SteklovLean.SmoothRepresentativeWeakGradient
/-- info: 'SteklovLean.SmoothRepresentativeWeakGradient.identify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothRepresentativeWeakGradient.identify
/-- info: 'SteklovLean.SmoothRepresentativeWeakGradient.transported_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothRepresentativeWeakGradient.transported_state
/-- info: 'SteklovLean.SmoothRepresentativeWeakGradient.transported_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothRepresentativeWeakGradient.transported_equation
