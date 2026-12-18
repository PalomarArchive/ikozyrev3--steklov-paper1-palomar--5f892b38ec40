module

public import SteklovLean.InteriorCutoffDerivative
public import SteklovLean.PlaneDifferenceDerivative

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace SteklovLean.PlaneCutoffApproximation

/-- Global L2 convergence restricts to any measurable region, with no finite
measure hypothesis on the whole plane. -/
theorem restrict {u : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 volume).toReal) atTop (𝓝 0))
    (K : Set (ℝ × ℝ)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 (volume.restrict K)).toReal)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ ht
  intro n
  exact ENNReal.toReal_mono ((hu n).sub hf).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)

/-- Multiplication by a genuine compact continuous cutoff preserves global
L2 convergence of literal representatives. -/
theorem multiply (ψ : ℝ × ℝ → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {u : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 volume).toReal) atTop (𝓝 0)) :
    MemLp (fun x ↦ ψ x * f x) 2 volume ∧
    (∀ n, MemLp (fun x ↦ ψ x * u n x) 2 volume) ∧
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ ψ x * u n x - ψ x * f x) 2 volume).toReal)
      atTop (𝓝 0) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  have H := CompactAffineL2Convergence.raw_on volume volume
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0 hc ψ hψ
    (MeasurableSet.univ : MeasurableSet (univ : Set (ℝ × ℝ)))
    (fun y _ hy ↦ by
      simpa only [AffineHaarWeakTransport.affine_symm_apply, sub_zero,
        ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply] using subset_tsupport ψ hy)
    (fun n ↦ (hu n).restrict (tsupport ψ)) (hf.restrict (tsupport ψ))
    (restrict hu hf ht (tsupport ψ))
  simpa only [AffineHaarWeakTransport.affine_symm_apply, sub_zero,
    ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, Measure.restrict_univ] using H

/-- Compact smooth multiplication preserves convergence of actual first
derivatives. No classical derivative of the limiting scalar is assumed. -/
theorem first (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {u : ℕ → ℝ × ℝ → ℝ} {f G : ℝ × ℝ → ℝ}
    (hu : ∀ n, ContDiff ℝ 2 (u n)) (w : ℝ × ℝ)
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 volume).toReal) atTop (𝓝 0))
    (hD : ∀ n, MemLp (fun x ↦ fderiv ℝ (u n) x w) 2 volume)
    (hG : MemLp G 2 volume)
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x w - G x)
      2 volume).toReal) atTop (𝓝 0)) :
    let V := fun n x ↦ ψ x * u n x
    let J := fun x ↦ ψ x * G x + fderiv ℝ ψ x w * f x
    (∀ n, ContDiff ℝ 2 (V n) ∧ tsupport (V n) ⊆ tsupport ψ) ∧
    MemLp J 2 volume ∧
    (∀ n, MemLp (fun x ↦ fderiv ℝ (V n) x w) 2 volume) ∧
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (V n) x w - J x) 2 volume).toReal)
      atTop (𝓝 0) := by
  intro V J
  have h1 := multiply ψ hψ.continuous hc hD hG hd
  have hdc : HasCompactSupport (fun x ↦ fderiv ℝ ψ x w) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ w)
  have h2 := multiply (fun x ↦ fderiv ℝ ψ x w)
    (EuclideanClosable.contDiff_fderiv_apply hψ w).continuous hdc huL hf hv
  have he (n : ℕ) (x : ℝ × ℝ) : fderiv ℝ (V n) x w =
      ψ x * fderiv ℝ (u n) x w + fderiv ℝ ψ x w * u n x :=
    InteriorCutoffDerivative.derivative ψ (u n) (hψ.differentiable (by simp))
      (fun z _ ↦ (hu n).differentiable (by norm_num) z) x w
  refine ⟨fun n ↦ ⟨(hψ.of_le (by simp)).mul (hu n), ?_⟩, h1.1.add h2.1, ?_, ?_⟩
  · exact tsupport_mul_subset_left (f := ψ) (g := u n)
  · intro n
    simp_rw [he]
    exact (h1.2.1 n).add (h2.2.1 n)
  · simp_rw [he]
    exact L2SumConvergence.tendsto volume h1.2.1 h1.1 h2.2.1 h2.1 h1.2.2 h2.2.2

/-- The actual cutoff difference tests have a common compact support and
converge with their genuine first derivatives at every fixed difference step.
Taking psi = eta^2 gives the inner energy test without assuming second derivatives. -/
theorem difference (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {u : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {G : Fin 2 → ℝ × ℝ → ℝ}
    (hu : ∀ n, ContDiff ℝ 2 (u n)) (w : Fin 2 → ℝ × ℝ)
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 volume).toReal) atTop (𝓝 0))
    (hD : ∀ n i, MemLp (fun x ↦ fderiv ℝ (u n) x (w i)) 2 volume)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x (w i) - G i x)
      2 volume).toReal) atTop (𝓝 0)) (v : ℝ × ℝ) (h : ℝ) :
    let V := fun n x ↦ ψ x * PlaneDifferenceIntegration.quotient (u n) v h x
    let W := fun x ↦ ψ x * PlaneDifferenceIntegration.quotient f v h x
    let J := fun i x ↦ ψ x * PlaneDifferenceIntegration.quotient (G i) v h x +
      fderiv ℝ ψ x (w i) * PlaneDifferenceIntegration.quotient f v h x
    (∀ n, ContDiff ℝ 2 (V n) ∧ HasCompactSupport (V n) ∧ tsupport (V n) ⊆ tsupport ψ) ∧
    MemLp W 2 volume ∧ (∀ n, MemLp (V n) 2 volume) ∧
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ V n x - W x) 2 volume).toReal) atTop (𝓝 0) ∧
    ∀ i, MemLp (J i) 2 volume ∧
      (∀ n, MemLp (fun x ↦ fderiv ℝ (V n) x (w i)) 2 volume) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (V n) x (w i) - J i x)
        2 volume).toReal) atTop (𝓝 0) := by
  intro V W J
  have hq n := PlaneDifferenceIntegration.memLp (huL n) v h
  have hqf := PlaneDifferenceIntegration.memLp hf v h
  have hqt := PlaneDifferenceConvergence.tendsto huL hf hv v h
  have hqc n := PlaneDifferenceTest.regular (hu n) v h
  have hqd i := PlaneDifferenceDerivative.first_tendsto
    (fun n ↦ (hu n).differentiable (by norm_num)) (w i) (fun n ↦ hD n i) (hG i) (hd i) v h
  have hval := multiply ψ hψ.continuous hc hq hqf hqt
  have hj i := first ψ hψ hc hqc (w i) hq hqf hqt (hqd i).1
    (PlaneDifferenceIntegration.memLp (hG i) v h) (hqd i).2
  refine ⟨?_, hval.1, hval.2.1, hval.2.2, fun i ↦ (hj i).2⟩
  intro n
  have hs := ((hj 0).1 n).2
  exact ⟨((hj 0).1 n).1, hc.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

end SteklovLean.PlaneCutoffApproximation

/-- info: 'SteklovLean.PlaneCutoffApproximation.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneCutoffApproximation.restrict

/-- info: 'SteklovLean.PlaneCutoffApproximation.multiply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneCutoffApproximation.multiply

/-- info: 'SteklovLean.PlaneCutoffApproximation.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneCutoffApproximation.first

/-- info: 'SteklovLean.PlaneCutoffApproximation.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneCutoffApproximation.difference
