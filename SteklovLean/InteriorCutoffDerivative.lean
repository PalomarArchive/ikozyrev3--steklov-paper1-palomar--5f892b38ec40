module

public import SteklovLean.BoundaryLeibnizConvergence
public import SteklovLean.BasisPairJacobian

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.InteriorCutoffDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Localization has the true Leibniz derivative even when the original
function is differentiable only where the cutoff is supported. -/
theorem derivative (ψ f : E → ℝ) (hψ : Differentiable ℝ ψ)
    (hf : ∀ z ∈ tsupport ψ, DifferentiableAt ℝ f z) (x w : E) :
    fderiv ℝ (fun z ↦ ψ z * f z) x w =
      ψ x * fderiv ℝ f x w + fderiv ℝ ψ x w * f x := by
  by_cases hx : x ∈ tsupport ψ
  · change fderiv ℝ (ψ * f) x w = _
    rw [fderiv_mul (hψ x) (hf x hx)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · have hz : ψ =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hp : (fun z ↦ ψ z * f z) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hz] with y hy
      simp [hy]
    rw [hp.fderiv_eq, hz.fderiv_eq, hz.self_of_nhds]
    simp

/-- The localized scalar is C2 globally from C2 regularity only near the cutoff support. -/
theorem regular (ψ f : E → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hf : ∀ z ∈ tsupport ψ, ContDiffAt ℝ 2 f z) :
    ContDiff ℝ 2 (fun z ↦ ψ z * f z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact hψ.contDiffAt.mul (hf x hx)
  · have hp : (fun z ↦ ψ z * f z) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hp

/-- Literal pair-coordinate derivative of the cutoff reading, with the
actual inverse basis map and both Leibniz terms. -/
theorem pair_derivative [FiniteDimensional ℝ E] (b : Module.Basis (Fin 2) ℝ E)
    (ψ f : E → ℝ) (hψ : Differentiable ℝ ψ)
    (hf : ∀ z ∈ tsupport ψ, DifferentiableAt ℝ f z) (x v : ℝ × ℝ) :
    fderiv ℝ (fun y ↦ ψ ((BasisPairJacobian.toPair b).symm y) *
      f ((BasisPairJacobian.toPair b).symm y)) x v =
      ψ ((BasisPairJacobian.toPair b).symm x) *
        fderiv ℝ f ((BasisPairJacobian.toPair b).symm x) ((BasisPairJacobian.toPair b).symm v) +
      fderiv ℝ ψ ((BasisPairJacobian.toPair b).symm x) ((BasisPairJacobian.toPair b).symm v) *
        f ((BasisPairJacobian.toPair b).symm x) := by
  let L := BasisPairJacobian.toPair b
  have hd : DifferentiableAt ℝ (fun z ↦ ψ z * f z) (L.symm x) := by
    by_cases hx : L.symm x ∈ tsupport ψ
    · exact (hψ _).mul (hf _ hx)
    · have hp : (fun z ↦ ψ z * f z) =ᶠ[𝓝 (L.symm x)] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact hp.differentiableAt_iff.mpr (differentiableAt_const 0)
  change fderiv ℝ ((fun z ↦ ψ z * f z) ∘ L.symm) x v = _
  rw [fderiv_comp x hd L.symm.differentiableAt, L.symm.fderiv]
  exact derivative ψ f hψ hf (L.symm x) (L.symm v)

/-- Local value and derivative convergence yields global convergence of the
actual derivatives of the cutoff pair-coordinate approximations. -/
theorem pair_tendsto [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    {K : Set E} (hK : IsCompact K) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ K) {u : ℕ → E → ℝ} {f G : E → ℝ}
    (hu : ∀ n z, z ∈ tsupport ψ → DifferentiableAt ℝ (u n) z)
    (v : ℝ × ℝ)
    (hval : ∀ n, MemLp (u n) 2 (μ.restrict K)) (hf : MemLp f 2 (μ.restrict K))
    (hder : ∀ n, MemLp (fun z ↦ fderiv ℝ (u n) z ((BasisPairJacobian.toPair b).symm v))
      2 (μ.restrict K)) (hG : MemLp G 2 (μ.restrict K))
    (htval : Tendsto (fun n ↦ (eLpNorm (fun z ↦ u n z - f z) 2 (μ.restrict K)).toReal)
      atTop (𝓝 0))
    (htder : Tendsto (fun n ↦ (eLpNorm (fun z ↦
      fderiv ℝ (u n) z ((BasisPairJacobian.toPair b).symm v) - G z) 2 (μ.restrict K)).toReal)
      atTop (𝓝 0)) :
    let q := (BasisPairJacobian.toPair b).symm
    let J := fun y ↦ ψ (q y) * G (q y) + fderiv ℝ ψ (q y) (q v) * f (q y)
    MemLp J 2 (volume : Measure (ℝ × ℝ)) ∧
      (∀ n, MemLp (fun y ↦ fderiv ℝ (fun x ↦ ψ (q x) * u n (q x)) y v) 2 volume) ∧
      Tendsto (fun n ↦ (eLpNorm (fun y ↦
        fderiv ℝ (fun x ↦ ψ (q x) * u n (q x)) y v - J y) 2 volume).toReal)
        atTop (𝓝 0) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  have H := BoundaryLeibnizConvergence.on_region μ volume (BasisPairJacobian.toPair b) 0
    hK ψ hψ ((BasisPairJacobian.toPair b).symm v) (MeasurableSet.univ : MeasurableSet (Set.univ : Set (ℝ × ℝ)))
    (fun y _ hy ↦ hs hy) hval hf hder hG htval htder
  dsimp only
  have he (n : ℕ) (y : ℝ × ℝ) := pair_derivative b ψ (u n)
    (hψ.differentiable (by simp)) (hu n) y v
  simp_rw [he]
  simpa only [AffineHaarWeakTransport.affine_symm_apply, sub_zero, Measure.restrict_univ] using H

end SteklovLean.InteriorCutoffDerivative

/-- info: 'SteklovLean.InteriorCutoffDerivative.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCutoffDerivative.derivative

/-- info: 'SteklovLean.InteriorCutoffDerivative.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCutoffDerivative.regular

/-- info: 'SteklovLean.InteriorCutoffDerivative.pair_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCutoffDerivative.pair_derivative

/-- info: 'SteklovLean.InteriorCutoffDerivative.pair_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCutoffDerivative.pair_tendsto
