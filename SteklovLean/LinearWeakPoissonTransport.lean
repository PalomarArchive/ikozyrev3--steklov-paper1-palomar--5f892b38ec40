module

public import SteklovLean.LinearWeakHarmonicTransport

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology BigOperators ENNReal
namespace SteklovLean.LinearWeakPoissonTransport
open AffineHaarWeakTransport
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] F)

/-- The inhomogeneous weak flux equation transports between actual Haar
spaces. Both integrability statements are retained and the nonzero finite Haar
factor cancels from BOTH sides; the original load is not rescaled. -/
theorem equation {g : Fin 2 → E → ℝ} {r : E → ℝ} {v : Fin 2 → E} {U : Set E}
    (H : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i, g i x * fderiv ℝ φ x (v i)) μ ∧
      Integrable (fun x ↦ r x * φ x) μ ∧
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (v i) ∂μ) = ∫ x, r x * φ x ∂μ) :
    ∀ φ : F → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ L '' U →
      Integrable (fun y ↦ ∑ i, g i (L.symm y) * fderiv ℝ φ y (L (v i))) ν ∧
      Integrable (fun y ↦ r (L.symm y) * φ y) ν ∧
      (∫ y, ∑ i, g i (L.symm y) * fderiv ℝ φ y (L (v i)) ∂ν) =
        ∫ y, r (L.symm y) * φ y ∂ν := by
  intro φ hφ hφc hφU
  have hU : tsupport (φ ∘ L) ⊆ U := by
    intro x hx
    obtain ⟨z, hz, heq⟩ := hφU (tsupport_comp_subset_preimage φ L.continuous hx)
    exact L.injective heq ▸ hz
  have hd (x : E) (i : Fin 2) : fderiv ℝ (φ ∘ L) x (v i) =
      fderiv ℝ φ (L x) (L (v i)) := by
    rw [fderiv_comp x (hφ.differentiable (by norm_num) (L x)) L.differentiableAt,
      L.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hs := H (φ ∘ L) (hφ.comp L.contDiff)
    (hφc.comp_isClosedEmbedding L.toHomeomorph.isClosedEmbedding) hU
  let B : F → ℝ := fun y ↦ ∑ i, g i (L.symm y) * fderiv ℝ φ y (L (v i))
  let R : F → ℝ := fun y ↦ r (L.symm y) * φ y
  have heq : (B ∘ L) = fun x ↦ ∑ i, g i x * fderiv ℝ (φ ∘ L) x (v i) := by
    funext x
    simp only [B, comp_apply, L.symm_apply_apply, hd]
  have heR : (R ∘ L) = fun x ↦ r x * (φ ∘ L) x := by
    funext x
    simp only [R, comp_apply, L.symm_apply_apply]
  have hm : Measure.map L μ = haarFactor μ ν L • ν := by
    have h := map_affine μ ν L 0
    have hA : affine L 0 = L.toHomeomorph := by ext x; simp [affine_apply]
    rw [hA] at h
    exact h
  have hi : Integrable B (Measure.map L μ) :=
    L.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr (heq ▸ hs.1)
  have hiR : Integrable R (Measure.map L μ) :=
    L.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr (heR ▸ hs.2.1)
  rw [hm] at hi hiR
  refine ⟨(integrable_smul_measure (haarFactor_pos μ ν L).ne' (haarFactor_ne_top μ ν L)).mp hi,
    (integrable_smul_measure (haarFactor_pos μ ν L).ne' (haarFactor_ne_top μ ν L)).mp hiR, ?_⟩
  have hIB := L.toHomeomorph.measurableEmbedding.integral_map (μ := μ) B
  have hIR := L.toHomeomorph.measurableEmbedding.integral_map (μ := μ) R
  change (∫ y, B y ∂Measure.map L μ) = ∫ x, (B ∘ L) x ∂μ at hIB
  change (∫ y, R y ∂Measure.map L μ) = ∫ x, (R ∘ L) x ∂μ at hIR
  rw [hm, integral_smul_measure, smul_eq_mul, heq] at hIB
  rw [hm, integral_smul_measure, smul_eq_mul, heR] at hIR
  exact mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr
    ⟨(haarFactor_pos μ ν L).ne', haarFactor_ne_top μ ν L⟩)
    (hIB.trans (hs.2.2.trans hIR.symm))

end SteklovLean.LinearWeakPoissonTransport

/-- info: 'SteklovLean.LinearWeakPoissonTransport.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LinearWeakPoissonTransport.equation
