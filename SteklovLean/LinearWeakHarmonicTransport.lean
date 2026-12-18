module

public import SteklovLean.LocalHaarLpTransport
public import SteklovLean.WeakHarmonicScalarTests

@[expose] public section

/-! # Linear transport of the true local weak harmonic graph

The source and target norms may differ. The genuine Haar comparison factor
transports integrability and cancels from the harmonic identity. Compact L2
transport includes measurability and uses the actual inverse compact image.
-/

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology BigOperators ENNReal
namespace SteklovLean.LinearWeakHarmonicTransport
open WeakDeriv AffineHaarWeakTransport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] F)

/-- Both compact-local L2 slots and the actual weak derivative transport to
the exact linear image of the original test domain. -/
theorem weak_graph {f g : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) :
    HasWeakLineDerivAtOnLocallyL2 ν (f ∘ L.symm) (g ∘ L.symm) (L v) (L '' U) := by
  have hA : affine L 0 = L.toHomeomorph := by ext x; simp [affine_apply]
  have hw := weakLine_affine μ ν L 0 H.1
  rw [hA] at hw
  refine ⟨hw, ?_⟩
  intro K hK hKU
  have hKs : L.symm '' K ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hKU hy
    simpa using hz
  have hsrc := H.2 (L.symm '' K) (hK.image L.symm.continuous) hKs
  constructor
  · exact LocalHaarLpTransport.memLp_comp_symm μ ν L L.toHomeomorph.toOpenPartialHomeomorph
      L.contDiff.contDiffOn hK (subset_univ K) hsrc.1
  · exact LocalHaarLpTransport.memLp_comp_symm μ ν L L.toHomeomorph.toOpenPartialHomeomorph
      L.contDiff.contDiffOn hK (subset_univ K) hsrc.2

omit [FiniteDimensional ℝ E] in
/-- The harmonic gradient identity and its integrability survive a genuine
linear change at every differentiability order at least one. -/
theorem gradient_identity_of_order {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {g : Fin 2 → E → ℝ} {v : Fin 2 → E} {U : Set E}
    (H : ∀ φ : E → ℝ, ContDiff ℝ n φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i, g i x * fderiv ℝ φ x (v i)) μ ∧
        (∫ x, ∑ i, g i x * fderiv ℝ φ x (v i) ∂μ) = 0) :
    ∀ φ : F → ℝ, ContDiff ℝ n φ → HasCompactSupport φ → tsupport φ ⊆ L '' U →
      Integrable (fun y ↦ ∑ i, g i (L.symm y) * fderiv ℝ φ y (L (v i))) ν ∧
        (∫ y, ∑ i, g i (L.symm y) * fderiv ℝ φ y (L (v i)) ∂ν) = 0 := by
  intro φ hφ hφc hφU
  have hU : tsupport (φ ∘ L) ⊆ U := by
    intro x hx
    obtain ⟨z, hz, heq⟩ := hφU (tsupport_comp_subset_preimage φ L.continuous hx)
    exact L.injective heq ▸ hz
  have hd (x : E) (i : Fin 2) : fderiv ℝ (φ ∘ L) x (v i) =
      fderiv ℝ φ (L x) (L (v i)) := by
    rw [fderiv_comp x
      (hφ.differentiable (ne_of_gt (lt_of_lt_of_le (by norm_num) hn)) (L x))
      L.differentiableAt, L.hasFDerivAt.fderiv,
      ContinuousLinearMap.comp_apply]
    rfl
  have hs := H (φ ∘ L) (hφ.comp L.contDiff)
    (hφc.comp_isClosedEmbedding L.toHomeomorph.isClosedEmbedding) hU
  let B : F → ℝ := fun y ↦
    ∑ i, g i (L.symm y) * fderiv ℝ φ y (L (v i))
  have heq : (B ∘ L) =
      fun x ↦ ∑ i, g i x * fderiv ℝ (φ ∘ L) x (v i) := by
    funext x
    simp only [B, comp_apply, L.symm_apply_apply, hd]
  have hm : Measure.map L μ = haarFactor μ ν L • ν := by
    have h := map_affine μ ν L 0
    have hA : affine L 0 = L.toHomeomorph := by ext x; simp [affine_apply]
    rw [hA] at h
    exact h
  have hi : Integrable B (Measure.map L μ) :=
    L.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr (heq ▸ hs.1)
  rw [hm] at hi
  refine ⟨(integrable_smul_measure (haarFactor_pos μ ν L).ne'
    (haarFactor_ne_top μ ν L)).mp hi, ?_⟩
  have hI := L.toHomeomorph.measurableEmbedding.integral_map (μ := μ) B
  change (∫ y, B y ∂Measure.map L μ) = ∫ x, (B ∘ L) x ∂μ at hI
  rw [hm, integral_smul_measure, smul_eq_mul, heq, hs.2] at hI
  exact (mul_eq_zero.mp hI).resolve_left (ENNReal.toReal_ne_zero.mpr
    ⟨(haarFactor_pos μ ν L).ne', haarFactor_ne_top μ ν L⟩)

omit [FiniteDimensional ℝ E] in
/-- The harmonic gradient identity and its integrability survive a genuine
linear change between differently normed spaces with their actual Haar measures. -/
theorem gradient_identity {g : Fin 2 → E → ℝ} {v : Fin 2 → E} {U : Set E}
    (H : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i, g i x * fderiv ℝ φ x (v i)) μ ∧
        (∫ x, ∑ i, g i x * fderiv ℝ φ x (v i) ∂μ) = 0) :
    ∀ φ : F → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ L '' U →
      Integrable (fun y ↦ ∑ i, g i (L.symm y) * fderiv ℝ φ y (L (v i))) ν ∧
        (∫ y, ∑ i, g i (L.symm y) * fderiv ℝ φ y (L (v i)) ∂ν) = 0 := by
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
  have heq : (B ∘ L) = fun x ↦ ∑ i, g i x * fderiv ℝ (φ ∘ L) x (v i) := by
    funext x
    simp only [B, comp_apply, L.symm_apply_apply, hd]
  have hm : Measure.map L μ = haarFactor μ ν L • ν := by
    have h := map_affine μ ν L 0
    have hA : affine L 0 = L.toHomeomorph := by ext x; simp [affine_apply]
    rw [hA] at h
    exact h
  have hi : Integrable B (Measure.map L μ) :=
    L.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr (heq ▸ hs.1)
  rw [hm] at hi
  refine ⟨(integrable_smul_measure (haarFactor_pos μ ν L).ne'
    (haarFactor_ne_top μ ν L)).mp hi, ?_⟩
  have hI := L.toHomeomorph.measurableEmbedding.integral_map (μ := μ) B
  change (∫ y, B y ∂Measure.map L μ) = ∫ x, (B ∘ L) x ∂μ at hI
  rw [hm, integral_smul_measure, smul_eq_mul, heq, hs.2] at hI
  exact (mul_eq_zero.mp hI).resolve_left (ENNReal.toReal_ne_zero.mpr
    ⟨(haarFactor_pos μ ν L).ne', haarFactor_ne_top μ ν L⟩)

end SteklovLean.LinearWeakHarmonicTransport

/-- info: 'SteklovLean.LinearWeakHarmonicTransport.weak_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LinearWeakHarmonicTransport.weak_graph

/-- info: 'SteklovLean.LinearWeakHarmonicTransport.gradient_identity_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LinearWeakHarmonicTransport.gradient_identity_of_order

/-- info: 'SteklovLean.LinearWeakHarmonicTransport.gradient_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LinearWeakHarmonicTransport.gradient_identity
