module

public import SteklovLean.WeakDeriv
public import SteklovLean.HalfSpaceW22SeamClosure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff BigOperators
namespace SteklovLean.WeakNormalFluxRecovery
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Direction-parametric form of normal flux recovery.  The proof only uses
the two directions occurring in the divergence identity; it is not specific
to the `Fin 2 → ℝ` model of the plane. -/
theorem recoverWithDirections (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (w : Fin 2 → E) {U : Set E} (A : Fin 2 → E → ℝ) (R H : E → ℝ)
    (hA : ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ i, MemLp (A i) 2 (μ.restrict K))
    (hR : ∀ K : Set E, IsCompact K → K ⊆ U → MemLp R 2 (μ.restrict K))
    (hH : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ (A 1) H (w 1) U)
    (he : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2, A i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, R x * φ x ∂μ) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ (A 0) (fun x ↦ -R x - H x) (w 0) U := by
  refine ⟨?_, ?_⟩
  · intro φ hφ hc hs
    have hi (i : Fin 2) : Integrable (fun x ↦ A i x * fderiv ℝ φ x (w i)) μ :=
      WeakDeriv.integrable_mul_fderiv_test_of_memLp_restrict (w i)
        (hA (tsupport φ) hc hs i) hφ hc (Subset.refl _)
    have hri : Integrable (fun x ↦ R x * φ x) μ :=
      WeakDeriv.integrable_mul_test_of_memLp_restrict (hR (tsupport φ) hc hs)
        hφ.continuous hc (Subset.refl _)
    have hhi : Integrable (fun x ↦ H x * φ x) μ :=
      WeakDeriv.integrable_mul_test_of_memLp_restrict (hH.2 (tsupport φ) hc hs).2
        hφ.continuous hc (Subset.refl _)
    have hh := he φ hφ hc hs
    simp only [Fin.sum_univ_two] at hh
    rw [integral_add (hi 0) (hi 1), hH.1 φ hφ hc hs] at hh
    have heq : (∫ x, (-R x - H x) * φ x ∂μ) =
        -(∫ x, R x * φ x ∂μ) - (∫ x, H x * φ x ∂μ) := by
      simp_rw [sub_mul, neg_mul]
      have hn : Integrable (fun x ↦ -(R x * φ x)) μ := hri.neg
      rw [integral_sub hn hhi, integral_neg]
    rw [heq]
    linarith
  · intro K hK hKU
    exact ⟨hA K hK hKU 0, (hR K hK hKU).neg.sub (hH.2 K hK hKU).2⟩

/-- The weak divergence equation and a known tangent flux derivative determine
an actual normal flux derivative, with compact-local L2. The sign follows the
physical convention integral A.grad(phi) = integral R.phi. -/
theorem recover (μ : Measure CoordinatePlane) [IsFiniteMeasureOnCompacts μ]
    {U : Set CoordinatePlane} (A : Fin 2 → CoordinatePlane → ℝ) (R H : CoordinatePlane → ℝ)
    (hA : ∀ K : Set CoordinatePlane, IsCompact K → K ⊆ U →
      ∀ i, MemLp (A i) 2 (μ.restrict K))
    (hR : ∀ K : Set CoordinatePlane, IsCompact K → K ⊆ U → MemLp R 2 (μ.restrict K))
    (hH : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ (A 1) H (coordinateAxis 1) U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2, A i x*fderiv ℝ φ x (coordinateAxis i) ∂μ) =
        ∫ x, R x*φ x ∂μ) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ (A 0) (fun x ↦ -R x-H x) (coordinateAxis 0) U := by
  refine ⟨?_, ?_⟩
  · intro φ hφ hc hs
    have hi (i : Fin 2) : Integrable (fun x ↦ A i x*fderiv ℝ φ x (coordinateAxis i)) μ :=
      WeakDeriv.integrable_mul_fderiv_test_of_memLp_restrict (coordinateAxis i)
        (hA (tsupport φ) hc hs i) hφ hc (Subset.refl _)
    have hri : Integrable (fun x ↦ R x*φ x) μ :=
      WeakDeriv.integrable_mul_test_of_memLp_restrict (hR (tsupport φ) hc hs)
        hφ.continuous hc (Subset.refl _)
    have hhi : Integrable (fun x ↦ H x*φ x) μ :=
      WeakDeriv.integrable_mul_test_of_memLp_restrict (hH.2 (tsupport φ) hc hs).2
        hφ.continuous hc (Subset.refl _)
    have hh := he φ hφ hc hs
    simp only [Fin.sum_univ_two] at hh
    rw [integral_add (hi 0) (hi 1), hH.1 φ hφ hc hs] at hh
    have heq : (∫ x, (-R x-H x)*φ x ∂μ) =
        -(∫ x, R x*φ x ∂μ)-(∫ x, H x*φ x ∂μ) := by
      simp_rw [sub_mul, neg_mul]
      have hn : Integrable (fun x ↦ -(R x*φ x)) μ := hri.neg
      rw [integral_sub hn hhi, integral_neg]
    rw [heq]
    linarith
  · intro K hK hKU
    exact ⟨hA K hK hKU 0, (hR K hK hKU).neg.sub (hH.2 K hK hKU).2⟩

end SteklovLean.WeakNormalFluxRecovery

/-- info: 'SteklovLean.WeakNormalFluxRecovery.recoverWithDirections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakNormalFluxRecovery.recoverWithDirections

/-- info: 'SteklovLean.WeakNormalFluxRecovery.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakNormalFluxRecovery.recover
