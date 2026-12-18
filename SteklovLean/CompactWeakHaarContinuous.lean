module

public import SteklovLean.CompactWeakH2Continuous
public import SteklovLean.AffineHaarWeakTransport

@[expose] public section

/-!
# Continuous weak representatives for any two-dimensional basis and Haar measure

The linear change of coordinates sends the actual basis to an orthonormal
one. The previously derived Haar factor transports L2 and weak identities;
it is not assumed to be one. The continuous result is pulled back to the
original space and agrees with the original L2 class almost everywhere.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal

namespace SteklovLean.CompactWeakHaarContinuous

open WeakDeriv AffineHaarWeakTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- A compact weak second-order jet in any basis has a continuous scalar
representative for the original Haar measure. -/
theorem exists_continuous_ae (f : Lp ℝ 2 μ) (g h : Fin 2 → Lp ℝ 2 μ)
    {K : Set E} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂μ, x ∉ K → f x = 0 ∧ (∀ i, g i x = 0) ∧ ∀ i, h i x = 0)
    (hw : ∀ i, HasWeakSecondLineDerivAtOnLocallyL2 μ f (g i) (h i) (b i) (b i) univ) :
    ∃ u : E → ℝ, Continuous u ∧ (f : E → ℝ) =ᵐ[μ] u := by
  let P := EuclideanSpace ℝ (Fin 2)
  let o : OrthonormalBasis (Fin 2) ℝ P := EuclideanSpace.basisFun (Fin 2) ℝ
  let L : E ≃L[ℝ] P := (b.equiv o.toBasis (Equiv.refl _)).toContinuousLinearEquiv
  let A := affine L 0
  let T := transportL2 μ (volume : Measure P) L 0
  have hLi (i : Fin 2) : L (b i) = o i := by
    change b.equiv o.toBasis (Equiv.refl _) (b i) = o i
    simp only [Module.Basis.equiv_apply, Equiv.refl_apply, OrthonormalBasis.coe_toBasis]
  have hread (q : Lp ℝ 2 μ) (hq : ∀ᵐ x ∂μ, x ∉ K → q x = 0) :
      (T q : P → ℝ) =ᵐ[volume] (K.indicator (q : E → ℝ)) ∘ A.symm := by
    apply transportL2_coe_ae
    filter_upwards [hq] with x hx
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hx hxK]
  have hz' : ∀ᵐ y : P, y ∉ A '' K →
      T f y = 0 ∧ (∀ i, T (g i) y = 0) ∧ ∀ i, T (h i) y = 0 := by
    have hf := hread f (hz.mono fun x hx hxK ↦ (hx hxK).1)
    have hg := ae_all_iff.mpr (fun i ↦ hread (g i) (hz.mono fun x hx hxK ↦ (hx hxK).2.1 i))
    have hh := ae_all_iff.mpr (fun i ↦ hread (h i) (hz.mono fun x hx hxK ↦ (hx hxK).2.2 i))
    filter_upwards [hf, hg, hh] with y hy hgy hhy hyK
    have hy' : A.symm y ∉ K := fun h ↦ hyK ⟨A.symm y, h, A.apply_symm_apply y⟩
    exact ⟨hy.trans (indicator_of_notMem hy' _),
      fun i ↦ (hgy i).trans (indicator_of_notMem hy' _),
      fun i ↦ (hhy i).trans (indicator_of_notMem hy' _)⟩
  have hw' (i : Fin 2) : HasWeakSecondLineDerivAt volume
      (T f) (T (g i)) (T (h i)) (o i) (o i) := by
    have H := transportL2_weakSecond μ (volume : Measure P) L 0 f (g i) (h i) (hw i)
    rw [hLi, Set.image_univ_of_surjective (affine L 0).surjective] at H
    exact ⟨fun φ hφ hφc ↦ H.1.1 φ hφ hφc (subset_univ _),
      fun φ hφ hφc ↦ H.1.2 φ hφ hφc (subset_univ _)⟩
  obtain ⟨u, hu, heu⟩ := CompactWeakH2Continuous.exists_continuous_ae o
    (Lp.memLp (T f)) (fun i ↦ Lp.memLp (T (g i))) (fun i ↦ Lp.memLp (T (h i)))
    (hK.image A.continuous) hz' hw'
  have hq : Measure.QuasiMeasurePreserving A μ (volume : Measure P) := by
    refine ⟨A.continuous.measurable, ?_⟩
    rw [map_affine μ (volume : Measure P) L 0]
    exact Measure.smul_absolutelyContinuous
  have hrf := transportL2_coe_ae μ (volume : Measure P) L 0 f EventuallyEq.rfl
  refine ⟨u ∘ A, hu.comp A.continuous, ?_⟩
  have H := Measure.QuasiMeasurePreserving.ae_eq_comp hq (hrf.symm.trans heu)
  filter_upwards [H] with x hx
  change f (A.symm (A x)) = u (A x) at hx
  simpa only [comp_apply, A.symm_apply_apply] using hx

end SteklovLean.CompactWeakHaarContinuous

/-- info: 'SteklovLean.CompactWeakHaarContinuous.exists_continuous_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakHaarContinuous.exists_continuous_ae
