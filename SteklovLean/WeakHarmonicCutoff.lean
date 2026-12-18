module

public import SteklovLean.LocalWeakSecondCutoff
public import SteklovLean.WeakC1Multiplier

@[expose] public section

/-! # Compact localization of the actual local weak harmonic graph

The cutoff scalar and first jet are globally L2. The explicit Laplacian
source uses only the original scalar and weak first derivatives; no second
derivative of a weak input or Sobolev gain is assumed.
-/

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology BigOperators ENNReal
namespace SteklovLean.WeakHarmonicCutoff
open WeakDeriv EuclideanClosable LocalWeakSecondCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The actual cutoff Laplacian source uses only the first weak jet. -/
def source (ψ f : E → ℝ) (g : Fin 2 → E → ℝ) (v : Fin 2 → E) (x : E) : ℝ :=
  ∑ i, (2 * fderiv ℝ ψ x (v i) * g i x +
    fderiv ℝ (fun y ↦ fderiv ℝ ψ y (v i)) x (v i) * f x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The actual cutoff source vanishes outside the cutoff's compact support. -/
theorem tsupport_source (ψ f : E → ℝ) (g : Fin 2 → E → ℝ) (v : Fin 2 → E) :
    tsupport (source ψ f g v) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro x hx
  by_contra hn
  have hd (i : Fin 2) : fderiv ℝ ψ x (v i) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ ψ y (v i))
      (fun h ↦ hn (EuclideanClosable.tsupport_fderiv_apply_subset (v i) h))
  have hdd (i : Fin 2) : fderiv ℝ (fun y ↦ fderiv ℝ ψ y (v i)) x (v i) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (v i)) z (v i)) (fun h ↦ hn
      (EuclideanClosable.tsupport_fderiv_apply_subset (v i)
        (EuclideanClosable.tsupport_fderiv_apply_subset (v i) h)))
  exact hx (by simp only [source, hd, hdd, mul_zero, zero_mul, add_zero, Finset.sum_const_zero])

/-- Compact localization gives a global weak first jet and L2 source for the
cutoff equation, from the original local first graph alone. -/
theorem global_jet {ψ f : E → ℝ} {g : Fin 2 → E → ℝ} {v : Fin 2 → E} {U : Set E}
    (hU : IsOpen U) (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 μ f (g i) (v i) U)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    MemLp (fun x ↦ ψ x * f x) 2 μ ∧
      (∀ i, MemLp (first ψ f (g i) (v i)) 2 μ ∧
        HasWeakLineDerivAt μ (fun x ↦ ψ x * f x) (first ψ f (g i) (v i)) (v i)) ∧
      MemLp (source ψ f g v) 2 μ := by
  have hf := ((H 0).2 (tsupport ψ) hψc hψU).1
  have hg (i : Fin 2) := ((H i).2 (tsupport ψ) hψc hψU).2
  have hmul {q a : E → ℝ} (hq : MemLp q 2 (μ.restrict (tsupport ψ)))
      (ha : Continuous a) (haK : tsupport a ⊆ tsupport ψ) :
      MemLp (fun x ↦ a x * q x) 2 μ :=
    ChartLocalH2.memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset hq hψc ha haK
  have hd (i : Fin 2) := contDiff_fderiv_apply hψ (v i)
  have hdd (i : Fin 2) := contDiff_fderiv_apply (hd i) (v i)
  have hs (i : Fin 2) := tsupport_fderiv_apply_subset (φ := ψ) (v i)
  have hss (i : Fin 2) := (tsupport_fderiv_apply_subset
    (φ := fun y ↦ fderiv ℝ ψ y (v i)) (v i)).trans (hs i)
  refine ⟨hmul hf hψ.continuous Subset.rfl, ?_, ?_⟩
  · intro i
    have hp : MemLp (first ψ f (g i) (v i)) 2 μ := by
      have h := (hmul (hg i) hψ.continuous Subset.rfl).add (hmul hf (hd i).continuous (hs i))
      apply MemLp.ae_eq (hf_Lp := h)
      exact Eventually.of_forall fun x ↦ by simp only [first, Pi.add_apply, mul_comm]
    refine ⟨hp, ?_⟩
    have hw := WeakC1Multiplier.mul_contDiffOn (H i) hU (hψ.of_le (by simp)).contDiffOn
    have h0 : tsupport (fun x ↦ ψ x * f x) ⊆ tsupport ψ := tsupport_mul_subset_left
    have h1 := tsupport_first ψ f (g i) (v i)
    exact WeakDerivChangeOfVariables.HasWeakLineDerivAtOn.toGlobal_of_compact_supp
      hU (h0.trans hψU) (h1.trans hψU)
      ((hψc.of_isClosed_subset (isClosed_tsupport _) h0).union
        (hψc.of_isClosed_subset (isClosed_tsupport _) h1)) hw.1
  · have hterm (i : Fin 2) : MemLp (fun x ↦ 2 * fderiv ℝ ψ x (v i) * g i x +
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (v i)) x (v i) * f x) 2 μ :=
      (hmul (hg i) ((hd i).continuous.const_mul 2)
        (tsupport_mul_subset_right.trans (hs i))).add
        (hmul hf (hdd i).continuous (hss i))
    apply MemLp.ae_eq (hf_Lp := (hterm 0).add (hterm 1))
    exact Eventually.of_forall fun x ↦ by simp only [source, Fin.sum_univ_two, Pi.add_apply]

/-- The global cutoff first jet has exactly the displayed weak divergence.
The source is derived from local harmonicity; its L2 membership was proved
independently from the same original first graph. -/
theorem divergence {ψ f : E → ℝ} {g : Fin 2 → E → ℝ} {v : Fin 2 → E} {U : Set E}
    (hU : IsOpen U) (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 μ f (g i) (v i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (v i) ∂μ) = 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ ∑ i, first ψ f (g i) (v i) x * fderiv ℝ φ x (v i)) μ ∧
      Integrable (fun x ↦ source ψ f g v x * φ x) μ ∧
      (∫ x, ∑ i, first ψ f (g i) (v i) x * fderiv ℝ φ x (v i) ∂μ) =
        -(∫ x, source ψ f g v x * φ x ∂μ) := by
  have hG := global_jet hU H hψ hψc hψU
  have hd (i : Fin 2) := contDiff_fderiv_apply hψ (v i)
  have hs (i : Fin 2) := tsupport_fderiv_apply_subset (φ := ψ) (v i)
  have hBjet (i : Fin 2) := global_jet hU H (hd i)
    (hasCompactSupport_fderiv_apply hψc (v i)) ((hs i).trans hψU)
  have hφLp : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdφLp (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ φ x (v i)) 2 μ :=
    (contDiff_fderiv_apply hφ (v i)).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hφc (v i))
  have hmul (i : Fin 2) {a : E → ℝ} (ha : Continuous a) (haK : tsupport a ⊆ tsupport ψ) :
      MemLp (fun x ↦ a x * g i x) 2 μ :=
    ChartLocalH2.memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset
      ((H i).2 (tsupport ψ) hψc hψU).2 hψc ha haK
  let A : Fin 2 → E → ℝ := fun i x ↦ ψ x * g i x * fderiv ℝ φ x (v i)
  let B : Fin 2 → E → ℝ := fun i x ↦ fderiv ℝ ψ x (v i) * g i x * φ x
  let C : Fin 2 → E → ℝ := fun i x ↦ fderiv ℝ ψ x (v i) * f x * fderiv ℝ φ x (v i)
  let T : Fin 2 → E → ℝ := fun i x ↦
    first (fun y ↦ fderiv ℝ ψ y (v i)) f (g i) (v i) x * φ x
  have hiA (i : Fin 2) : Integrable (A i) μ :=
    (hmul i hψ.continuous Subset.rfl).integrable_mul (hdφLp i)
  have hiB (i : Fin 2) : Integrable (B i) μ :=
    (hmul i (hd i).continuous (hs i)).integrable_mul hφLp
  have hiC (i : Fin 2) : Integrable (C i) μ := (hBjet i).1.integrable_mul (hdφLp i)
  have hiT (i : Fin 2) : Integrable (T i) μ := ((hBjet i).2.1 i).1.integrable_mul hφLp
  have hAS : Integrable (fun x ↦ ∑ i, A i x) μ := by
    apply ((hiA 0).add (hiA 1)).congr
    exact Eventually.of_forall fun x ↦ by simp only [Fin.sum_univ_two, Pi.add_apply]
  have hBS : Integrable (fun x ↦ ∑ i, B i x) μ := by
    apply ((hiB 0).add (hiB 1)).congr
    exact Eventually.of_forall fun x ↦ by simp only [Fin.sum_univ_two, Pi.add_apply]
  have hCS : Integrable (fun x ↦ ∑ i, C i x) μ := by
    apply ((hiC 0).add (hiC 1)).congr
    exact Eventually.of_forall fun x ↦ by simp only [Fin.sum_univ_two, Pi.add_apply]
  have hTS : Integrable (fun x ↦ ∑ i, T i x) μ := by
    apply ((hiT 0).add (hiT 1)).congr
    exact Eventually.of_forall fun x ↦ by simp only [Fin.sum_univ_two, Pi.add_apply]
  have hiP (i : Fin 2) := (hG.2.1 i).1.integrable_mul (hdφLp i)
  have hiPS : Integrable (fun x ↦ ∑ i, first ψ f (g i) (v i) x * fderiv ℝ φ x (v i)) μ := by
    apply ((hiP 0).add (hiP 1)).congr
    exact Eventually.of_forall fun x ↦ by simp only [Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]
  refine ⟨hiPS, hG.2.2.integrable_mul hφLp, ?_⟩
  have hprod (x : E) (i : Fin 2) :
      fderiv ℝ (fun y ↦ ψ y * φ y) x (v i) =
        ψ x * fderiv ℝ φ x (v i) + fderiv ℝ ψ x (v i) * φ x :=
    WeakC1Multiplier.fderiv_mul_test isOpen_univ (hψ.of_le (by simp)).contDiffOn
      (hφ.of_le (by simp)) (subset_univ _) x (v i)
  have hH := hh (fun x ↦ ψ x * φ x) ((hψ.mul hφ).of_le (by simp)) hψc.mul_right
    (tsupport_mul_subset_left.trans hψU)
  have hAB : (fun x ↦ ∑ i, g i x * fderiv ℝ (fun y ↦ ψ y * φ y) x (v i)) =
      (fun x ↦ (∑ i, A i x) + ∑ i, B i x) := by
    funext x
    simp only [hprod, Fin.sum_univ_two, A, B]
    ring
  rw [hAB, integral_add hAS hBS] at hH
  have hwi (i : Fin 2) : (∫ x, C i x ∂μ) = -(∫ x, T i x ∂μ) :=
    ((hBjet i).2.1 i).2 φ hφ hφc
  have hCT : (∫ x, ∑ i, C i x ∂μ) = -(∫ x, ∑ i, T i x ∂μ) := by
    simp only [Fin.sum_univ_two]
    rw [integral_add (hiC 0) (hiC 1), integral_add (hiT 0) (hiT 1), hwi 0, hwi 1]
    ring
  have hIP : (∫ x, ∑ i, first ψ f (g i) (v i) x * fderiv ℝ φ x (v i) ∂μ) =
      (∫ x, ∑ i, A i x ∂μ) + ∫ x, ∑ i, C i x ∂μ := by
    rw [← integral_add hAS hCS]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by simp only [Fin.sum_univ_two, first, A, C]; ring
  have hIQ : (∫ x, source ψ f g v x * φ x ∂μ) =
      (∫ x, ∑ i, B i x ∂μ) + ∫ x, ∑ i, T i x ∂μ := by
    rw [← integral_add hBS hTS]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by simp only [source, Fin.sum_univ_two, first, B, T]; ring
  rw [hIP, hIQ]
  linarith

end SteklovLean.WeakHarmonicCutoff

/-- info: 'SteklovLean.WeakHarmonicCutoff.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakHarmonicCutoff.source

/-- info: 'SteklovLean.WeakHarmonicCutoff.tsupport_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakHarmonicCutoff.tsupport_source

/-- info: 'SteklovLean.WeakHarmonicCutoff.global_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakHarmonicCutoff.global_jet

/-- info: 'SteklovLean.WeakHarmonicCutoff.divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakHarmonicCutoff.divergence
