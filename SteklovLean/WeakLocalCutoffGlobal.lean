module

public import SteklovLean.ChartLocalH2

@[expose] public section

/-!
# Globalizing a compactly localized weak derivative

Higher-order interior regularity produces derivative representatives only on
the smaller plateau of a nested cutoff.  To iterate the argument, one must
multiply such a local weak derivative by a second compact cutoff and obtain an
honest global `L²` weak derivative.  This file records that local-to-global
step without extending either original representative outside its domain.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace SteklovLean.WeakDeriv

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A global weak derivative whose two representatives are globally `L²`
restricts to a compact-local `L²` weak derivative on any test domain. -/
theorem HasWeakLineDerivAt.toOnLocallyL2
    {f g : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAt μ f g v) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    HasWeakLineDerivAtOnLocallyL2 μ f g v U := by
  refine ⟨H.toOn, ?_⟩
  intro K _hK _hKU
  exact ⟨hf.restrict K, hg.restrict K⟩

omit [FiniteDimensional ℝ E] in
/-- A compact smooth multiplier turns a compact-local `L²` weak derivative
into a global `L²` weak derivative, provided its topological support stays in
the local test domain.  Both product-rule terms are retained literally. -/
theorem HasWeakLineDerivAtOnLocallyL2.mul_smooth_global
    {f g ψ : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) :
    MemLp (fun x ↦ ψ x * f x) 2 μ ∧
      MemLp (fun x ↦ ψ x * g x + f x * fderiv ℝ ψ x v) 2 μ ∧
      HasWeakLineDerivAt μ (fun x ↦ ψ x * f x)
        (fun x ↦ ψ x * g x + f x * fderiv ℝ ψ x v) v := by
  let K : Set E := tsupport ψ
  have hK : IsCompact K := hψc
  obtain ⟨hfK, hgK⟩ := H.2 K hK hψU
  have hψf : MemLp (fun x ↦ ψ x * f x) 2 μ :=
    ChartLocalH2.memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset
      hfK hK hψ.continuous (by exact Subset.rfl)
  have hψg : MemLp (fun x ↦ ψ x * g x) 2 μ :=
    ChartLocalH2.memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset
      hgK hK hψ.continuous (by exact Subset.rfl)
  let dψ : E → ℝ := fun x ↦ fderiv ℝ ψ x v
  have hdψ : ContDiff ℝ ∞ dψ := by
    simpa only [dψ] using (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hdψK : tsupport dψ ⊆ K := by
    exact EuclideanClosable.tsupport_fderiv_apply_subset v
  have hdψf' : MemLp (fun x ↦ dψ x * f x) 2 μ :=
    ChartLocalH2.memLp_mul_continuous_of_memLp_restrict_of_tsupport_subset
      hfK hK hdψ.continuous hdψK
  have hdψf : MemLp (fun x ↦ f x * fderiv ℝ ψ x v) 2 μ := by
    simpa only [dψ, mul_comm] using hdψf'
  have hderiv : MemLp (fun x ↦ ψ x * g x + f x * fderiv ℝ ψ x v) 2 μ :=
    hψg.add hdψf
  refine ⟨hψf, hderiv, ?_⟩
  intro φ hφ hφc
  have htest : ContDiff ℝ ∞ (fun x ↦ ψ x * φ x) := hψ.mul hφ
  have htestc : HasCompactSupport (fun x ↦ ψ x * φ x) := hψc.mul_right
  have htestU : tsupport (fun x ↦ ψ x * φ x) ⊆ U :=
    tsupport_mul_subset_left.trans hψU
  have hprodDeriv (x : E) :
      fderiv ℝ (fun y ↦ ψ y * φ y) x v =
        ψ x * fderiv ℝ φ x v + fderiv ℝ ψ x v * φ x := by
    have hmul :=
      ((hψ.differentiable (by simp) x).hasFDerivAt.mul
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (ψ * φ) x v = _
    simpa [mul_comm] using congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hmul
  have hA : Integrable (fun x ↦ ψ x * f x * fderiv ℝ φ x v) μ := by
    exact integrable_mul_fderiv_test_of_memLp_restrict v
      (hψf.restrict Set.univ) hφ hφc (by exact subset_univ _)
  have hB : Integrable (fun x ↦ f x * fderiv ℝ ψ x v * φ x) μ := by
    exact integrable_mul_test_of_memLp_restrict
      (hdψf.restrict Set.univ) hφ.continuous hφc (by exact subset_univ _)
  have hC : Integrable (fun x ↦ ψ x * g x * φ x) μ := by
    exact integrable_mul_test_of_memLp_restrict
      (hψg.restrict Set.univ) hφ.continuous hφc (by exact subset_univ _)
  have hweak := H.1 (fun x ↦ ψ x * φ x) htest htestc htestU
  have hleft :
      ∫ x, f x * fderiv ℝ (fun y ↦ ψ y * φ y) x v ∂μ =
        ∫ x, ψ x * f x * fderiv ℝ φ x v ∂μ +
          ∫ x, f x * fderiv ℝ ψ x v * φ x ∂μ := by
    rw [← integral_add hA hB]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change f x * fderiv ℝ (fun y ↦ ψ y * φ y) x v =
      ψ x * f x * fderiv ℝ φ x v + f x * fderiv ℝ ψ x v * φ x
    rw [hprodDeriv]
    ring
  rw [hleft] at hweak
  have hweak' :
      ∫ x, ψ x * f x * fderiv ℝ φ x v ∂μ +
          ∫ x, f x * fderiv ℝ ψ x v * φ x ∂μ =
        -∫ x, ψ x * g x * φ x ∂μ := by
    calc
      _ = -∫ x, g x * (ψ x * φ x) ∂μ := hweak
      _ = -∫ x, ψ x * g x * φ x ∂μ := by
        congr 1
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        ring
  have htargetLeft :
      ∫ x, (ψ x * f x) * fderiv ℝ φ x v ∂μ =
        ∫ x, ψ x * f x * fderiv ℝ φ x v ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have htargetRight :
      ∫ x, (ψ x * g x + f x * fderiv ℝ ψ x v) * φ x ∂μ =
        ∫ x, ψ x * g x * φ x ∂μ +
          ∫ x, f x * fderiv ℝ ψ x v * φ x ∂μ := by
    rw [← integral_add hC hB]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [htargetLeft, htargetRight]
  calc
    ∫ x, ψ x * f x * fderiv ℝ φ x v ∂μ =
        -∫ x, ψ x * g x * φ x ∂μ -
          ∫ x, f x * fderiv ℝ ψ x v * φ x ∂μ := by linarith [hweak']
    _ = -(∫ x, ψ x * g x * φ x ∂μ +
          ∫ x, f x * fderiv ℝ ψ x v * φ x ∂μ) := by ring

end SteklovLean.WeakDeriv

/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAt.toOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAt.toOnLocallyL2

/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.mul_smooth_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.mul_smooth_global
