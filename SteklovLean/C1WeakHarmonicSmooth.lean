module

public import SteklovLean.C1WeakHarmonic
public import SteklovLean.HarmonicCutoffAllOrders
public import SteklovLean.SobolevSmoothRepresentative

@[expose] public section

/-! # Smoothness of the same original C1 weak harmonic scalar

Every finite-order representative agrees pointwise with the original C1
function near each point. Thus it is the original function that is smooth.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators
namespace SteklovLean.C1WeakHarmonicSmooth
open WeakDeriv CompactWeakSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A `C¹` scalar with an actual compact-local weak gradient satisfying the
harmonic gradient identity is smooth on the same open domain.  Keeping the
weak gradient explicit makes the result stable under a.e. replacement of a
Sobolev scalar by its classical representative. -/
theorem contDiffOn_of_weak_gradient (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (b i)) = 0) :
    ContDiffOn ℝ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n z hz
  obtain ⟨ψ, hψ, hψc, hψU, hψone, _⟩ :=
    SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_open
      (isCompact_singleton (x := z)) hU (singleton_subset_iff.mpr hz)
  obtain ⟨hF, _, _, _, _, _⟩ := HarmonicCutoffH2.cutoff_h2 b hU H hh hψ hψc hψU
  have horder := HarmonicCutoffAllOrders.cutoff_order n b hU H hh hψ hψc hψU hF
  obtain ⟨r, hr, hae⟩ := SobolevSmoothRepresentative.exists_contDiff_ae n
    (by simpa using Module.finrank_eq_card_basis b.toBasis) hF horder
  have hone : ∀ᶠ x in 𝓝 z, ψ x = 1 :=
    eventually_nhdsSet_iff_forall.mp hψone z (mem_singleton z)
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp hone
  have he : f =ᵐ[volume.restrict (V ∩ U)] r := by
    filter_upwards [hae.filter_mono ae_restrict_le,
      ae_restrict_mem (hVo.inter hU).measurableSet] with x hx hxV
    change ψ x * f x = r x at hx
    rwa [hV hxV.1, one_mul] at hx
  have heq := Measure.eqOn_open_of_ae_eq he (hVo.inter hU)
    (hf.continuousOn.mono inter_subset_right) hr.continuous.continuousOn
  have hev : f =ᶠ[𝓝 z] r := by
    filter_upwards [(hVo.inter hU).mem_nhds ⟨hzV, hz⟩] with x hx
    exact heq hx
  exact (hr.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- The original C1 scalar satisfying the genuine weak energy equation is
smooth on its entire original open domain, without a new representative. -/
theorem contDiffOn (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, fderiv ℝ f x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x))) = 0) :
    ContDiffOn ℝ ∞ f U := by
  have H (i : Fin 2) := C1WeakHarmonic.weak_graph hU hf (b i)
  have hsum := C1WeakHarmonic.gradient_identity b hh
  exact contDiffOn_of_weak_gradient b hU hf H hsum

/-- If a local weak harmonic scalar has a `C¹` representative almost
everywhere on its test domain, then that very representative is smooth.
Weak-derivative uniqueness identifies its classical gradient with the
original weak gradient; the harmonic identity then transfers without any
choice of a new scalar representative. -/
theorem contDiffOn_of_ae_eq (b : OrthonormalBasis (Fin 2) ℝ E)
    {f r : E → ℝ} {g : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U) (hr : ContDiffOn ℝ 1 r U)
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (b i)) = 0)
    (hfr : f =ᵐ[volume.restrict U] r) :
    ContDiffOn ℝ ∞ r U := by
  have hfr' : ∀ᵐ x ∂volume, x ∈ U → f x = r x :=
    ae_imp_of_ae_restrict hfr
  have Hr (i : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume r (g i) (b i) U :=
    (H i).congr_ae_on hfr' (.of_forall fun _ _ ↦ rfl)
  have Hclass (i : Fin 2) := C1WeakHarmonic.weak_graph hU hr (b i)
  have hgrad (i : Fin 2) :
      ∀ᵐ x ∂volume, x ∈ U → g i x = fderiv ℝ r x (b i) :=
    (Hr i).unique_on hU (Hclass i)
  have hsum : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ x, ∑ i, fderiv ℝ r x (b i) * fderiv ℝ φ x (b i)) = 0 := by
    intro φ hφ hφc hφU
    have heq : (fun x ↦ ∑ i, g i x * fderiv ℝ φ x (b i)) =ᵐ[volume]
        fun x ↦ ∑ i, fderiv ℝ r x (b i) * fderiv ℝ φ x (b i) := by
      filter_upwards [hgrad 0, hgrad 1] with x hx0 hx1
      by_cases hxU : x ∈ U
      · simp only [Fin.sum_univ_two, hx0 hxU, hx1 hxU]
      · have hxt : x ∉ tsupport φ := fun h ↦ hxU (hφU h)
        have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxt
        simp only [Fin.sum_univ_two, hd, zero_apply, mul_zero, add_zero]
    rw [← integral_congr_ae heq]
    exact hh φ hφ hφc hφU
  exact contDiffOn_of_weak_gradient b hU hr Hclass hsum

end SteklovLean.C1WeakHarmonicSmooth

/-- info: 'SteklovLean.C1WeakHarmonicSmooth.contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.C1WeakHarmonicSmooth.contDiffOn

/-- info: 'SteklovLean.C1WeakHarmonicSmooth.contDiffOn_of_weak_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.C1WeakHarmonicSmooth.contDiffOn_of_weak_gradient

/-- info: 'SteklovLean.C1WeakHarmonicSmooth.contDiffOn_of_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.C1WeakHarmonicSmooth.contDiffOn_of_ae_eq
