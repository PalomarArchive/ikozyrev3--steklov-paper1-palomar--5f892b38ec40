module

public import SteklovLean.HarmonicLocalC1
public import SteklovLean.C1WeakHarmonicSmooth
public import SteklovLean.SmoothWeakHarmonicLaplacian
public import SteklovLean.HarmonicPlaneRegularity
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators
namespace SteklovLean.LocalWeakHarmonicAnalytic
open WeakDeriv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Any C1 reading of the original weak harmonic graph is genuinely harmonic
and analytic on its open reading domain. -/
theorem analytic_reading (b : OrthonormalBasis (Fin 2) ℝ E)
    {f r : E → ℝ} {g : Fin 2 → E → ℝ} {U V : Set E}
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (b i)) = 0)
    (hV : IsOpen V) (hVU : V ⊆ U) (hr : ContDiffOn ℝ 1 r V)
    (he : f =ᵐ[volume.restrict V] r) :
    ContDiffOn ℝ ∞ r V ∧ InnerProductSpace.HarmonicOnNhd r V ∧ AnalyticOnNhd ℝ r V := by
  have he' : ∀ᵐ x ∂(volume : Measure E), x ∈ V → f x = r x :=
    (ae_restrict_iff' hV.measurableSet).mp he
  have hg (i : Fin 2) : ∀ᵐ x ∂(volume : Measure E), x ∈ V →
      g i x = fderiv ℝ r x (b i) :=
    ((H i).restrict hVU |>.congr_ae_on he' (.of_forall fun _ _ ↦ rfl)).unique_on hV
      (C1WeakHarmonic.weak_graph hV hr (b i))
  have htest : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x in V, fderiv ℝ r x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x))) = 0 := by
    intro φ hφ hφc hφV
    simp only [C1WeakHarmonic.pairing_eq_sum b]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ (fun hs ↦ hx (hφV hs))
      simp [hd])]
    apply Eq.trans (integral_congr_ae ?_) (hh φ hφ hφc (hφV.trans hVU))
    filter_upwards [hg 0, hg 1] with x hx0 hx1
    by_cases hx : x ∈ V
    · simp only [Fin.sum_univ_two, hx0 hx, hx1 hx]
    · have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ (fun hs ↦ hx (hφV hs))
      simp [hd]
  have hs := C1WeakHarmonicSmooth.contDiffOn b hV hr htest
  have hharm := SmoothWeakHarmonicLaplacian.harmonicOnNhd b hV hs htest
  exact ⟨hs, hharm, HarmonicPlaneRegularity.analyticOnNhd b hharm⟩

/-- The weak graph constructs a local analytic representative, with unique
continuation on every preconnected subset of its actual reading neighborhood. -/
theorem exists_local_rep (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U) (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (b i)) = 0)
    {z : E} (hz : z ∈ U) :
    ∃ V : Set E, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ ∃ r : E → ℝ,
      f =ᵐ[volume.restrict V] r ∧ ContDiffOn ℝ ∞ r V ∧
      InnerProductSpace.HarmonicOnNhd r V ∧ AnalyticOnNhd ℝ r V ∧
      ∀ S ⊆ V, IsPreconnected S → ∀ w ∈ S, r =ᶠ[𝓝 w] 0 → EqOn r 0 S := by
  obtain ⟨V, hV, hzV, hVU, r, hr, he⟩ := HarmonicLocalC1.exists_local_rep b hU H hh hz
  obtain ⟨hs, hharm, ha⟩ := analytic_reading b H hh hV hVU hr.contDiffOn he
  refine ⟨V, hV, hzV, hVU, r, he, hs, hharm, ha, ?_⟩
  intro S hSV hS w hw hzero
  exact (ha.mono hSV).eqOn_zero_of_preconnected_of_eventuallyEq_zero hS hw hzero

end SteklovLean.LocalWeakHarmonicAnalytic

/-- info: 'SteklovLean.LocalWeakHarmonicAnalytic.analytic_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakHarmonicAnalytic.analytic_reading

/-- info: 'SteklovLean.LocalWeakHarmonicAnalytic.exists_local_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakHarmonicAnalytic.exists_local_rep
