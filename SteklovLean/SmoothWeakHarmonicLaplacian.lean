module

public import SteklovLean.C1WeakHarmonic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

@[expose] public section

/-! # The actual classical Laplacian of a smooth weak harmonic scalar

Compact integration by parts and the local fundamental lemma identify the
true continuous second-derivative trace, pointwise on the original domain.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators Laplacian
namespace SteklovLean.SmoothWeakHarmonicLaplacian
open EuclideanClosable InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual classical Laplacian vanishes throughout the original open
weak-harmonic domain; the test integrals are genuine compact integrals. -/
theorem laplacian_eq_zero (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, fderiv ℝ f x ((toDual ℝ E).symm (fderiv ℝ φ x))) = 0) :
    ∀ x ∈ U, (Δ f) x = 0 := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hg (i : Fin 2) : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ f x (b i)) U :=
    hd.clm_apply (contDiffOn_const (c := b i))
  have hq (i : Fin 2) : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) U :=
    ((hg i).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply (continuousOn_const (c := b i))
  let q := fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)
  have hqc : ContinuousOn q U := continuousOn_finsetSum _ (fun i _ ↦ hq i)
  have hscalar : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, φ x • q x) = 0 := by
    intro φ hφ hφc hφU
    have hsum := C1WeakHarmonic.gradient_identity b hh φ (hφ.of_le (by simp)) hφc hφU
    have hdi (i : Fin 2) := integral_fderiv_mul_test (μ := (volume : Measure E)) (b i) hU
      (fun x hx ↦ ((hg i).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))
      (hg i).continuousOn (hq i) hφ hφc hφU
    have hi (i : Fin 2) : Integrable (fun x ↦ fderiv ℝ f x (b i) * fderiv ℝ φ x (b i)) :=
      (continuous_mul_of_continuousOn hU (hg i).continuousOn
        (contDiff_fderiv_apply hφ (b i)).continuous
        ((tsupport_fderiv_apply_subset (b i)).trans hφU)).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hφc (b i)).mul_left
    have hqi (i : Fin 2) : Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) * φ x) :=
      (continuous_mul_of_continuousOn hU (hq i) hφ.continuous hφU).integrable_of_hasCompactSupport hφc.mul_left
    have hI : (∫ x, q x * φ x) = 0 := by
      simp only [q, Fin.sum_univ_two, add_mul]
      rw [integral_add (hqi 0) (hqi 1), hdi 0, hdi 1]
      simp only [Fin.sum_univ_two] at hsum
      rw [integral_add (hi 0) (hi 1)] at hsum
      linarith
    simpa only [smul_eq_mul, mul_comm] using hI
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hqc.locallyIntegrableOn hU.measurableSet) hscalar
  have har : q =ᵐ[volume.restrict U] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hae.filter_mono ae_restrict_le, ae_restrict_mem hU.measurableSet] with x hx hxU
    exact hx hxU
  have hzero := Measure.eqOn_open_of_ae_eq har hU hqc continuousOn_const
  intro x hx
  have hlap : (Δ f) x = q x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply]
    have hD := (hd.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
    have h := (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x hD.hasFDerivAt
    exact (congrArg (fun D : E →L[ℝ] ℝ ↦ D (b i)) h.fderiv).symm
  exact hlap.trans (hzero hx)

/-- The weak equation is promoted to Mathlib's genuine local harmonicity
predicate for the same scalar function. -/
theorem harmonicOnNhd (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, fderiv ℝ f x ((toDual ℝ E).symm (fderiv ℝ φ x))) = 0) :
    HarmonicOnNhd f U := by
  intro x hx
  refine ⟨(hf.of_le (by simp)).contDiffAt (hU.mem_nhds hx), ?_⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  exact laplacian_eq_zero b hU hf hh y hy

end SteklovLean.SmoothWeakHarmonicLaplacian

/-- info: 'SteklovLean.SmoothWeakHarmonicLaplacian.laplacian_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothWeakHarmonicLaplacian.laplacian_eq_zero

/-- info: 'SteklovLean.SmoothWeakHarmonicLaplacian.harmonicOnNhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothWeakHarmonicLaplacian.harmonicOnNhd
