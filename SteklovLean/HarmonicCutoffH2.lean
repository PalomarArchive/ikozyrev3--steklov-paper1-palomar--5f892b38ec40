module

public import SteklovLean.WeakHarmonicCutoff
public import SteklovLean.CompactWeakDivergence
public import SteklovLean.Elliptic

@[expose] public section

/-! # H2 gain from the actual local harmonic first graph

Compact localization constructs the real L2 scalar, its genuine weak first
derivatives and the cutoff source. Their distributional identities are proved
and supply the inputs to the existing elliptic gain theorem.
-/

noncomputable section
open MeasureTheory Set Filter Function TemperedDistribution
open scoped ContDiff Topology BigOperators SchwartzMap LineDeriv Laplacian ENNReal
namespace SteklovLean.HarmonicCutoffH2
open WeakDeriv CompactWeakSchwartz LocalWeakSecondCutoff WeakHarmonicCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every compact localization of the original local weak harmonic first
graph has genuine first and Laplace distribution readings and gains H2. -/
theorem cutoff_h2 (b : OrthonormalBasis (Fin 2) ℝ E)
    {ψ f : E → ℝ} {g : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U) (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (b i)) = 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∃ hf : MemLp (fun x ↦ ψ x * f x) 2 (volume : Measure E),
      ∃ hp : ∀ i, MemLp (first ψ f (g i) (b i)) 2 volume,
        ∃ hq : MemLp (source ψ f g b) 2 volume,
          (∀ i, ∂_{b i} (complexDistribution hf) = complexDistribution (hp i)) ∧
          Δ (complexDistribution hf) = complexDistribution hq ∧
          MemSobolev 2 2 (complexDistribution hf) := by
  obtain ⟨hf, hpw, hq⟩ := global_jet hU H hψ hψc hψU
  let hp (i : Fin 2) := (hpw i).1
  have hsf : tsupport (fun x ↦ ψ x * f x) ⊆ tsupport ψ := tsupport_mul_subset_left
  have hsp (i : Fin 2) := tsupport_first ψ f (g i) (b i)
  have hsq := tsupport_source ψ f g b
  have hd (i : Fin 2) : ∂_{b i} (complexDistribution hf) = complexDistribution (hp i) := by
    apply lineDeriv_complexDistribution hf (hp i) hψc _ (hpw i).2
    exact Eventually.of_forall fun x hx ↦
      ⟨image_eq_zero_of_notMem_tsupport (f := fun y ↦ ψ y * f y) (fun h ↦ hx (hsf h)),
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsp i h))⟩
  have hsum : (∑ i, ∂_{b i} (complexDistribution (hp i))) = complexDistribution hq := by
    apply CompactWeakDivergence.sum_lineDeriv_complexDistribution b hp hq hψc
    · exact Eventually.of_forall fun x hx ↦
        ⟨fun i ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsp i h)),
          image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsq h))⟩
    · intro φ hφ hφc
      exact (divergence hU H hh hψ hψc hψU hφ hφc).2.2
  have hΔ : Δ (complexDistribution hf) = complexDistribution hq := by
    rw [TemperedDistribution.laplacian_eq_sum b]
    simp_rw [hd]
    exact hsum
  refine ⟨hf, hp, hq, hd, hΔ, ?_⟩
  have h0 : MemSobolev 0 2 (complexDistribution hf) := memSobolev_zero_iff.mpr ⟨_, rfl⟩
  have hΔ0 : MemSobolev 0 2 (Δ (complexDistribution hf)) := by
    rw [hΔ]
    exact memSobolev_zero_iff.mpr ⟨_, rfl⟩
  simpa using Elliptic.memSobolev_of_laplacian h0 hΔ0

end SteklovLean.HarmonicCutoffH2

/-- info: 'SteklovLean.HarmonicCutoffH2.cutoff_h2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicCutoffH2.cutoff_h2
