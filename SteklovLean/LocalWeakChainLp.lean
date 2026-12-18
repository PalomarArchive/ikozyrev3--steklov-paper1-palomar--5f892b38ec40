module

public import SteklovLean.LocalHaarLpTransport
public import SteklovLean.LocalWeakChainRule

@[expose] public section

/-! # The full local L2 weak chain rule

Compact Haar transport applies to the scalar and each original weak component.
The true inverse derivative has bounded coefficients on every target compact.
Thus the previously proved weak identity has genuine target local L2 slots.
-/

noncomputable section
open MeasureTheory Set Filter Function Module
open scoped ContDiff Topology BigOperators ENNReal
namespace SteklovLean.LocalWeakChainLp
open WeakDeriv LocalWeakChainRule LocalHaarLpTransport

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (b : Basis (Fin 2) ℝ E) (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph E F)

include L in
/-- The actual inverse-covector reading is L2 on each target compact, with
its measurability and bounds derived from the original compact L2 components. -/
theorem memLp_inverseFirst (he : ContDiffOn ℝ 1 e e.source)
    (hi : ContDiffOn ℝ 1 e.symm e.target)
    {K : Set F} (hK : IsCompact K) (hKU : K ⊆ e.target)
    (g : Fin 2 → E → ℝ) (hg : ∀ i, MemLp (g i) 2 (μ.restrict (e.symm '' K))) (w : F) :
    MemLp (inverseFirst b e g w) 2 (ν.restrict K) := by
  have hd := hi.continuousOn_fderiv_of_isOpen e.open_target (by norm_num)
  have hc (i : Fin 2) : ContinuousOn (fun y ↦ b.coord i (fderiv ℝ e.symm y w)) K :=
    (b.coord i).toContinuousLinearMap.continuous.comp_continuousOn
      ((hd.clm_apply continuousOn_const).mono hKU)
  have hm (i : Fin 2) : MemLp (fun y ↦ b.coord i (fderiv ℝ e.symm y w) * g i (e.symm y))
      2 (ν.restrict K) :=
    WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
      (memLp_comp_symm μ ν L e he hK hKU (hg i)) hK (hc i)
  apply MemLp.ae_eq (hf_Lp := (hm 0).add (hm 1))
  exact Eventually.of_forall fun y ↦ by simp only [inverseFirst, Fin.sum_univ_two, Pi.add_apply]

/-- The actual inverse-coordinate weak derivative has both compact-local L2
slots in the same target measure as its integration-by-parts identity. -/
theorem weak_derivative_locallyL2 (he : ContDiffOn ℝ 2 e e.source)
    (hi : ContDiffOn ℝ 2 e.symm e.target)
    (hj : ∀ x ∈ e.source, 0 < LocalHaarJacobian.jacobian L e x)
    (f : E → ℝ) (g : Fin 2 → E → ℝ)
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 μ f (g i) (b i) e.source) (w : F) :
    HasWeakLineDerivAtOnLocallyL2 ν (f ∘ e.symm) (inverseFirst b e g w) w e.target := by
  refine ⟨LocalWeakChainRule.weak_derivative b e L ν he hi hj f g H w, ?_⟩
  intro K hK hKU
  have hS : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono hKU)
  have hSU : e.symm '' K ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hKU hy)
  refine ⟨memLp_comp_symm μ ν L e (he.of_le (by norm_num)) hK hKU ((H 0).2 _ hS hSU).1,
    memLp_inverseFirst μ ν b L e (he.of_le (by norm_num)) (hi.of_le (by norm_num))
      hK hKU g (fun i ↦ ((H i).2 _ hS hSU).2) w⟩

end SteklovLean.LocalWeakChainLp

/-- info: 'SteklovLean.LocalWeakChainLp.memLp_inverseFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakChainLp.memLp_inverseFirst

/-- info: 'SteklovLean.LocalWeakChainLp.weak_derivative_locallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakChainLp.weak_derivative_locallyL2
