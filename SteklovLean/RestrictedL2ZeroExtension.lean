module

public import SteklovLean.WeakDeriv
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-!
# Isometric zero extension of restricted L² classes

The class-level construction works over real and complex scalars.
Zero extension changes the measure from μ.restrict K to μ and preserves the L²
norm exactly. Weak identities transfer only on their stated test domain. This
does not assert differentiability across any physical boundary of that domain.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace SteklovLean.RestrictedL2ZeroExtension

section Classes

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (μ : Measure α) {K : Set α} (hK : MeasurableSet K)

public def extendedClass (f : Lp 𝕜 2 (μ.restrict K)) : Lp 𝕜 2 μ :=
  ((memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr (Lp.memLp f)).toLp (K.indicator f)

private theorem extendedClass_coe_ae (f : Lp 𝕜 2 (μ.restrict K)) :
    (extendedClass μ hK f : α → 𝕜) =ᵐ[μ] K.indicator f :=
  ((memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr (Lp.memLp f)).coeFn_toLp

/-- Extension by zero is a linear isometry from the restricted L² space. -/
def zeroExtension : Lp 𝕜 2 (μ.restrict K) →ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toFun := extendedClass μ hK
  map_add' f g := by
    apply Lp.ext
    have hfg := (ae_restrict_iff' hK).mp (Lp.coeFn_add f g)
    filter_upwards [extendedClass_coe_ae μ hK (f + g), extendedClass_coe_ae μ hK f,
      extendedClass_coe_ae μ hK g, Lp.coeFn_add (extendedClass μ hK f) (extendedClass μ hK g),
      hfg] with x hsum hf hg hadd hfgx
    rw [hsum, hadd, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx, Pi.add_apply] using hfgx hx
    · simp only [indicator_of_notMem hx, zero_add]
  map_smul' c f := by
    apply Lp.ext
    have hcf := (ae_restrict_iff' hK).mp (Lp.coeFn_smul c f)
    filter_upwards [extendedClass_coe_ae μ hK (c • f), extendedClass_coe_ae μ hK f,
      Lp.coeFn_smul c (extendedClass μ hK f), hcf] with x hsmul hf hmul hcfx
    change extendedClass μ hK (c • f) x = (c • extendedClass μ hK f) x
    rw [hsmul, hmul, Pi.smul_apply, hf]
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx, Pi.smul_apply] using hcfx hx
    · simp only [indicator_of_notMem hx, smul_zero]
  norm_map' f := by
    change ‖extendedClass μ hK f‖ = ‖f‖
    rw [extendedClass, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet, Lp.norm_def]

/-- The extended class is the indicator of any actual restricted
representative, almost everywhere for the full measure. -/
theorem zeroExtension_coe_ae (f : Lp 𝕜 2 (μ.restrict K)) {g : α → 𝕜}
    (hfg : (f : α → 𝕜) =ᵐ[μ.restrict K] g) :
    (zeroExtension μ hK f : α → 𝕜) =ᵐ[μ] K.indicator g :=
  (extendedClass_coe_ae μ hK f).trans ((ae_eq_restrict_iff_indicator_ae_eq hK).mp hfg)

theorem norm_zeroExtension (f : Lp 𝕜 2 (μ.restrict K)) :
    ‖zeroExtension μ hK f‖ = ‖f‖ :=
  (zeroExtension μ hK).norm_map f

end Classes

open WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] (μ : Measure E) {K : Set E} (hK : MeasurableSet K)

include hK in
private theorem weakLine_indicator {f g : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOn (μ.restrict K) f g v U) :
    HasWeakLineDerivAtOn μ (K.indicator f) (K.indicator g) v U := by
  intro φ hφ hφc hφU
  have heq (a q : E → ℝ) : (fun x ↦ K.indicator a x * q x) =
      K.indicator (fun x ↦ a x * q x) := by
    funext x
    by_cases hx : x ∈ K <;> simp [hx]
  rw [heq f (fun x ↦ fderiv ℝ φ x v), heq g φ, integral_indicator hK, integral_indicator hK]
  exact H φ hφ hφc hφU

/-- A restricted weak identity becomes an identity for the extended L²
classes on the same test domain, without extending that domain. -/
theorem zeroExtension_weakLine {f g : Lp ℝ 2 (μ.restrict K)} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOn (μ.restrict K) f g v U) :
    HasWeakLineDerivAtOn μ (zeroExtension μ hK f) (zeroExtension μ hK g) v U := by
  apply (weakLine_indicator μ hK H).congr_ae_on
  · exact (zeroExtension_coe_ae μ hK f Filter.EventuallyEq.rfl).mono (fun _ hx _ ↦ hx.symm)
  · exact (zeroExtension_coe_ae μ hK g Filter.EventuallyEq.rfl).mono (fun _ hx _ ↦ hx.symm)

/-- Both weak derivative identities and local L² slots transfer to the
extended classes on precisely the original test domain. -/
theorem zeroExtension_weakSecond {f g h : Lp ℝ 2 (μ.restrict K)} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 (μ.restrict K) f g h v w U) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ (zeroExtension μ hK f)
      (zeroExtension μ hK g) (zeroExtension μ hK h) v w U := by
  refine ⟨⟨zeroExtension_weakLine μ hK H.1.1, zeroExtension_weakLine μ hK H.1.2⟩, ?_⟩
  intro L _ _
  exact ⟨(Lp.memLp (zeroExtension μ hK f)).restrict L,
    (Lp.memLp (zeroExtension μ hK g)).restrict L,
    (Lp.memLp (zeroExtension μ hK h)).restrict L⟩

/-- info: 'SteklovLean.RestrictedL2ZeroExtension.zeroExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroExtension

/-- info: 'SteklovLean.RestrictedL2ZeroExtension.zeroExtension_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroExtension_coe_ae

/-- info: 'SteklovLean.RestrictedL2ZeroExtension.norm_zeroExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_zeroExtension

/-- info: 'SteklovLean.RestrictedL2ZeroExtension.zeroExtension_weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroExtension_weakLine

/-- info: 'SteklovLean.RestrictedL2ZeroExtension.zeroExtension_weakSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroExtension_weakSecond

end SteklovLean.RestrictedL2ZeroExtension
