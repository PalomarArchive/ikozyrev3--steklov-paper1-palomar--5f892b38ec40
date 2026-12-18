module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Actual mixed derivatives of a C2 two-parameter map. These are defined
from its Frechet derivative; commutation is a conclusion of Schwarz's theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology
namespace SteklovLean.ConformalFermiMixedVariation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normalField (f : ℝ × ℝ → E) (t θ : ℝ) : E := fderiv ℝ f (t, θ) (1, 0)
def angularField (f : ℝ × ℝ → E) (t θ : ℝ) : E := fderiv ℝ f (t, θ) (0, 1)
def mixedField (f : ℝ × ℝ → E) (t θ : ℝ) : E :=
  fderiv ℝ (fderiv ℝ f) (t, θ) (0, 1) (1, 0)

theorem normal_hasDerivAt {f : ℝ × ℝ → E} {t θ : ℝ}
    (hf : ContDiffAt ℝ 2 f (t, θ)) :
    HasDerivAt (fun u => f (u, θ)) (normalField f t θ) t := by
  exact (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))

theorem angular_hasDerivAt {f : ℝ × ℝ → E} {t θ : ℝ}
    (hf : ContDiffAt ℝ 2 f (t, θ)) :
    HasDerivAt (fun η => f (t, η)) (angularField f t θ) θ := by
  exact (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))

theorem normal_angular_hasDerivAt {f : ℝ × ℝ → E} {t θ : ℝ}
    (hf : ContDiffAt ℝ 2 f (t, θ)) :
    HasDerivAt (normalField f t) (mixedField f t θ) θ := by
  unfold normalField mixedField
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := hd.hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
  have he := h.clm_apply (hasDerivAt_const θ ((1, 0) : ℝ × ℝ))
  simpa [normalField, mixedField] using he

theorem angular_normal_hasDerivAt {f : ℝ × ℝ → E} {t θ : ℝ}
    (hf : ContDiffAt ℝ 2 f (t, θ)) :
    HasDerivAt (fun u => angularField f u θ) (mixedField f t θ) t := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
  have he := h.clm_apply (hasDerivAt_const t ((0, 1) : ℝ × ℝ))
  have hs := (hf.isSymmSndFDerivAt (by norm_num)).eq ((1, 0) : ℝ × ℝ) (0, 1)
  simpa [angularField, mixedField, hs] using he

end SteklovLean.ConformalFermiMixedVariation

/-- info: 'SteklovLean.ConformalFermiMixedVariation.normal_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMixedVariation.normal_hasDerivAt

/-- info: 'SteklovLean.ConformalFermiMixedVariation.angular_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMixedVariation.angular_hasDerivAt

/-- info: 'SteklovLean.ConformalFermiMixedVariation.normal_angular_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMixedVariation.normal_angular_hasDerivAt

/-- info: 'SteklovLean.ConformalFermiMixedVariation.angular_normal_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMixedVariation.angular_normal_hasDerivAt
