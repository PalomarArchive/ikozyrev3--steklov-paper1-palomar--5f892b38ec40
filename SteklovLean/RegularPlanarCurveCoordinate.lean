module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Regular planar boundary coordinates, independent of face geometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped ContDiff Topology
namespace SteklovLean.HuberFaceCurveRegularity
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem tangential_deriv_ne_zero (F : ℝ → V) (t : ℝ)
    (HF : ContDiffAt ℝ ∞ F t) (Hreg : deriv F t≠0)
    (Hnormal : (fun s ↦ F s 0)=ᶠ[𝓝 t] (fun _ ↦ (0:ℝ))) :
    deriv (fun s ↦ F s 1) t≠0 := by
  have Hcoord (i : Fin 2) : deriv (fun s ↦ F s i) t=WithLp.ofLp (deriv F t) i := by
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t
      (HF.differentiableAt (by simp)).hasDerivAt |>.deriv
  have Hzero : WithLp.ofLp (deriv F t) 0=0 := by
    rw [←Hcoord 0,Hnormal.deriv_eq]
    simp
  intro hz
  apply Hreg
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  fin_cases i
  · exact Hzero
  · exact (Hcoord 1).symm.trans hz

/-- The local coordinate homeomorphism is DERIVED by the inverse function
 theorem, rather than supplied as an injectivity/coordinate certificate. -/
theorem exists_tangential_coordinate (F : ℝ → V) (t : ℝ)
    (HF : ContDiffAt ℝ ∞ F t) (Hreg : deriv F t≠0)
    (Hnormal : (fun s ↦ F s 0)=ᶠ[𝓝 t] (fun _ ↦ (0:ℝ))) :
    ∃ Q : OpenPartialHomeomorph ℝ ℝ,
      (Q : ℝ → ℝ)=(fun s ↦ F s 1) ∧ t∈Q.source ∧
      deriv (fun s ↦ F s 1) t≠0 := by
  have Hsmooth : ContDiffAt ℝ ∞ (fun s ↦ F s 1) t :=
    (show ContDiff ℝ ∞ (EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ) from
      ContinuousLinearMap.contDiff _).contDiffAt.comp t HF
  have Hnonzero := tangential_deriv_ne_zero F t HF Hreg Hnormal
  have Hstrict := Hsmooth.hasStrictDerivAt (by simp)
  have H := Hstrict.hasStrictFDerivAt_equiv Hnonzero
  exact ⟨H.toOpenPartialHomeomorph _,H.toOpenPartialHomeomorph_coe,
    H.mem_toOpenPartialHomeomorph_source,Hnonzero⟩

end SteklovLean.HuberFaceCurveRegularity
