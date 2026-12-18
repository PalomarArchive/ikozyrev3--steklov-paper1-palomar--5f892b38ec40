module

public import SteklovLean.Palomar.Paper1.BridgeV2.Definitions
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A genuine ambient extension in the fixed chart has the original
immersion differential. This also works at boundary chart centres. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold Filter
open scoped Manifold ContDiff Topology
namespace Palomar.Paper1.BridgeV2
variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} {G : V2.Geometry (M := M) L} (S : V2.Exterior G n) (p : M)

theorem reading_fderiv_eq {f : Plane → (EuclideanSpace ℝ (Fin n))}
    (hf : ContDiffAt ℝ 2 f (extChartAt I p p))
    (heq : (fun q ↦ f (extChartAt I p q)) =ᶠ[𝓝 p] S.position) :
    fderiv ℝ f (extChartAt I p p) = (mfderiv I 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) S.position p) := by
  have hfd : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) f (extChartAt I p p) :=
    (hf.differentiableAt (by norm_num)).mdifferentiableAt
  have hcd : MDifferentiableAt I 𝓘(ℝ, Plane) (extChartAt I p) p :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  apply ContinuousLinearMap.ext
  intro v
  have h := mfderiv_comp_apply p hfd hcd (show TangentSpace I p from v)
  have hpos := congrArg (fun L ↦ L (show TangentSpace I p from v)) (heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)))))
  change mfderiv I 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) (fun q ↦ f (extChartAt I p q)) p v =
    (mfderiv I 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) S.position p) v at hpos
  have hc := congrArg (fun L ↦ L (show TangentSpace I p from v))
    (mfderiv_extChartAt_self (I := I) (x := p))
  change mfderiv I 𝓘(ℝ, Plane) (extChartAt I p) p v = v at hc
  rw [hc] at h
  have hn := congrArg (fun L ↦ L v) (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := extChartAt I p p))
  change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) f (extChartAt I p p) v =
    fderiv ℝ f (extChartAt I p p) v at hn
  exact hn.symm.trans (h.symm.trans hpos)

theorem reading_fderiv_injective {f : Plane → (EuclideanSpace ℝ (Fin n))}
    (hf : ContDiffAt ℝ 2 f (extChartAt I p p))
    (heq : (fun q ↦ f (extChartAt I p q)) =ᶠ[𝓝 p] S.position) :
    Function.Injective (fderiv ℝ f (extChartAt I p p)) := by
  rw [reading_fderiv_eq S p hf heq]
  exact S.immersion p

end Palomar.Paper1.BridgeV2
