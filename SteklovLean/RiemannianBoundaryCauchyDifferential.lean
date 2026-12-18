module

public import SteklovLean.BoundaryCauchyDifferential
public import SteklovLean.RiemannianBoundaryConormal

@[expose] public section

/-! # Full boundary differential from intrinsic Cauchy data

The tangential derivative of a zero boundary reading vanishes independently
of the metric. The actual outward intrinsic conormal has nonzero normal
coefficient, so its zero reading annihilates the other chart direction.
-/

noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianBoundaryCauchyDifferential

open FullChartAffineWeakJet RiemannianChartConormal
open ImmersionChartConormal (axis)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Zero physical boundary values and intrinsic normal derivative annihilate
the full differential. No immersion or harmonicity is required for this step. -/
theorem differential_eq_zero {f : M → ℝ} (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) 1 f)
    (hzero : ∀ p ∈ (𝓙).boundary M, f p = 0)
    (hnormal : ∀ p ∈ (𝓙).boundary M, mvfderiv 𝓙 f p (conormal 𝓙 b p p) = 0)
    (p : M) (hp : p ∈ (𝓙).boundary M) : mvfderiv 𝓙 f p = 0 := by
  let l := (mvfderiv 𝓙 f p).toLinearMap
  have ht : l (axis b p 1 p) = 0 := BoundaryCauchyDifferential.tangent_eq_zero e hf hzero p hp
  have hn : l (conormal 𝓙 b p p) = 0 := hnormal p hp
  have he : l (conormal 𝓙 b p p) =
      conormalCoeff 𝓙 b p 0 p * l (axis b p 0 p) +
      conormalCoeff 𝓙 b p 1 p * l (axis b p 1 p) := by
    simp only [conormal_eq_coefficients, map_add, map_smul, smul_eq_mul]
  rw [hn, ht, mul_zero, add_zero] at he
  have hc : conormalCoeff 𝓙 b p 0 p ≠ 0 := by
    simp only [conormalCoeff, ite_true]
    exact neg_ne_zero.mpr (normalScale_pos 𝓙 b p p (mem_chart_source (EuclideanHalfSpace 2) p)).ne'
  have hn0 : l (axis b p 0 p) = 0 := (mul_eq_zero.mp he.symm).resolve_left hc
  let T := trivializationAt E (TangentSpace 𝓙) p
  let L : E →ₗ[ℝ] ℝ := l.comp (T.symmL ℝ p).toLinearMap
  have hL : L = 0 := by
    apply (halfSpaceBasis e).ext
    intro i
    fin_cases i
    · exact hn0
    · exact ht
  ext v
  change l v = 0
  have h := DFunLike.congr_fun hL (T.continuousLinearMapAt ℝ p v)
  change l (T.symmL ℝ p (T.continuousLinearMapAt ℝ p v)) = 0 at h
  simpa only [T.symmL_continuousLinearMapAt (R := ℝ) (mem_chart_source (EuclideanHalfSpace 2) p)] using h

end SteklovLean.RiemannianBoundaryCauchyDifferential

/-- info: 'SteklovLean.RiemannianBoundaryCauchyDifferential.differential_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryCauchyDifferential.differential_eq_zero
