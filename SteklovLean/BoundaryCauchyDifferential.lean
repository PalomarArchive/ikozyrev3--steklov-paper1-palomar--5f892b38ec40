module

public import SteklovLean.FullChartBoundaryLength

@[expose] public section

/-! Vanishing of the genuine differential from zero boundary Cauchy data. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryCauchyDifferential
open ImmersionCoordinates ImmersionChartConormal FullChartAffineWeakJet
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartBoundaryLength
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

set_option backward.isDefEq.respectTransparency false in
/-- The derivative along the actual physical boundary curve is the tangential
reading of the original scalar differential. -/
theorem deriv_boundary_scalar (c : M) (z : E)
    (hz : z ∈ frontier (range I)) {t : ℝ} (ht : t ∈ parameterDomain e z c)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    deriv (fun s ↦ f (physicalPoint e z c s)) t =
      mvfderiv I f (physicalPoint e z c t) (axis b c 1 (physicalPoint e z c t)) := by
  have hF := (hf.contMDiffAt (x := physicalPoint e z c t)).mdifferentiableAt (by simp)
  have hP := (contMDiffAt_physicalPoint e z c hz ht).mdifferentiableAt (by simp)
  calc
    _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ physicalPoint e z c) t 1 := by
      rw [mfderiv_eq_fderiv]
      rfl
    _ = mvfderiv I f (physicalPoint e z c t)
        (mfderiv 𝓘(ℝ, ℝ) I (physicalPoint e z c) t 1) :=
      DFunLike.congr_fun (mfderiv_comp t hF hP) 1
    _ = _ := congrArg (mvfderiv I f (physicalPoint e z c t))
      (mfderiv_physicalPoint_one e z c hz ht)

/-- Zero boundary values imply a zero derivative in the true boundary tangent direction. -/
theorem tangent_eq_zero {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hzero : ∀ p ∈ (I).boundary M, f p = 0) (p : M) (hp : p ∈ (I).boundary M) :
    mvfderiv I f p (axis b p 1 p) = 0 := by
  let z := extChartAt I p p
  have hz : z ∈ frontier (range I) := hp
  have ht : 0 ∈ parameterDomain e z p := zero_mem_parameterDomain e z p (mem_extChartAt_target p)
  have hpoint : physicalPoint e z p 0 = p := by
    simp only [physicalPoint, linePoint, zero_smul, add_zero, z,
      (extChartAt I p).left_inv (mem_extChartAt_source p)]
  have he : (fun t ↦ f (physicalPoint e z p t)) =ᶠ[𝓝 0] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [(isOpen_parameterDomain e z p hz).mem_nhds ht] with t htd
    exact hzero _ (physicalPoint_isBoundaryPoint e z p hz htd)
  have hd := deriv_boundary_scalar e p z hz ht hf
  have hzder : deriv (fun t ↦ f (physicalPoint e z p t)) 0 = 0 := by
    rw [he.deriv_eq]
    exact deriv_const _ _
  rw [hpoint] at hd
  exact hd.symm.trans hzder

/-- Zero value and zero original unit-conormal reading annihilate the entire
scalar differential at the original boundary, not just its normal coordinate. -/
theorem differential_eq_zero (F : C2Immersion (M := M) I)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hzero : ∀ p ∈ (I).boundary M, f p = 0)
    (hnormal : ∀ p ∈ (I).boundary M, mvfderiv I f p (conormal F b p p) = 0)
    (p : M) (hp : p ∈ (I).boundary M) : mvfderiv I f p = 0 := by
  let l := (mvfderiv I f p).toLinearMap
  have ht : l (axis b p 1 p) = 0 := tangent_eq_zero e hf hzero p hp
  have hn : l (conormal F b p p) = 0 := hnormal p hp
  have he := covector_conormal F b p p l
  rw [hn, ht, mul_zero, add_zero] at he
  have hc : conormalCoeff F b p 0 p ≠ 0 := by
    simp only [conormalCoeff, ite_true]
    exact neg_ne_zero.mpr (normalScale_pos F b p p (mem_chart_source (EuclideanHalfSpace 2) p)).ne'
  have hn0 : l (axis b p 0 p) = 0 := (mul_eq_zero.mp he.symm).resolve_left hc
  let T := trivializationAt E (TangentSpace I) p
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

end SteklovLean.BoundaryCauchyDifferential

/-- info: 'SteklovLean.BoundaryCauchyDifferential.deriv_boundary_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCauchyDifferential.deriv_boundary_scalar

/-- info: 'SteklovLean.BoundaryCauchyDifferential.tangent_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCauchyDifferential.tangent_eq_zero

/-- info: 'SteklovLean.BoundaryCauchyDifferential.differential_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCauchyDifferential.differential_eq_zero
