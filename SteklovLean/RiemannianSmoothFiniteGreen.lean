module

public import SteklovLean.RiemannianSmoothPhysicalGreen
public import SteklovLean.FullChartIntrinsicFiniteGreen

@[expose] public section

/-! # Finite assembly of smooth intrinsic Green with its physical boundary term -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianSmoothFiniteGreen
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open RiemannianSmoothGreenBoundary RiemannianGlobalBoundaryMeasure
open FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartGlobalBoundaryMeasure (coreBoundary isCompact_coreBoundary coreBoundary_subset_source)

abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : Model2 ≃L[ℝ] Model2)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ Model2
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "g₁" => RiemannianSmoothPhysicalGreen.metricC1 e g
local notation "ν" => boundaryMeasure e C g₁ hb

open FullChartFinitePhysicalTests FullChartIntrinsicPhysicalTestGreen
local notation "rm" => FullChartIntrinsicFiniteGreen.intrinsicMeasure e

/-- Finite physical Green for C1 tests covered by boundary patch regions.
The normal term uses the canonical length measure on the original surface. -/
theorem finite_green {r : ℕ} (P : Fin r → Patch 𝓙 C)
    {u f : M → ℝ} (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ u)
    (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) 1 f)
    (hcover : ∀ p ∈ tsupport f, ∃ i, p ∈ (P i).region) :
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  Integrable (fun p ↦ inner ℝ (ContGrad.grad 𝓙 u p) (ContGrad.grad 𝓙 f p)) rm ∧
    Integrable (fun p ↦ RiemannianSmoothChartFlux.laplacianField 𝓙 u p * f p) rm ∧
    Integrable (fun p ↦ normalReading e u p * f p) ν ∧
    (∫ p, inner ℝ (ContGrad.grad 𝓙 u p) (ContGrad.grad 𝓙 f p) ∂rm) =
      (∫ p, normalReading e u p * f p ∂ν) -
        ∫ p, RiemannianSmoothChartFlux.laplacianField 𝓙 u p * f p ∂rm := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  classical
  obtain ⟨ψ, hψ, hsum, _hzero⟩ :=
    exists_localized_tests_zero_of_zero 𝓙 C P hf hcover
  let en : Fin r → M → ℝ := fun i p ↦
    inner ℝ (ContGrad.grad 𝓙 u p) (ContGrad.grad 𝓙 (ψ i) p)
  let lp : Fin r → M → ℝ := fun i p ↦
    RiemannianSmoothChartFlux.laplacianField 𝓙 u p * ψ i p
  let bd : Fin r → M → ℝ := fun i p ↦ normalReading e u p * ψ i p
  have hi (i : Fin r) := RiemannianSmoothPhysicalGreen.physical_green e C g hb (P i)
    hu (hψ i).1 (hψ i).2
  have hsource (i : Fin r) : MeasurableSet
      (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source :=
    (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).open_source.measurableSet
  have hEnZero (i : Fin r) (p : M)
      (hp : p ∉ (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source) :
      en i p = 0 := by
    have hnot : p ∉ tsupport (ψ i) := fun hs ↦ hp (by
      simpa only [extChartAt_source] using (P i).core_subset_source ((hψ i).2 hs))
    simp only [en, ContGrad.grad_eq_zero_of_notMem_tsupport 𝓙 hnot, inner_zero_right]
  have hLpZero (i : Fin r) (p : M)
      (hp : p ∉ (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source) :
      lp i p = 0 := by
    have hnot : p ∉ tsupport (ψ i) := fun hs ↦ hp (by
      simpa only [extChartAt_source] using (P i).core_subset_source ((hψ i).2 hs))
    simp only [lp, image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hEnInt (i : Fin r) : Integrable (en i) rm := by
    have hs : IntegrableOn (en i)
        (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source rm :=
      (hi i).1
    have hc : IntegrableOn (en i)
        ((chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source)ᶜ rm := by
      apply integrableOn_zero.congr_fun
      · intro p hp
        exact (hEnZero i p hp).symm
      · exact (hsource i).compl
    have hall := hs.union hc
    simpa only [union_compl_self, integrableOn_univ] using hall
  have hLpInt (i : Fin r) : Integrable (lp i) rm := by
    have hs : IntegrableOn (lp i)
        (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source rm :=
      (hi i).2.1
    have hc : IntegrableOn (lp i)
        ((chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source)ᶜ rm := by
      apply integrableOn_zero.congr_fun
      · intro p hp
        exact (hLpZero i p hp).symm
      · exact (hsource i).compl
    have hall := hs.union hc
    simpa only [union_compl_self, integrableOn_univ] using hall
  have hBdInt (i : Fin r) : Integrable (bd i) ν := (hi i).2.2.1
  have hiGlobal (i : Fin r) : (∫ p, en i p ∂rm) =
      (∫ p, bd i p ∂ν) - ∫ p, lp i p ∂rm := by
    have hE := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := rm) (hEnZero i)
    have hL := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := rm) (hLpZero i)
    rw [← hE, ← hL]
    exact (hi i).2.2.2
  have hfun : (∑ i, ψ i) = f := by
    funext p
    simpa only [Finset.sum_apply] using hsum p
  have hgrad (p : M) : ContGrad.grad 𝓙 f p = ∑ i, ContGrad.grad 𝓙 (ψ i) p := by
    rw [← hfun]
    exact grad_sum 𝓙 Finset.univ ψ
      (fun i ↦ (hψ i).1.mdifferentiable one_ne_zero) p
  have hEn : (fun p ↦ inner ℝ (ContGrad.grad 𝓙 u p) (ContGrad.grad 𝓙 f p)) =
      (fun p ↦ ∑ i, en i p) := by
    funext p
    rw [hgrad p, inner_sum]
  have hLp : (fun p ↦ RiemannianSmoothChartFlux.laplacianField 𝓙 u p * f p) =
      (fun p ↦ ∑ i, lp i p) := by
    funext p
    rw [← hsum p, Finset.mul_sum]
  have hBd : (fun p ↦ normalReading e u p * f p) = (fun p ↦ ∑ i, bd i p) := by
    funext p
    rw [← hsum p, Finset.mul_sum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hEn]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ hEnInt i)
  · rw [hLp]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ hLpInt i)
  · rw [hBd]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ hBdInt i)
  · rw [hEn, integral_finsetSum Finset.univ (fun i _ ↦ hEnInt i)]
    rw [hLp, integral_finsetSum Finset.univ (fun i _ ↦ hLpInt i)]
    rw [hBd, integral_finsetSum Finset.univ (fun i _ ↦ hBdInt i)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ hiGlobal i)

end SteklovLean.RiemannianSmoothFiniteGreen

/-- info: 'SteklovLean.RiemannianSmoothFiniteGreen.finite_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothFiniteGreen.finite_green
