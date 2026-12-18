module

public import SteklovLean.FullChartIntrinsicPhysicalTestGreen
public import SteklovLean.FullChartFinitePhysicalTests

@[expose] public section

/-! # Finite assembly of intrinsic Dirichlet Green

Local physical Green identities are extended by zero from their chart
sources and summed over the partition constructed from the test support.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicFiniteGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartIntrinsicPhysicalTestGreen FullChartFinitePhysicalTests
open FullChartAffineWeakJet

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- The canonical intrinsic area measure with the chart basis Haar
normalization used throughout the intrinsic local calculation. -/
def intrinsicMeasure : Measure M :=
  Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)

local notation "rm" => intrinsicMeasure e

/-- Finite physical assembly for a `C¹` Dirichlet test whose support is
covered by the prescribed patch regions. -/
theorem finite_green_zeroBoundary {r : ℕ} (P : Fin r → Patch I C)
    {u f : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0)
    (hcover : ∀ p ∈ tsupport f, ∃ i, p ∈ (P i).region) :
    Integrable (fun p ↦ inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p)) rm ∧
    Integrable (fun p ↦ RiemannianSmoothChartFlux.laplacianField I u p * f p) rm ∧
    (∫ p, inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p) ∂rm) =
      -∫ p, RiemannianSmoothChartFlux.laplacianField I u p * f p ∂rm := by
  classical
  obtain ⟨ψ, hψ, hsum, hzero⟩ :=
    exists_localized_tests_zero_of_zero I C P hf hcover
  let en : Fin r → M → ℝ := fun i p ↦
    inner ℝ (ContGrad.grad I u p) (ContGrad.grad I (ψ i) p)
  let lp : Fin r → M → ℝ := fun i p ↦
    RiemannianSmoothChartFlux.laplacianField I u p * ψ i p
  have hψzero (i : Fin r) : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → ψ i p = 0 := by
    intro p hp
    exact hzero i p (hfzero p hp)
  have hi (i : Fin r) := physical_green_zeroBoundary e C (P i)
    hu (hψ i).1 (hψzero i) (hψ i).2
  have hsource (i : Fin r) : MeasurableSet
      (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source :=
    (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).open_source.measurableSet
  have hEnZero (i : Fin r) (p : M)
      (hp : p ∉ (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source) :
      en i p = 0 := by
    have hnot : p ∉ tsupport (ψ i) := fun hs ↦ hp (by
      simpa only [extChartAt_source] using (P i).core_subset_source ((hψ i).2 hs))
    simp only [en, ContGrad.grad_eq_zero_of_notMem_tsupport I hnot, inner_zero_right]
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
  have hiGlobal (i : Fin r) : (∫ p, en i p ∂rm) = -∫ p, lp i p ∂rm := by
    have hE := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := rm) (hEnZero i)
    have hL := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := rm) (hLpZero i)
    rw [← hE, ← hL]
    exact (hi i).2.2
  have hfun : (∑ i, ψ i) = f := by
    funext p
    simpa only [Finset.sum_apply] using hsum p
  have hgrad (p : M) : ContGrad.grad I f p = ∑ i, ContGrad.grad I (ψ i) p := by
    rw [← hfun]
    exact grad_sum I Finset.univ ψ
      (fun i ↦ (hψ i).1.mdifferentiable one_ne_zero) p
  have hEn : (fun p ↦ inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p)) =
      (fun p ↦ ∑ i, en i p) := by
    funext p
    rw [hgrad p, inner_sum]
  have hLp : (fun p ↦ RiemannianSmoothChartFlux.laplacianField I u p * f p) =
      (fun p ↦ ∑ i, lp i p) := by
    funext p
    rw [← hsum p, Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · rw [hEn]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ hEnInt i)
  · rw [hLp]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ hLpInt i)
  · rw [hEn, integral_finsetSum Finset.univ (fun i _ ↦ hEnInt i)]
    rw [hLp, integral_finsetSum Finset.univ (fun i _ ↦ hLpInt i)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ hiGlobal i)

end SteklovLean.FullChartIntrinsicFiniteGreen

/-- info: 'SteklovLean.FullChartIntrinsicFiniteGreen.finite_green_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicFiniteGreen.finite_green_zeroBoundary
