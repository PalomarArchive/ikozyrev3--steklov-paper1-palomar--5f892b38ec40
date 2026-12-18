module

public import SteklovLean.FullChartIntrinsicFiniteGreen
public import SteklovLean.FullChartIntrinsicInteriorFiniteGreen
public import SteklovLean.FullChartCompactBoundaryInteriorDecomposition

@[expose] public section

/-!
# Global intrinsic Green identity from boundary and interior patches

A compactly supported smooth Dirichlet test is split by one genuine physical
partition into finitely many boundary pieces and one interior piece.  The
existing boundary and interior Green theorems apply to those two parts and
their identities are then recombined on the original manifold.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicMixedGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartCompactBoundaryInteriorPartition
open FullChartCompactBoundaryInteriorDecomposition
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
local notation "rm" =>
  FullChartIntrinsicFiniteGreen.intrinsicMeasure e

include C
/-- The genuine global first Green identity for every compactly supported
smooth test with zero physical boundary values.  There is no chart-cover
hypothesis in the conclusion. -/
theorem mixed_green_zeroBoundary {u f : M → ℝ}
    (hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f)
    (hfzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0) :
    Integrable (fun p ↦ inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p)) rm ∧
    Integrable (fun p ↦ RiemannianSmoothChartFlux.laplacianField I u p * f p) rm ∧
    (∫ p, inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p) ∂rm) =
      -∫ p, RiemannianSmoothChartFlux.laplacianField I u p * f p ∂rm := by
  classical
  obtain ⟨r, P, _hcover, K, W, Q, g, _hK, _hfK, _hbK, _hQ, hg,
    hdecomp, hgsupp, _hgzero⟩ :=
    exists_boundaryInteriorDecomposition I C hboundary f hfc
  let fb : M → ℝ := ∑ i : Fin r, fun p ↦ Q.weights i p * f p
  have hfb_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ fb := by
    have hs := ContMDiff.sum (t := Finset.univ)
      (fun i _ ↦ (Q.weights i).contMDiff.mul hf)
    convert hs using 1
    funext p
    simp only [fb, Finset.sum_apply, Pi.mul_apply]
  have hg_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := by
    rw [hg]
    exact W.interiorWeight.contMDiff.mul hf
  have hg_compact : HasCompactSupport g := by
    rw [hg]
    exact hfc.mul_left
  have hfb_zero : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → fb p = 0 := by
    intro p hp
    simp only [fb, Finset.sum_apply, hfzero p hp, mul_zero, Finset.sum_const_zero]
  have hsupport_sum (s : Finset (Fin r)) :
      tsupport (∑ i ∈ s, fun p ↦ Q.weights i p * f p) ⊆
        ⋃ i, (P i).region := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
        rw [Finset.sum_insert his]
        refine (tsupport_add _ _).trans (union_subset ?_ ?_)
        · exact tsupport_mul_subset_left.trans (Q.support_subset_region i) |>.trans
            (subset_iUnion (fun j ↦ (P j).region) i)
        · exact ih
  have hfb_cover : ∀ p ∈ tsupport fb, ∃ i, p ∈ (P i).region := by
    intro p hp
    have hp' : p ∈ ⋃ i, (P i).region := by
      apply hsupport_sum Finset.univ
      have heq :
          (∑ i ∈ (Finset.univ : Finset (Fin r)),
            fun p ↦ Q.weights i p * f p) = fb := by
        simp [fb]
      exact heq.symm ▸ hp
    exact mem_iUnion.mp hp'
  have hb := FullChartIntrinsicFiniteGreen.finite_green_zeroBoundary e C P hu
    (hfb_smooth.of_le (by norm_num)) hfb_zero hfb_cover
  have hi := FullChartIntrinsicInteriorFiniteGreen.finite_green I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e) C hu (hg_smooth.of_le (by norm_num)) hg_compact hgsupp
  have hdecomp' : f = fb + g := by
    exact hdecomp
  let en_f : M → ℝ := fun p ↦
    inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p)
  let en_b : M → ℝ := fun p ↦
    inner ℝ (ContGrad.grad I u p) (ContGrad.grad I fb p)
  let en_i : M → ℝ := fun p ↦
    inner ℝ (ContGrad.grad I u p) (ContGrad.grad I g p)
  let lp_f : M → ℝ := fun p ↦
    RiemannianSmoothChartFlux.laplacianField I u p * f p
  let lp_b : M → ℝ := fun p ↦
    RiemannianSmoothChartFlux.laplacianField I u p * fb p
  let lp_i : M → ℝ := fun p ↦
    RiemannianSmoothChartFlux.laplacianField I u p * g p
  have hi_eq : (∫ p, en_i p ∂rm) = -∫ p, lp_i p ∂rm := by
    exact hi.2.2
  have hen : en_f = en_b + en_i := by
    funext p
    simp only [en_f, en_b, en_i, Pi.add_apply]
    rw [hdecomp', ContGrad.grad_add I
      (hfb_smooth.mdifferentiable (by simp))
      (hg_smooth.mdifferentiable (by simp)) p, inner_add_right]
  have hlp : lp_f = lp_b + lp_i := by
    funext p
    simp only [lp_f, lp_b, lp_i, Pi.add_apply]
    rw [congrFun hdecomp' p]
    simp only [Pi.add_apply, mul_add]
  refine ⟨?_, ?_, ?_⟩
  · change Integrable en_f rm
    rw [hen]
    exact hb.1.add hi.1
  · change Integrable lp_f rm
    rw [hlp]
    exact hb.2.1.add hi.2.1
  · change (∫ p, en_f p ∂rm) = -∫ p, lp_f p ∂rm
    rw [hen]
    change (∫ p, en_b p + en_i p ∂rm) = -∫ p, lp_f p ∂rm
    rw [integral_add hb.1 hi.1, hlp]
    change (∫ p, en_b p ∂rm) + (∫ p, en_i p ∂rm) =
      -(∫ p, lp_b p + lp_i p ∂rm)
    rw [integral_add hb.2.1 hi.2.1, hb.2.2, hi_eq]
    ring

end SteklovLean.FullChartIntrinsicMixedGreen

section AxiomCheck

/-- info: 'SteklovLean.FullChartIntrinsicMixedGreen.mixed_green_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicMixedGreen.mixed_green_zeroBoundary

end AxiomCheck
