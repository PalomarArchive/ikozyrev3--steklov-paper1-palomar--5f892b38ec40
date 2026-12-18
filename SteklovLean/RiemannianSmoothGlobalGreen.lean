module

public import SteklovLean.RiemannianSmoothFiniteGreen
public import SteklovLean.FullChartIntrinsicMixedGreen

@[expose] public section

/-! # Global smooth intrinsic Green with physical boundary length -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianSmoothGlobalGreen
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

open FullChartBoundaryPartition FullChartCompactBoundaryInteriorPartition
open FullChartCompactBoundaryInteriorDecomposition

/-- Full first Green identity for every compactly supported smooth test.
Both measures and the outward normal are constructed from the supplied metric;
no vanishing boundary trace or ready-made Green identity is assumed. -/
theorem green {u f : M → ℝ}
    (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ u)
    (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) 1 f) (hfc : HasCompactSupport f) :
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
  obtain ⟨r, P, _hcover, K, W, Q, gi, _hK, _hfK, _hbK, _hQ, hg,
    hdecomp, hgsupp, hgzero⟩ :=
    exists_boundaryInteriorDecomposition 𝓙 C hb f hfc
  let fb : M → ℝ := ∑ i : Fin r, fun p ↦ Q.weights i p * f p
  have hfb_smooth : ContMDiff 𝓙 𝓘(ℝ, ℝ) 1 fb := by
    have hs := ContMDiff.sum (t := Finset.univ)
      (fun i _ ↦ ((Q.weights i).contMDiff.of_le (by norm_num)).mul hf)
    convert hs using 1
    funext p
    simp only [fb, Finset.sum_apply, Pi.mul_apply]
  have hg_smooth : ContMDiff 𝓙 𝓘(ℝ, ℝ) 1 gi := by
    rw [hg]
    exact (W.interiorWeight.contMDiff.of_le (by norm_num)).mul hf
  have hg_compact : HasCompactSupport gi := by
    rw [hg]
    exact hfc.mul_left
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
  have hBGreen := RiemannianSmoothFiniteGreen.finite_green e C g hb P hu
    (hfb_smooth.of_le (by norm_num)) hfb_cover
  have hi := FullChartIntrinsicInteriorFiniteGreen.finite_green 𝓙
    (halfSpaceBasis e).addHaar (halfSpaceBasis e) C (hu.of_le (by simp)) hg_smooth hg_compact hgsupp
  have hdecomp' : f = fb + gi := by
    exact hdecomp
  let en_f : M → ℝ := fun p ↦
    inner ℝ (ContGrad.grad 𝓙 u p) (ContGrad.grad 𝓙 f p)
  let en_b : M → ℝ := fun p ↦
    inner ℝ (ContGrad.grad 𝓙 u p) (ContGrad.grad 𝓙 fb p)
  let en_i : M → ℝ := fun p ↦
    inner ℝ (ContGrad.grad 𝓙 u p) (ContGrad.grad 𝓙 gi p)
  let lp_f : M → ℝ := fun p ↦
    RiemannianSmoothChartFlux.laplacianField 𝓙 u p * f p
  let lp_b : M → ℝ := fun p ↦
    RiemannianSmoothChartFlux.laplacianField 𝓙 u p * fb p
  let lp_i : M → ℝ := fun p ↦
    RiemannianSmoothChartFlux.laplacianField 𝓙 u p * gi p
  have hi_eq : (∫ p, en_i p ∂rm) = -∫ p, lp_i p ∂rm := by
    exact hi.2.2
  have hen : en_f = en_b + en_i := by
    funext p
    simp only [en_f, en_b, en_i, Pi.add_apply]
    rw [hdecomp', ContGrad.grad_add 𝓙
      (hfb_smooth.mdifferentiable (by simp))
      (hg_smooth.mdifferentiable (by simp)) p, inner_add_right]
  have hlp : lp_f = lp_b + lp_i := by
    funext p
    simp only [lp_f, lp_b, lp_i, Pi.add_apply]
    rw [congrFun hdecomp' p]
    simp only [Pi.add_apply, mul_add]
  have hνb : ∀ᵐ p ∂ν, p ∈ (𝓙).boundary M := by
    rw [← (boundaryMeasure_spec e C g₁ hb).2.1]
    exact ae_restrict_mem hb.measurableSet
  have hBd : (fun p ↦ normalReading e u p * f p) =ᵐ[ν]
      (fun p ↦ normalReading e u p * fb p) := by
    filter_upwards [hνb] with p hp
    rw [congrFun hdecomp' p]
    simp only [Pi.add_apply, hgzero p hp, add_zero]
  have hBdEq := integral_congr_ae hBd
  refine ⟨?_, ?_, hBGreen.2.2.1.congr hBd.symm, ?_⟩
  · change Integrable en_f rm
    rw [hen]
    exact hBGreen.1.add hi.1
  · change Integrable lp_f rm
    rw [hlp]
    exact hBGreen.2.1.add hi.2.1
  · change (∫ p, en_f p ∂rm) = (∫ p, normalReading e u p * f p ∂ν) - ∫ p, lp_f p ∂rm
    rw [hen]
    change (∫ p, en_b p + en_i p ∂rm) =
      (∫ p, normalReading e u p * f p ∂ν) - ∫ p, lp_f p ∂rm
    rw [integral_add hBGreen.1 hi.1, hlp]
    change (∫ p, en_b p ∂rm) + (∫ p, en_i p ∂rm) =
      (∫ p, normalReading e u p * f p ∂ν) - (∫ p, lp_b p + lp_i p ∂rm)
    rw [integral_add hBGreen.2.1 hi.2.1, hBGreen.2.2.2, hi_eq, hBdEq]
    ring

end SteklovLean.RiemannianSmoothGlobalGreen

/-- info: 'SteklovLean.RiemannianSmoothGlobalGreen.green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothGlobalGreen.green
