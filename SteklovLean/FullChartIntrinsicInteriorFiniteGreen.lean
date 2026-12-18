module

public import SteklovLean.FullChartIntrinsicInteriorSmoothGreen
public import SteklovLean.FullChartFinitePhysicalTests

@[expose] public section

/-!
# Finite intrinsic Green assembly for compact interior tests

The interior compact-cover partition localizes an arbitrary compactly
supported smooth physical test into genuine full-chart plateau pieces.  The
local physical Green identity is then summed exactly; no boundary chart or
model replacement is used.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicInteriorFiniteGreen

open BoundaryInteriorAtlas FullChartCompactPartition
open FullChartInteriorCompactCover FullChartIntrinsicInteriorSmoothGreen

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

include C
/-- Every smooth compact test supported in the manifold interior satisfies
the genuine physical first Green identity. -/
theorem finite_green {u f : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfc : HasCompactSupport f) (hfint : tsupport f ⊆ I.interior M) :
    let rm := Pointwise.riemannianMeasure I μ b
    Integrable (fun p ↦ inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p)) rm ∧
    Integrable (fun p ↦ RiemannianSmoothChartFlux.laplacianField I u p * f p) rm ∧
    (∫ p, inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p) ∂rm) =
      -∫ p, RiemannianSmoothChartFlux.laplacianField I u p * f p ∂rm := by
  classical
  dsimp only
  obtain ⟨N, index, P, Q, hP, hsub, _⟩ :=
    FullChartInteriorCompactCover.exists_partition I C hfc.isCompact hfint
  let q : Fin N → M → ℝ := fun i p ↦ Q i p * f p
  have hq (i : Fin N) : ContMDiff I 𝓘(ℝ, ℝ) 1 (q i) := by
    exact ((Q i).contMDiff.of_le (by norm_num)).mul hf
  have hqsub (i : Fin N) : tsupport (q i) ⊆ (P i).region := by
    exact tsupport_mul_subset_left.trans (hsub i)
  have hi (i : Fin N) := physical_green I b (P i) μ
    (hP i).2.1 (hP i).2.2 hu (hq i) (hqsub i)
  have hsum (p : M) : ∑ i, q i p = f p := by
    rw [← Finset.sum_mul]
    by_cases hp : p ∈ tsupport f
    · have hone : ∑ i, Q i p = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using Q.sum_eq_one hp
      rw [hone, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  have hfun : (∑ i, q i) = f := by
    funext p
    simpa only [Finset.sum_apply] using hsum p
  let en : Fin N → M → ℝ := fun i p ↦
    inner ℝ (ContGrad.grad I u p) (ContGrad.grad I (q i) p)
  let lp : Fin N → M → ℝ := fun i p ↦
    RiemannianSmoothChartFlux.laplacianField I u p * q i p
  have hgrad (p : M) :
      ContGrad.grad I f p = ∑ i, ContGrad.grad I (q i) p := by
    rw [← hfun]
    exact FullChartFinitePhysicalTests.grad_sum I Finset.univ q
      (fun i ↦ (hq i).mdifferentiable (by norm_num)) p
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
    exact integrable_finsetSum Finset.univ (fun i _ ↦ (hi i).1)
  · rw [hLp]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ (hi i).2.1)
  · rw [hEn, integral_finsetSum Finset.univ (fun i _ ↦ (hi i).1)]
    rw [hLp, integral_finsetSum Finset.univ (fun i _ ↦ (hi i).2.1)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ (hi i).2.2)

end SteklovLean.FullChartIntrinsicInteriorFiniteGreen

section AxiomCheck

/-- info: 'SteklovLean.FullChartIntrinsicInteriorFiniteGreen.finite_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicInteriorFiniteGreen.finite_green

end AxiomCheck
