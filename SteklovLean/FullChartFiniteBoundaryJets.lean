module

public import SteklovLean.FullChartFiniteBoundaryOverlap
public import SteklovLean.FullChartFiniteFractionalScale
public import SteklovLean.FullChartConormalTrace

@[expose] public section

/-!
# Original geometric fractional jets on a constructed finite boundary cover

Compact physical boundary geometry constructs a finite collection of genuine
patches. A single scale lies above every original jet/coefficient threshold.
All value, first, and metric conormal operators use that scale, and their
summed squared norms have one bound on the original compatible completion.
All actual compact pairwise overlaps have bounded H¹/²/H³/² pullbacks on
that same scale, including their literal fields and weak derivative readings.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology NNReal

namespace SteklovLean.FullChartFiniteBoundaryJets

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryTraceOperator
open FullChartConormalTrace FullChartFiniteBoundaryCover
open BoundaryLineFourierReading BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open BoundaryTangentialDerivative BoundaryRealL2 FullChartH12PullbackBounds FullChartBoundaryTransition
open FullChartFiniteBoundaryOverlap FullChartFiniteFractionalScale

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

set_option maxHeartbeats 800000 in
/-- Every finite collection of genuine patches has all its original value,
first, and metric conormal operators on a common geometry-chosen scale,
with one summed squared-norm bound before the completed input. All compact
pairwise overlaps have their actual bounded fractional pullbacks on this scale. -/
theorem exists_common_scale_operators {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    let X := UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    ∃ (scale : ℝ) (hs : 0 < scale)
      (T : Fin r → X →L[ℝ] B32 Unit) (G : Fin r → Fin 2 → X →L[ℝ] B12 Unit)
      (N : Fin r → X →L[ℝ] B12 Unit),
      (∀ i, G i 1 = (tangentialDerivative scale).comp (T i)) ∧
      (∀ i x,
        conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T i x) = lineFourier hs
          (coordinateTrace e μ C F rho δ hE hrho hpos (P i).chartIndex (P i).compact_buffer
            (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
            (P i).support_interior (P i).modelPoint_mem_frontier x) ∧
        (∀ k : Fin 2,
          conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (G i k x) = lineFourier hs
            (coordinateFirstTrace e μ C F rho δ hE hrho hpos (P i).chartIndex (P i).compact_buffer
              (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
              (P i).support_interior (P i).modelPoint_mem_frontier k x)) ∧
        ((i12 (N i x) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
          conormalField e μ C F rho δ hE hrho hpos (P i).chartIndex (P i).compact_buffer
            (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
            (P i).support_interior (P i).modelPoint_mem_frontier scale x)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x,
        (∑ i : Fin r, (‖T i x‖ ^ 2 + ∑ k : Fin 2, ‖G i k x‖ ^ 2 + ‖N i x‖ ^ 2)) ≤ B * ‖x‖ ^ 2) ∧
      ∀ i j : Fin r,
        (∀ t ∈ parameters e C (P i) (P j), |t| < scale * Real.pi / 2) ∧
        transition e (P i).modelPoint (P j).modelPoint (C.centres (P i).chartIndex) (C.centres (P j).chartIndex) ''
            parameters e C (P i) (P j) ⊆ Ioo (-scale * Real.pi) (scale * Real.pi) ∧
        (∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ → (∀ t ∉ parameters e C (P i) (P j), χ t = 0) →
          ∃ S : B12 Unit →L[ℝ] B12 Unit, ∃ A : ℝ, 0 ≤ A ∧ ∀ f : B12 Unit,
            ‖S f‖ ^ 2 ≤ A * ‖f‖ ^ 2 ∧
            (i12 (S f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
              pullbackField e (P i).modelPoint (P j).modelPoint
                (C.centres (P i).chartIndex) (C.centres (P j).chartIndex) χ scale scale f) ∧
        ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ parameters e C (P i) (P j) →
          ∃ S : B32 Unit →L[ℝ] B32 Unit, ∀ f : B32 Unit,
            ((i12 (j32 (S f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
              pullbackField e (P i).modelPoint (P j).modelPoint
                (C.centres (P i).chartIndex) (C.centres (P j).chartIndex) χ scale scale (j32 f)) ∧
            ((i12 (angularDerivative (S f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
              fun θ ↦ scale *
                (pullbackField e (P i).modelPoint (P j).modelPoint
                    (C.centres (P i).chartIndex) (C.centres (P j).chartIndex) (deriv χ) scale scale (j32 f) θ +
                  pullbackField e (P i).modelPoint (P j).modelPoint
                    (C.centres (P i).chartIndex) (C.centres (P j).chartIndex)
                    (fun t ↦ χ t * deriv (transition e (P i).modelPoint (P j).modelPoint
                      (C.centres (P i).chartIndex) (C.centres (P j).chartIndex)) t)
                    scale scale (tangentialDerivative scale f) θ)) := by
  classical
  dsimp only
  have Hlocal (i : Fin r) := exists_local_conormal_operators_above
    e μ C F rho δ hE hrho hpos (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
      (P i).support_interior (P i).modelPoint_mem_frontier
  choose lower hlower Hlocal using Hlocal
  obtain ⟨scale, hs, hscales, htransfers⟩ := exists_common_fractional_pullbacks
    e (fun ij : Fin r × Fin r ↦ (P ij.1).modelPoint) (fun ij ↦ (P ij.2).modelPoint)
      (fun ij ↦ C.centres (P ij.1).chartIndex) (fun ij ↦ C.centres (P ij.2).chartIndex)
      (fun ij ↦ (P ij.1).modelPoint_mem_frontier) (fun ij ↦ (P ij.2).modelPoint_mem_frontier)
      (fun ij ↦ parameters e C (P ij.1) (P ij.2))
      (fun ij ↦ isCompact_parameters e C (P ij.1) (P ij.2))
      (fun ij ↦ parameters_subset_overlap e C (P ij.1) (P ij.2))
      (fun ij ↦ max (lower ij.1) (lower ij.2))
  have hfit (i : Fin r) : lower i < scale :=
    (le_max_left (lower i) (lower i)).trans_lt (hscales (i, i)).1
  choose hsi B hB T G N hG Hjet using fun i : Fin r ↦ Hlocal i scale (hfit i)
  refine ⟨scale, hs, T, G, N, hG, fun i x ↦ ⟨(Hjet i x).1, (Hjet i x).2.1, (Hjet i x).2.2.1⟩,
    ⟨∑ i : Fin r, B i, Finset.sum_nonneg (fun i _ ↦ hB i), ?_⟩, ?_⟩
  · intro x
    calc
      _ ≤ ∑ i : Fin r, B i * ‖x‖ ^ 2 := Finset.sum_le_sum (fun i _ ↦ (Hjet i x).2.2.2)
      _ = _ := (Finset.sum_mul _ _ _).symm
  · intro i j
    exact ⟨(hscales (i, j)).2.1, (hscales (i, j)).2.2, htransfers (i, j)⟩

/-- Compactness of the actual boundary constructs the finite cover and
all original fractional jets on one common scale. The cover, local trace
operators, exact readings, finite-family norm bound and all actual compact
overlap pullbacks on the same scale are conclusions. -/
theorem exists_finite_boundary_operators
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    let X := UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    ∃ r : ℕ, ∃ P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C,
      (∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M, ∃ i : Fin r, p ∈ (P i).region) ∧
    ∃ (scale : ℝ) (hs : 0 < scale)
      (T : Fin r → X →L[ℝ] B32 Unit) (G : Fin r → Fin 2 → X →L[ℝ] B12 Unit)
      (N : Fin r → X →L[ℝ] B12 Unit),
      (∀ i, G i 1 = (tangentialDerivative scale).comp (T i)) ∧
      (∀ i x,
        conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T i x) = lineFourier hs
          (coordinateTrace e μ C F rho δ hE hrho hpos (P i).chartIndex (P i).compact_buffer
            (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
            (P i).support_interior (P i).modelPoint_mem_frontier x) ∧
        (∀ k : Fin 2,
          conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (G i k x) = lineFourier hs
            (coordinateFirstTrace e μ C F rho δ hE hrho hpos (P i).chartIndex (P i).compact_buffer
              (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
              (P i).support_interior (P i).modelPoint_mem_frontier k x)) ∧
        ((i12 (N i x) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
          conormalField e μ C F rho δ hE hrho hpos (P i).chartIndex (P i).compact_buffer
            (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
            (P i).support_interior (P i).modelPoint_mem_frontier scale x)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x,
        (∑ i : Fin r, (‖T i x‖ ^ 2 + ∑ k : Fin 2, ‖G i k x‖ ^ 2 + ‖N i x‖ ^ 2)) ≤ B * ‖x‖ ^ 2) ∧
      ∀ i j : Fin r,
        (∀ t ∈ parameters e C (P i) (P j), |t| < scale * Real.pi / 2) ∧
        transition e (P i).modelPoint (P j).modelPoint (C.centres (P i).chartIndex) (C.centres (P j).chartIndex) ''
            parameters e C (P i) (P j) ⊆ Ioo (-scale * Real.pi) (scale * Real.pi) ∧
        (∀ {χ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L χ → (∀ t ∉ parameters e C (P i) (P j), χ t = 0) →
          ∃ S : B12 Unit →L[ℝ] B12 Unit, ∃ A : ℝ, 0 ≤ A ∧ ∀ f : B12 Unit,
            ‖S f‖ ^ 2 ≤ A * ‖f‖ ^ 2 ∧
            (i12 (S f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
              pullbackField e (P i).modelPoint (P j).modelPoint
                (C.centres (P i).chartIndex) (C.centres (P j).chartIndex) χ scale scale f) ∧
        ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ parameters e C (P i) (P j) →
          ∃ S : B32 Unit →L[ℝ] B32 Unit, ∀ f : B32 Unit,
            ((i12 (j32 (S f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
              pullbackField e (P i).modelPoint (P j).modelPoint
                (C.centres (P i).chartIndex) (C.centres (P j).chartIndex) χ scale scale (j32 f)) ∧
            ((i12 (angularDerivative (S f)) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
              fun θ ↦ scale *
                (pullbackField e (P i).modelPoint (P j).modelPoint
                    (C.centres (P i).chartIndex) (C.centres (P j).chartIndex) (deriv χ) scale scale (j32 f) θ +
                  pullbackField e (P i).modelPoint (P j).modelPoint
                    (C.centres (P i).chartIndex) (C.centres (P j).chartIndex)
                    (fun t ↦ χ t * deriv (transition e (P i).modelPoint (P j).modelPoint
                      (C.centres (P i).chartIndex) (C.centres (P j).chartIndex)) t)
                    scale scale (tangentialDerivative scale f) θ)) := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  exact ⟨r, P, hcover, exists_common_scale_operators e μ C F rho δ hE hrho hpos P⟩

end SteklovLean.FullChartFiniteBoundaryJets

section AxiomCheck

/-- info: 'SteklovLean.FullChartFiniteBoundaryJets.exists_common_scale_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryJets.exists_common_scale_operators

/-- info: 'SteklovLean.FullChartFiniteBoundaryJets.exists_finite_boundary_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartFiniteBoundaryJets.exists_finite_boundary_operators

end AxiomCheck
