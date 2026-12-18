module

public import SteklovLean.ConformalBoundarySobolevPresentation
public import SteklovLean.ConformalBoundaryChartMeasure

@[expose] public section

/-! # Construct Sobolev presentations on prescribed physical patches

The geometry produces a threshold above which every scale works. This allows
two matching geometric covers to use the same scale without replacing either
partition or assuming localization operators.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalPrescribedSobolevPresentation
open ConformalBoundarySobolevPresentation BoundaryInteriorAtlas
open FullChartFiniteBoundaryCover FullChartBoundaryPartition
open ConformalBoundaryChartMeasure BoundaryLinePeriodization
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [Nonempty M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
  (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
  [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I 1 Model2 (fun q : M ↦ TangentSpace I q))
  (hb : IsCompact (I.boundary M))
  (C : CountableChartCover (M := M) I) {r : ℕ} (P : Fin r → Patch I C)
  (W : Partition I C P)

/-- A prescribed finite physical partition gives actual localization and
reconstruction at every sufficiently large scale, with exact chart readings. -/
theorem exists_large_scale :
    ∃ b : ℝ, 0 < b ∧ ∀ scale : ℝ, b < scale →
      ∃ A : Presentation I e hI (ConformalBoundaryMeasure.measureOf I e hI g hb),
        ∃ index : Fin r ≃ Fin A.size,
          (∀ i θ, A.point (index i) θ = point I e (P i).modelPoint
            (C.centres (P i).chartIndex) (parameter scale θ)) ∧
          (∀ i θ, A.weight (index i) θ =
            (parameters I e (P i).modelPoint (C.centres (P i).chartIndex)).indicator
              ((W.weights i) ∘ point I e (P i).modelPoint (C.centres (P i).chartIndex))
                (parameter scale θ)) := by
  subst I
  obtain ⟨base, hbpos, _, hw⟩ := BoundaryPatchCommonWindow.exists_common_window e C P 0
  refine ⟨3 * base, by positivity, ?_⟩
  intro scale hscale
  have hs : 0 < scale := by linarith
  have hmid (i : Fin r) (t : ℝ)
      (ht : t ∈ FullChartBoundaryTransition.boundaryCoordinate e (P i).modelPoint
        (C.centres (P i).chartIndex) '' FullChartGlobalBoundaryMeasure.coreBoundary e C (P i)) :
      |t| < scale * Real.pi / 2 := by
    have h := hw i ht
    have hab : |t| ≤ base * Real.pi := by
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
    nlinarith [Real.pi_pos, mul_pos hbpos Real.pi_pos]
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C]
  obtain ⟨A⟩ := RiemannianPhysicalSobolevSpace.exists_localization e C g hb P W scale hs hmid
  refine ⟨⟨C, r, P, W, scale, A⟩, Equiv.refl _, ?_, ?_⟩
  · intro i θ
    rfl
  · intro i θ
    rfl

end SteklovLean.ConformalPrescribedSobolevPresentation

/-- info: 'SteklovLean.ConformalPrescribedSobolevPresentation.exists_large_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPrescribedSobolevPresentation.exists_large_scale
