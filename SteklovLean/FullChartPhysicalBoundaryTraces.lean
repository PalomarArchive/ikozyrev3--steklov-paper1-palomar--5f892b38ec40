module

public import SteklovLean.FullChartBoundaryCircleToPiece
public import SteklovLean.FullChartBoundaryJetSystem

@[expose] public section

/-!
# Original trace operators on actual physical boundary pieces

Both the value and metric conormal readings agree in the canonical physical
measure on whole compact overlaps. The already constructed fractional jets
return to bounded physical L² operators with literal original trace readings.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartPhysicalBoundaryTraces

open LeviCompatibleWeakW22 ImmersionCoordinates BoundaryInteriorAtlas FullChartAffineWeakJet
open FullChartFiniteBoundaryCover FullChartFiniteBoundaryOverlap FullChartBoundaryTransition
open FullChartCompactBoundaryCompatibility FullChartBoundaryParameter FullChartBoundaryLengthMeasure
open FullChartGlobalBoundaryMeasure FullChartBoundaryPieceL2 FullChartBoundaryCircleToPiece
open FullChartBoundaryJetSystem BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open BoundaryRealL2 BoundaryLinePeriodization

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

variable (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "ν" => boundaryMeasure e C F hboundary
local notation "X" => Domain e μ C F rho δ hE

/-- The original value and metric conormal readings agree on every whole
physical overlap for the canonical boundary length measure. -/
theorem readings_compatible (P Q : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) (x : X) :
    ∀ᵐ p ∂(ν).restrict (coreBoundary e C P ∩ coreBoundary e C Q),
      (valueTrace e μ C F rho δ hE hrho hpos P x : ℝ → ℝ)
          (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p) =
        (valueTrace e μ C F rho δ hE hrho hpos Q x : ℝ → ℝ)
          (boundaryCoordinate e Q.modelPoint (C.centres Q.chartIndex) p) ∧
      conormalLine e μ C F rho δ hE hrho hpos P x
          (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p) =
        conormalLine e μ C F rho δ hE hrho hpos Q x
          (boundaryCoordinate e Q.modelPoint (C.centres Q.chartIndex) p) := by
  have hset : coreBoundary e C P ∩ coreBoundary e C Q = physicalOverlap e C P Q := by
    ext p
    simp only [coreBoundary, physicalOverlap, mem_inter_iff]
    tauto
  rw [hset]
  have hSc : physicalOverlap e C P Q ⊆ (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
    intro p hp
    exact coreBoundary_subset_source e C P ⟨hp.1.1, hp.2⟩
  apply (ae_physicalPoint_iff e C F hboundary P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier (isCompact_physicalOverlap e C P Q) hSc (fun _ hp ↦ hp.2) _).mpr
  have hlen : lengthMeasure e P.modelPoint (C.centres P.chartIndex) F (parameters e C P Q) ≪
      volume.restrict (parameters e C P Q) := withDensity_absolutelyContinuous _ _
  have ht := hlen.ae_le
    (traces_change_on_overlap e μ C F rho δ hE hrho hpos P Q x)
  have hn := (conormal_length_on_overlap e μ C F rho δ hE hrho hpos P Q x).2
  have hmem : ∀ᵐ t ∂lengthMeasure e P.modelPoint (C.centres P.chartIndex) F (parameters e C P Q),
      t ∈ parameters e C P Q :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (isCompact_parameters e C P Q).measurableSet)
  filter_upwards [ht, hn, hmem] with t ht hn hmem
  have hD := (parameters_subset_overlap e C P Q hmem).1
  simpa only [comp_apply, boundaryCoordinate_physicalPoint e P.modelPoint (C.centres P.chartIndex) hD,
    transition] using And.intro ht.1 hn

set_option synthInstance.maxHeartbeats 200000 in
/-- The original value and conormal jets give physical-piece L² operators
with one bound measured against their already constructed fractional norms. -/
theorem exists_piece_operators (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    {scale : ℝ} (hs : 0 < scale) (J : Jet e μ C F rho δ hE hrho hpos P scale hs)
    (hwindow : boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) '' coreBoundary e C P ⊆
      Ioc (-scale * Real.pi) (scale * Real.pi)) :
    ∃ (V N : X →L[ℝ] Lp ℝ 2 ((ν).restrict (coreBoundary e C P))) (A : ℝ),
      0 ≤ A ∧
      (∀ x, ‖V x‖ ≤ A * ‖J.value x‖ ∧ ‖N x‖ ≤ A * ‖J.conormal x‖) ∧
      ∀ x, ((V x : M → ℝ) =ᵐ[(ν).restrict (coreBoundary e C P)]
        (valueTrace e μ C F rho δ hE hrho hpos P x : ℝ → ℝ) ∘
          boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)) ∧
        ((N x : M → ℝ) =ᵐ[(ν).restrict (coreBoundary e C P)]
          conormalLine e μ C F rho δ hE hrho hpos P x ∘
            boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)) := by
  obtain ⟨R, _, _, _, hR⟩ := exists_circleToPiece e C F hboundary P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier (isCompact_coreBoundary e C P) (coreBoundary_subset_source e C P)
    (fun _ hp ↦ hp.2) hs hwindow
  let R12 : B12 Unit →L[ℝ] Lp ℝ 2 ((ν).restrict (coreBoundary e C P)) :=
    R.comp ((PiLp.proj 2 (fun _ : Unit ↦ CircleL2) ()).comp i12)
  let R32 : B32 Unit →L[ℝ] Lp ℝ 2 ((ν).restrict (coreBoundary e C P)) := R12.comp j32
  refine ⟨R32.comp J.value, R12.comp J.conormal, max ‖R32‖ ‖R12‖,
    (norm_nonneg R32).trans (le_max_left ‖R32‖ ‖R12‖), ?_, ?_⟩
  · intro x
    exact ⟨(R32.le_opNorm (J.value x)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      (R12.le_opNorm (J.conormal x)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  · intro x
    constructor
    · apply hR (i12 (j32 (J.value x)) ())
      rw [J.value_synthesis x]
      exact periodize_coe_ae hs _ .rfl
    · exact hR (i12 (J.conormal x) ()) _ (J.conormal_read x)

end SteklovLean.FullChartPhysicalBoundaryTraces

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalBoundaryTraces.readings_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryTraces.readings_compatible

/-- info: 'SteklovLean.FullChartPhysicalBoundaryTraces.exists_piece_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalBoundaryTraces.exists_piece_operators

end AxiomCheck
