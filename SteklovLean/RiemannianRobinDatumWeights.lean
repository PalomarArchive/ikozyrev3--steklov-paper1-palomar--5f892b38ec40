module

public import SteklovLean.RiemannianNormalizedRobinConormal
public import SteklovLean.RiemannianBoundaryL2Localization
public import SteklovLean.BoundaryPatchParameterSupport

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology BigOperators ENNReal
namespace SteklovLean.RiemannianRobinDatumWeights
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport RiemannianFluxRegularity
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartBoundaryBuffer
open RiemannianBoundaryLength FullChartBoundaryNormalizedCoefficient RiemannianNormalizedRobinConormal
open BoundaryPatchParameterSupport

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The literal coefficient of the physical load in the corrected datum. -/
def loadWeight (P : Patch I C) (a : CoordinatePlane → ℝ) (t : ℝ) : ℝ :=
  a (boundaryPoint t) * density e g P.modelPoint (C.centres P.chartIndex) t

/-- The coefficient of the response includes BOTH the Robin value term and
the full derivative-of-cutoff conormal correction. -/
def responseWeight (P : Patch I C) (a : CoordinatePlane → ℝ) (t : ℝ) : ℝ :=
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩;
  -loadWeight e C g P a t -
    ∑ j, physicalRow e C P j t * fderiv ℝ a (boundaryPoint t) (coordinateAxis j)

/-- Both full weights are supported in the actual compact parameter buffer. -/
theorem weights_support (P : Patch I C) (a : CoordinatePlane → ℝ)
    (hplateau : ∀ x ∈ tsupport a, P.cutoff ((centeredChart e C P).symm x) = 1) :
    tsupport (loadWeight e C g P a) ⊆ boundaryParameters e P.modelPoint P.buffer ∧
    tsupport (responseWeight e C g P a) ⊆ boundaryParameters e P.modelPoint P.buffer := by
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  have hb := HalfSpaceWeakTraceOperator.continuous_boundaryPoint
  have ha : tsupport (fun t ↦ a (boundaryPoint t)) ⊆ boundaryParameters e P.modelPoint P.buffer :=
    (tsupport_comp_subset_preimage a hb).trans (fun t ht ↦ support_boundary_mem_buffer e C P a hplateau ht)
  have hd (j : Fin 2) : tsupport (fun t ↦ fderiv ℝ a (boundaryPoint t) (coordinateAxis j)) ⊆
      boundaryParameters e P.modelPoint P.buffer :=
    (tsupport_comp_subset_preimage (fun x ↦ fderiv ℝ a x (coordinateAxis j)) hb).trans
      (fun t ht ↦ support_boundary_mem_buffer e C P a hplateau ((tsupport_fderiv_apply_subset ℝ (coordinateAxis j)) ht))
  have hL : tsupport (loadWeight e C g P a) ⊆ boundaryParameters e P.modelPoint P.buffer :=
    tsupport_mul_subset_left.trans ha
  refine ⟨hL, ?_⟩
  apply (tsupport_sub _ _).trans
  apply union_subset
  · change tsupport (-loadWeight e C g P a) ⊆ _
    simpa only [tsupport_neg] using hL
  · simp only [Fin.sum_univ_two]
    exact (tsupport_add _ _).trans (union_subset
      (tsupport_mul_subset_right.trans (hd 0))
      (tsupport_mul_subset_right.trans (hd 1)))

/-- Smooth cutoff weights are continuous on the whole line. The physical
coefficients are used only at valid points on their compact support. -/
theorem weights_continuous (P : Patch I C) (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a)
    (hplateau : ∀ x ∈ tsupport a, P.cutoff ((centeredChart e C P).symm x) = 1) :
    Continuous (loadWeight e C g P a) ∧ Continuous (responseWeight e C g P a) := by
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hD := boundaryParameters_subset_domain e P.modelPoint (C.centres P.chartIndex) P.buffer_subset_target
  have hs := weights_support e C g P a hplateau
  have hb := HalfSpaceWeakTraceOperator.continuous_boundaryPoint
  have hL : Continuous (loadWeight e C g P a) := by
    apply continuous_of_tsupport
    intro t ht
    exact (ha.continuous.comp hb).continuousAt.mul
      (contDiffAt_density e g P.modelPoint (C.centres P.chartIndex) P.modelPoint_mem_frontier (hD (hs.1 ht))).continuousAt
  refine ⟨hL, ?_⟩
  apply continuous_of_tsupport
  intro t ht
  have hdt := hD (hs.2 ht)
  apply hL.continuousAt.neg.sub
  have hj (j : Fin 2) : ContinuousAt (fun s ↦ physicalRow e C P j s *
      fderiv ℝ a (boundaryPoint s) (coordinateAxis j)) t := by
    have hf := (contMDiffAt_fluxCoeff I (halfSpaceBasis e) (C.centres P.chartIndex)
      (physicalPoint e P.modelPoint (C.centres P.chartIndex) t)
      (physicalPoint_mem_source e P.modelPoint (C.centres P.chartIndex) hdt) 0 j).comp t
        (contMDiffAt_physicalPoint e P.modelPoint (C.centres P.chartIndex) P.modelPoint_mem_frontier hdt)
    exact hf.continuousAt.mul
      ((EuclideanClosable.contDiff_fderiv_apply ha (coordinateAxis j)).continuous.comp hb).continuousAt
  simpa only [Fin.sum_univ_two, Pi.add_def] using (hj 0).add (hj 1)

/-- The exact corrected outward Robin datum regrouped into its two physical
L2 inputs. This identity retains density and both first cutoff derivatives. -/
theorem corrected_eq_weights (P : Patch I C) (a : CoordinatePlane → ℝ) (ρ u : M → ℝ) (t : ℝ) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    correctedDatum e C P a
      (fun s ↦ u (physicalPoint e P.modelPoint (C.centres P.chartIndex) s))
      (fun s ↦ density e g P.modelPoint (C.centres P.chartIndex) s *
        (ρ (physicalPoint e P.modelPoint (C.centres P.chartIndex) s) -
          u (physicalPoint e P.modelPoint (C.centres P.chartIndex) s))) t =
      loadWeight e C g P a t * ρ (physicalPoint e P.modelPoint (C.centres P.chartIndex) t) +
        responseWeight e C g P a t * u (physicalPoint e P.modelPoint (C.centres P.chartIndex) t) := by
  intro instMetric
  simp only [correctedDatum, loadWeight, responseWeight]
  ring

end SteklovLean.RiemannianRobinDatumWeights

/-- info: 'SteklovLean.RiemannianRobinDatumWeights.weights_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinDatumWeights.weights_support

/-- info: 'SteklovLean.RiemannianRobinDatumWeights.weights_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinDatumWeights.weights_continuous

/-- info: 'SteklovLean.RiemannianRobinDatumWeights.corrected_eq_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinDatumWeights.corrected_eq_weights
