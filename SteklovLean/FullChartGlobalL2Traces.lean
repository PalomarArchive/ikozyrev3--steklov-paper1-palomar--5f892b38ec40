module

public import SteklovLean.FullChartPhysicalBoundaryTraces
public import SteklovLean.FiniteL2Gluing

@[expose] public section

/-!
# Global original value and conormal traces in physical boundary L²

The compact boundary supplies the cover and the common-scale fractional jets.
Their actual physical L² restrictions are glued as continuous linear operators
on the original compatible weak completion. One norm bound is derived from the
finite jet estimate. Every constructed patch has its original trace reading,
so the resulting global operators are unique.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartGlobalL2Traces

open LeviCompatibleWeakW22 ImmersionCoordinates BoundaryInteriorAtlas FullChartAffineWeakJet
open FullChartFiniteBoundaryCover FullChartFiniteBoundaryOverlap FullChartBoundaryTransition
open FullChartCompactBoundaryCompatibility FullChartBoundaryParameter FullChartBoundaryLengthMeasure
open FullChartGlobalBoundaryMeasure FullChartBoundaryPieceL2 FullChartBoundaryCircleToPiece
open FullChartBoundaryJetSystem BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open BoundaryRealL2 BoundaryLinePeriodization FullChartPhysicalBoundaryTraces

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

/-- Literal original value and conormal readings in every constructed physical patch. -/
def Reads (V N : X →L[ℝ] FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary) : Prop :=
  ∀ (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) x,
        ((V x : M → ℝ) =ᵐ[(ν).restrict (coreBoundary e C P)]
          (valueTrace e μ C F rho δ hE hrho hpos P x : ℝ → ℝ) ∘
            boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)) ∧
        ((N x : M → ℝ) =ᵐ[(ν).restrict (coreBoundary e C P)]
          conormalLine e μ C F rho δ hE hrho hpos P x ∘
            boundaryCoordinate e P.modelPoint (C.centres P.chartIndex))

/-- Geometry constructs the global value and metric conormal in the actual
physical boundary L², with a common bound and readings in every patch. -/
theorem exists_global_operators :
    ∃ (V N : X →L[ℝ] FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary) (B : ℝ),
      0 ≤ B ∧ (∀ x, ‖V x‖ + ‖N x‖ ≤ B * ‖x‖) ∧
      Reads e μ C F rho δ hE hrho hpos hboundary V N := by
  obtain ⟨r, P, hcover, scale, hs, J, ⟨B, hB, hbound⟩, hwindow⟩ :=
    exists_finite_jets e μ C F rho δ hE hrho hpos hboundary
  let U : Fin r → Set M := fun i ↦ coreBoundary e C (P i)
  have hU (i : Fin r) : MeasurableSet (U i) := (isCompact_coreBoundary e C (P i)).measurableSet
  have hcore : (⋃ i, U i) = ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M :=
    iUnion_coreBoundary e C P hcover
  have hw (i : Fin r) :
      boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) '' U i ⊆
        Ioc (-scale * Real.pi) (scale * Real.pi) := by
    have he : U i = physicalOverlap e C (P i) (P i) := by
      simp only [U, coreBoundary, physicalOverlap, inter_self]
    intro t ht
    have hm := (hwindow i i).1 t (by simpa only [parameters, he] using ht)
    have hp := mul_pos hs Real.pi_pos
    constructor <;> nlinarith [(abs_lt.mp hm).1, (abs_lt.mp hm).2]
  choose V N A hA hnorm hread using fun i ↦
    exists_piece_operators e μ C F rho δ hE hrho hpos hboundary (P i) hs (J i) (hw i)
  let G := FiniteL2Gluing.glue (ν) U hU
  let GV : X →L[ℝ] FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary :=
    G.comp (ContinuousLinearMap.pi V)
  let GN : X →L[ℝ] FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary :=
    G.comp (ContinuousLinearMap.pi N)
  have hslot (i : Fin r) (x : X) :
      ‖(J i).value x‖ ≤ Real.sqrt B * ‖x‖ ∧ ‖(J i).conormal x‖ ≤ Real.sqrt B * ‖x‖ := by
    have hi : ‖(J i).value x‖ ^ 2 + ∑ k : Fin 2, ‖(J i).first k x‖ ^ 2 + ‖(J i).conormal x‖ ^ 2
        ≤ B * ‖x‖ ^ 2 :=
      (Finset.single_le_sum (f := fun j : Fin r ↦
        ‖(J j).value x‖ ^ 2 + ∑ k : Fin 2, ‖(J j).first k x‖ ^ 2 + ‖(J j).conormal x‖ ^ 2)
          (fun j _ ↦ by positivity) (Finset.mem_univ i)).trans (hbound x)
    simp only [Fin.sum_univ_two] at hi
    constructor
    · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt hB]
      exact (le_add_of_nonneg_right (add_nonneg (sq_nonneg ‖(J i).first 0 x‖)
        (sq_nonneg ‖(J i).first 1 x‖))).trans
          ((le_add_of_nonneg_right (sq_nonneg ‖(J i).conormal x‖)).trans hi)
    · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt hB]
      exact (le_add_of_nonneg_left (add_nonneg (sq_nonneg ‖(J i).value x‖)
        (add_nonneg (sq_nonneg ‖(J i).first 0 x‖) (sq_nonneg ‖(J i).first 1 x‖)))).trans hi
  have hGV (x : X) : ‖GV x‖ ≤ (∑ i, A i) * Real.sqrt B * ‖x‖ := by
    calc
      _ ≤ ∑ i, ‖V i x‖ := FiniteL2Gluing.norm_glue_le (ν) U hU _
      _ ≤ ∑ i, A i * (Real.sqrt B * ‖x‖) := Finset.sum_le_sum fun i _ ↦
        ((hnorm i x).1).trans (mul_le_mul_of_nonneg_left (hslot i x).1 (hA i))
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hGN (x : X) : ‖GN x‖ ≤ (∑ i, A i) * Real.sqrt B * ‖x‖ := by
    calc
      _ ≤ ∑ i, ‖N i x‖ := FiniteL2Gluing.norm_glue_le (ν) U hU _
      _ ≤ ∑ i, A i * (Real.sqrt B * ‖x‖) := Finset.sum_le_sum fun i _ ↦
        ((hnorm i x).2).trans (mul_le_mul_of_nonneg_left (hslot i x).2 (hA i))
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hlocal (i : Fin r) (x : X) :
      ((GV x : M → ℝ) =ᵐ[(ν).restrict (U i)]
        (valueTrace e μ C F rho δ hE hrho hpos (P i) x : ℝ → ℝ) ∘
          boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) ∧
      ((GN x : M → ℝ) =ᵐ[(ν).restrict (U i)]
        conormalLine e μ C F rho δ hE hrho hpos (P i) x ∘
          boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) := by
    have hcompatV (j k : Fin r) : (V j x : M → ℝ) =ᵐ[(ν).restrict (U j ∩ U k)] (V k x : M → ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show U j ∩ U k ⊆ U j from inter_subset_left) (hread j x).1,
        ae_restrict_of_ae_restrict_of_subset (show U j ∩ U k ⊆ U k from inter_subset_right) (hread k x).1,
        readings_compatible e μ C F rho δ hE hrho hpos hboundary (P j) (P k) x] with p hj hk hc
      exact hj.trans (hc.1.trans hk.symm)
    have hcompatN (j k : Fin r) : (N j x : M → ℝ) =ᵐ[(ν).restrict (U j ∩ U k)] (N k x : M → ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show U j ∩ U k ⊆ U j from inter_subset_left) (hread j x).2,
        ae_restrict_of_ae_restrict_of_subset (show U j ∩ U k ⊆ U k from inter_subset_right) (hread k x).2,
        readings_compatible e μ C F rho δ hE hrho hpos hboundary (P j) (P k) x] with p hj hk hc
      exact hj.trans (hc.2.trans hk.symm)
    exact ⟨(FiniteL2Gluing.glue_coe_ae (ν) U hU (fun j ↦ V j x) hcompatV i).trans (hread i x).1,
      (FiniteL2Gluing.glue_coe_ae (ν) U hU (fun j ↦ N j x) hcompatN i).trans (hread i x).2⟩
  have hsumA : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ ↦ hA i
  refine ⟨GV, GN, 2 * (∑ i, A i) * Real.sqrt B, by positivity, ?_, ?_⟩
  · intro x
    nlinarith [hGV x, hGN x]
  · intro Q x
    have hset : (⋃ i, U i ∩ coreBoundary e C Q) = coreBoundary e C Q := by
      rw [← iUnion_inter, hcore]
      exact inter_eq_right.mpr (fun _ hp ↦ hp.2)
    have H : ∀ᵐ p ∂(ν).restrict (coreBoundary e C Q),
        (GV x : M → ℝ) p = (valueTrace e μ C F rho δ hE hrho hpos Q x : ℝ → ℝ)
          (boundaryCoordinate e Q.modelPoint (C.centres Q.chartIndex) p) ∧
        (GN x : M → ℝ) p = conormalLine e μ C F rho δ hE hrho hpos Q x
          (boundaryCoordinate e Q.modelPoint (C.centres Q.chartIndex) p) := by
      rw [← hset]
      apply (ae_restrict_iUnion_iff _ _).mpr
      intro i
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hlocal i x).1,
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hlocal i x).2,
        readings_compatible e μ C F rho δ hE hrho hpos hboundary (P i) Q x] with p hv hn hc
      exact ⟨hv.trans hc.1, hn.trans hc.2⟩
    exact ⟨H.mono fun _ h ↦ h.1, H.mono fun _ h ↦ h.2⟩

/-- All physical patch readings determine both global operators uniquely;
no bound or choice of finite cover is an additional hypothesis. -/
theorem operators_unique
    (V N V' N' : X →L[ℝ] FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
    (h : Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (h' : Reads e μ C F rho δ hE hrho hpos hboundary V' N') : V = V' ∧ N = N' := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  have hsupport : (ν).restrict (⋃ i, coreBoundary e C (P i)) = ν := by
    rw [iUnion_coreBoundary e C P hcover]
    exact (boundaryMeasure_spec e C F hboundary).2.1
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    exact FiniteL2Gluing.unique (ν) (fun i ↦ coreBoundary e C (P i)) hsupport (V x) (V' x)
      (fun i ↦ (h (P i) x).1.trans (h' (P i) x).1.symm)
  · apply ContinuousLinearMap.ext
    intro x
    exact FiniteL2Gluing.unique (ν) (fun i ↦ coreBoundary e C (P i)) hsupport (N x) (N' x)
      (fun i ↦ (h (P i) x).2.trans (h' (P i) x).2.symm)

end SteklovLean.FullChartGlobalL2Traces

section AxiomCheck

/-- info: 'SteklovLean.FullChartGlobalL2Traces.Reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalL2Traces.Reads

/-- info: 'SteklovLean.FullChartGlobalL2Traces.exists_global_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalL2Traces.exists_global_operators

/-- info: 'SteklovLean.FullChartGlobalL2Traces.operators_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalL2Traces.operators_unique

end AxiomCheck
