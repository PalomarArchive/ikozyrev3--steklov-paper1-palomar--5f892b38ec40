module

public import SteklovLean.RiemannianWeakW12CompactPieces

@[expose] public section

/-! # A compact global physical trace on the full weak W¹,² space
The original bounded piece operators are compact by their exact physical
readings. Finite measurable gluing gives one compact global operator with the
literal C¹ boundary reading. All-patch compatibility for arbitrary weak inputs
and independence from the measurable refinement remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianWeakW12CompactTrace
open WeakW12Carrier RiemannianWeakW12Trace RiemannianWeakW12CompactPieces
open FullChartAffineWeakJet BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryParameter FullChartBoundaryTransition RiemannianGlobalBoundaryMeasure

open FullChartGlobalBoundaryMeasure (coreBoundary isCompact_coreBoundary
  coreBoundary_subset_source iUnion_coreBoundary)
open FullChartPhysicalBoundaryMeasure (isCompact_coordinate_image)
open WeakW12GlobalTrace (patchTrace)

private theorem compact_pi {ι W : Type*} [Finite ι] [Zero W] [TopologicalSpace W]
    {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    (f : ∀ i, W → Z i) (hf : ∀ i, IsCompactOperator (f i)) :
    IsCompactOperator (fun w i ↦ f i w) := by
  choose K hK hF using hf
  refine ⟨Set.pi Set.univ K, isCompact_univ_pi hK, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hF] with w hw
  exact fun i _ ↦ hw i

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

/-- The original bounded physical-piece operator, chosen by its actual reading. -/
def pieceTrace (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict (coreBoundary e C P)) :=
  (exists_piece_operator e μ C g hrho hpos hboundary P).choose

theorem pieceTrace_read (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    (pieceTrace e μ C g hrho hpos hboundary P x : M → ℝ) =ᵐ[
      (boundaryMeasure e C g hboundary).restrict (coreBoundary e C P)]
      (patchTrace e μ C hrho hpos P x : ℝ → ℝ) ∘
        boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) :=
  (exists_piece_operator e μ C g hrho hpos hboundary P).choose_spec x

theorem isCompact_pieceTrace (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    IsCompactOperator (pieceTrace (δ := δ) e μ C g hrho hpos hboundary P) :=
  isCompact_piece_operator e μ C g hrho hpos hboundary P _
    (pieceTrace_read e μ C g hrho hpos hboundary P)

/-- The actual finite measurable gluing of the original physical-piece traces. -/
def globalTrace {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      BoundaryL2 e C g hboundary :=
  (FiniteL2Gluing.glue (boundaryMeasure e C g hboundary) (fun i ↦ coreBoundary e C (P i))
    (fun i ↦ (isCompact_coreBoundary e C (P i)).measurableSet)).comp
      (ContinuousLinearMap.pi (fun i ↦ pieceTrace e μ C g hrho hpos hboundary (P i)))

/-- This very finite gluing is compact, including an empty patch family. -/
theorem isCompact_globalTrace {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    IsCompactOperator (globalTrace (δ := δ) e μ C g hrho hpos hboundary P) :=
  (compact_pi (fun i x ↦ pieceTrace e μ C g hrho hpos hboundary (P i) x)
    (fun i ↦ isCompact_pieceTrace e μ C g hrho hpos hboundary (P i))).clm_comp _

/-- The same compact operator reads every C¹ representative literally on
the physical boundary, whenever the geometric patches cover that boundary. -/
theorem globalTrace_classical {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (hcover : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M, ∃ i, p ∈ (P i).region)
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (f : M → ℝ)
    (hx : (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 =ᵐ[
      MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ] f)
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f) :
    (globalTrace e μ C g hrho hpos hboundary P (SeparationQuotient.mk u) : M → ℝ) =ᵐ[
      boundaryMeasure e C g hboundary] f := by
  let ν := boundaryMeasure e C g hboundary
  let U : Fin r → Set M := fun i ↦ coreBoundary e C (P i)
  have hU (i : Fin r) : MeasurableSet (U i) := (isCompact_coreBoundary e C (P i)).measurableSet
  let R := fun i ↦ pieceTrace (δ := δ) e μ C g hrho hpos hboundary (P i)
  have hlocal (i : Fin r) : (R i (SeparationQuotient.mk u) : M → ℝ) =ᵐ[ν.restrict (U i)] f :=
    (pieceTrace_read e μ C g hrho hpos hboundary (P i) _).trans
      (patchTrace_classical e μ C g hrho hpos hboundary (P i) u f hx hf)
  have hcompat (i j : Fin r) :
      (R i (SeparationQuotient.mk u) : M → ℝ) =ᵐ[ν.restrict (U i ∩ U j)]
        (R j (SeparationQuotient.mk u) : M → ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show U i ∩ U j ⊆ U i from inter_subset_left) (hlocal i),
      ae_restrict_of_ae_restrict_of_subset
        (show U i ∩ U j ⊆ U j from inter_subset_right) (hlocal j)] with p hi hj
    exact hi.trans hj.symm
  have hm := RiemannianWeakW12Trace.continuous_memLp e C g hboundary hf.continuous
  have heq : globalTrace e μ C g hrho hpos hboundary P (SeparationQuotient.mk u) = hm.toLp f := by
    apply FiniteL2Gluing.unique ν U
    · change (boundaryMeasure e C g hboundary).restrict (⋃ i, coreBoundary e C (P i)) = _
      rw [iUnion_coreBoundary e C P hcover]
      exact (boundaryMeasure_spec e C g hboundary).2.1
    · intro i
      exact ((FiniteL2Gluing.glue_coe_ae ν U hU (fun j ↦ R j (SeparationQuotient.mk u)) hcompat i).trans
        (hlocal i)).trans (ae_restrict_of_ae hm.coeFn_toLp.symm)
  rw [heq]
  exact hm.coeFn_toLp

include hrho hpos in
/-- One bounded compact trace on the whole weak W¹,² source, with literal
C¹ boundary reading, constructed from the compact physical boundary. -/
theorem exists_global_compact_trace :
    ∃ T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      BoundaryL2 e C g hboundary,
      IsCompactOperator T ∧
      ∀ (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (f : M → ℝ),
        (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 =ᵐ[
          MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ] f →
        ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f →
        (T (SeparationQuotient.mk u) : M → ℝ) =ᵐ[boundaryMeasure e C g hboundary] f := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  exact ⟨globalTrace e μ C g hrho hpos hboundary P,
    isCompact_globalTrace e μ C g hrho hpos hboundary P,
    globalTrace_classical e μ C g hrho hpos hboundary P hcover⟩

end SteklovLean.RiemannianWeakW12CompactTrace

/-- info: 'SteklovLean.RiemannianWeakW12CompactTrace.pieceTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12CompactTrace.pieceTrace

/-- info: 'SteklovLean.RiemannianWeakW12CompactTrace.pieceTrace_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12CompactTrace.pieceTrace_read

/-- info: 'SteklovLean.RiemannianWeakW12CompactTrace.isCompact_pieceTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12CompactTrace.isCompact_pieceTrace

/-- info: 'SteklovLean.RiemannianWeakW12CompactTrace.globalTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12CompactTrace.globalTrace

/-- info: 'SteklovLean.RiemannianWeakW12CompactTrace.isCompact_globalTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12CompactTrace.isCompact_globalTrace

/-- info: 'SteklovLean.RiemannianWeakW12CompactTrace.globalTrace_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12CompactTrace.globalTrace_classical

/-- info: 'SteklovLean.RiemannianWeakW12CompactTrace.exists_global_compact_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW12CompactTrace.exists_global_compact_trace
