module

public import SteklovLean.WeakW12LocalTraceClassical
public import SteklovLean.FullChartSmoothBoundaryScalar
public import SteklovLean.FullChartBoundaryPieceL2
public import SteklovLean.FiniteL2Gluing
public import SteklovLean.FullChartBoundaryCoordinateFields

@[expose] public section

/-! # A bounded global trace on the full weak W12 scalar space

The compact physical boundary supplies finitely many genuine local traces.
Transport to physical L2 and finite measurable gluing construct a bounded
linear operator on the full weak space, with the literal C1 boundary reading.
Compactness and agreement with every local chart for arbitrary weak inputs
are not conclusions of this module.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12GlobalTrace
open WeakW12Carrier WeakW12LocalBoundaryTrace WeakW12LocalTraceClassical
open FullChartAffineWeakJet BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryTransition FullChartBoundaryParameter FullChartBoundaryLengthMeasure
open FullChartGlobalBoundaryMeasure FullChartBoundaryPieceL2 ImmersionCoordinates
open FullChartPhysicalBoundaryMeasure
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakTraceOperator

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
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

/-- The constructed local weak trace on a genuine geometric patch. -/
def patchTrace (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] L2bd :=
  separatedTrace e μ (C.centres P.chartIndex) hrho hpos P.compact_buffer P.buffer_subset_target
    P.cutoff P.smooth_cutoff P.modelPoint P.support_interior P.modelPoint_mem_frontier

/-- The patch trace reads every C1 representative of the original scalar
class literally on its physical core, with the actual physical measure. -/
theorem patchTrace_classical (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (f : M → ℝ)
    (hx : (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 =ᵐ[MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ] f)
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f) :
    (patchTrace e μ C hrho hpos P (SeparationQuotient.mk u) : ℝ → ℝ) ∘
      boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)
        =ᵐ[(boundaryMeasure e C F hboundary).restrict (coreBoundary e C P)] f := by
  have hline := trace_eq_classical e μ (C.centres P.chartIndex) hrho hpos
    P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint
    P.support_range P.support_interior P.modelPoint_mem_frontier u f hx P.compact_cutoff hf
  apply (ae_physicalPoint_iff e C F hboundary P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier (isCompact_coreBoundary e C P)
      (coreBoundary_subset_source e C P) (fun _ hp ↦ hp.2) _).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hK := isCompact_coordinate_image e P.modelPoint (C.centres P.chartIndex)
    (isCompact_coreBoundary e C P) (coreBoundary_subset_source e C P)
  filter_upwards [ae_restrict_of_ae hline, ae_restrict_mem hK.measurableSet] with t ht htK
  obtain ⟨p, hp, rfl⟩ := htK
  dsimp only [Function.comp_apply]
  rw [physicalPoint_boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier (coreBoundary_subset_source e C P hp) hp.2]
  exact ht.trans (FullChartSmoothBoundaryScalar.scalar_on_core e C P f hp.1 hp.2)

/-- One bounded operator transfers each patch trace into actual physical L2;
its literal patch reading is valid for every original weak scalar class. -/
theorem exists_piece_operator (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    ∃ T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ]
      Lp ℝ 2 ((boundaryMeasure e C F hboundary).restrict (coreBoundary e C P)),
      ∀ x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
        (T x : M → ℝ) =ᵐ[(boundaryMeasure e C F hboundary).restrict (coreBoundary e C P)]
          (patchTrace e μ C hrho hpos P x : ℝ → ℝ) ∘
            boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) := by
  obtain ⟨R, _, _, _, hread⟩ := exists_lineToPiece e C F hboundary
    P.modelPoint (C.centres P.chartIndex) P.modelPoint_mem_frontier
    (isCompact_coreBoundary e C P) (coreBoundary_subset_source e C P) (fun _ hp ↦ hp.2)
  exact ⟨R.comp (patchTrace e μ C hrho hpos P), fun x ↦ hread _ _ .rfl⟩

include hrho hpos in
/-- The bounded-linear and classical-reading clauses of the weighted trace
theorem on the full weak space. Compactness is still a separate obligation.
No global smooth density or preexisting geometric trace is an input. -/
theorem exists_global_trace :
    ∃ T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] BoundaryL2 e C F hboundary,
      ∀ (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) (f : M → ℝ),
        (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 =ᵐ[MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ] f →
        ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f →
        (T (SeparationQuotient.mk u) : M → ℝ) =ᵐ[boundaryMeasure e C F hboundary] f := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  let ν := boundaryMeasure e C F hboundary
  let U : Fin r → Set M := fun i ↦ coreBoundary e C (P i)
  have hU (i : Fin r) : MeasurableSet (U i) := (isCompact_coreBoundary e C (P i)).measurableSet
  choose R hR using fun i ↦ exists_piece_operator e μ C F hrho hpos hboundary (P i)
  let G := FiniteL2Gluing.glue ν U hU
  let T : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ →L[ℝ] BoundaryL2 e C F hboundary :=
    G.comp (ContinuousLinearMap.pi R)
  refine ⟨T, ?_⟩
  intro u f hx hf
  have hlocal (i : Fin r) : (R i (SeparationQuotient.mk u) : M → ℝ) =ᵐ[ν.restrict (U i)] f :=
    (hR i _).trans (patchTrace_classical e μ C F hrho hpos hboundary (P i) u f hx hf)
  have hcompat (i j : Fin r) :
      (R i (SeparationQuotient.mk u) : M → ℝ) =ᵐ[ν.restrict (U i ∩ U j)]
        (R j (SeparationQuotient.mk u) : M → ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show U i ∩ U j ⊆ U i from inter_subset_left) (hlocal i),
      ae_restrict_of_ae_restrict_of_subset
        (show U i ∩ U j ⊆ U j from inter_subset_right) (hlocal j)] with p hi hj
    exact hi.trans hj.symm
  have hm := FullChartBoundaryCoordinateFields.continuous_memLp e C F hboundary hf.continuous
  have heq : T (SeparationQuotient.mk u) = hm.toLp f := by
    apply FiniteL2Gluing.unique ν U
    · change (boundaryMeasure e C F hboundary).restrict (⋃ i, coreBoundary e C (P i)) = _
      rw [iUnion_coreBoundary e C P hcover]
      exact (boundaryMeasure_spec e C F hboundary).2.1
    · intro i
      exact ((FiniteL2Gluing.glue_coe_ae ν U hU (fun j ↦ R j (SeparationQuotient.mk u)) hcompat i).trans
        (hlocal i)).trans (ae_restrict_of_ae hm.coeFn_toLp.symm)
  rw [heq]
  exact hm.coeFn_toLp

end SteklovLean.WeakW12GlobalTrace

/-- info: 'SteklovLean.WeakW12GlobalTrace.patchTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12GlobalTrace.patchTrace

/-- info: 'SteklovLean.WeakW12GlobalTrace.patchTrace_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12GlobalTrace.patchTrace_classical

/-- info: 'SteklovLean.WeakW12GlobalTrace.exists_piece_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12GlobalTrace.exists_piece_operator

/-- info: 'SteklovLean.WeakW12GlobalTrace.exists_global_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12GlobalTrace.exists_global_trace
