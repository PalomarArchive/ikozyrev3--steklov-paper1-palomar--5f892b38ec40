module

public import SteklovLean.FullChartSmoothScalarTrace
public import SteklovLean.FullChartBoundaryCoordinateFields
public import SteklovLean.FullChartGlobalL2Traces

@[expose] public section

/-!
# The physical value trace of an original C² scalar

An equality of the original weighted scalar slot determines the local weak
derivatives and hence the actual trace. True boundary coordinates transport
that equality to the physical measure; the finite cover gives the global
reading. In particular, the trace of any realized immersion coordinate is
the canonical coordinate field in boundary L².
-/

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartGlobalSmoothTrace

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartCompactBoundaryCompatibility FullChartAffineWeakJet
open FullChartBoundaryParameter FullChartBoundaryLengthMeasure FullChartBoundaryTransition
open FullChartPhysicalBoundaryMeasure FullChartGlobalBoundaryMeasure FullChartBoundaryPieceL2
open FullChartSmoothBoundaryScalar FullChartSmoothScalarTrace FullChartBoundaryCoordinateFields
open FullChartGlobalL2Traces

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
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "ν" => boundaryMeasure e C F hboundary
local notation "X" => Domain e μ C F rho δ hE

variable (x : Domain e μ C F rho δ hE) (f : M → ℝ)
  (hx : ((show Lp ℝ 2 (MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) from
    CompatibleWeakLaplacian.completedValueToW02 ((𝓡∂ 2).transContinuousLinearEquiv e)
      μ (halfSpaceBasis e) C F rho δ hE x) : M → ℝ)
        =ᵐ[MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ] f)
  (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 f)

include x hx hf hrho hpos in
/-- The original local value trace equals the scalar on its physical core. -/
theorem patch_value_on_core (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    (valueTrace e μ C F rho δ hE hrho hpos P x : ℝ → ℝ) ∘
      boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)
        =ᵐ[(ν).restrict (coreBoundary e C P)] f := by
  apply (ae_physicalPoint_iff e C F hboundary P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier (isCompact_coreBoundary e C P)
      (coreBoundary_subset_source e C P) (fun _ hp ↦ hp.2) _).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hK := isCompact_coordinate_image e P.modelPoint (C.centres P.chartIndex)
    (isCompact_coreBoundary e C P) (coreBoundary_subset_source e C P)
  filter_upwards [ae_restrict_of_ae
    (valueTrace_ae_scalar e μ C F rho δ hE hrho hpos P x f hx hf),
    ae_restrict_mem hK.measurableSet] with t ht htK
  obtain ⟨p, hp, rfl⟩ := htK
  dsimp only [Function.comp_apply]
  rw [physicalPoint_boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)
    P.modelPoint_mem_frontier (coreBoundary_subset_source e C P hp) hp.2]
  exact ht.trans (scalar_on_core e C P f hp.1 hp.2)

include x hx hf hrho hpos in
/-- Any global operators with the proved original patch readings take a C²
scalar to its literal physical boundary restriction. -/
theorem value_ae_of_C2 (V N : X →L[ℝ] FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
    (hreads : Reads e μ C F rho δ hE hrho hpos hboundary V N) :
    (V x : M → ℝ) =ᵐ[ν] f := by
  have hm := continuous_memLp e C F hboundary hf.continuous
  let w := hm.toLp f
  obtain ⟨r, P, hcover⟩ := exists_finite_cover ((𝓡∂ 2).transContinuousLinearEquiv e) C hboundary
  have hsupport : (ν).restrict (⋃ i, coreBoundary e C (P i)) = ν := by
    rw [iUnion_coreBoundary e C P hcover]
    exact (boundaryMeasure_spec e C F hboundary).2.1
  have he : V x = w := FiniteL2Gluing.unique (ν) (fun i ↦ coreBoundary e C (P i))
    hsupport (V x) w (fun i ↦ (hreads (P i) x).1.trans
      ((patch_value_on_core e μ C F rho δ hE hrho hpos hboundary x f hx hf (P i)).trans
        (ae_restrict_of_ae (Filter.EventuallyEq.symm hm.coeFn_toLp))))
  rw [he]
  exact hm.coeFn_toLp

include x in
/-- An original weighted realization of an immersion coordinate has exactly
the canonical coordinate field as its physical value trace. -/
theorem coordinate_value_eq
    (V N : X →L[ℝ] FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
    (hreads : Reads e μ C F rho δ hE hrho hpos hboundary V N) (i : Fin 3)
    (hi : ((show Lp ℝ 2 (MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) from
      CompatibleWeakLaplacian.completedValueToW02 ((𝓡∂ 2).transContinuousLinearEquiv e)
        μ (halfSpaceBasis e) C F rho δ hE x) : M → ℝ)
          =ᵐ[MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ]
            F.immersionCoordinate i) :
    V x = coordinateField e C F hboundary i := by
  apply Lp.ext
  exact (value_ae_of_C2 e μ C F rho δ hE hrho hpos hboundary x (F.immersionCoordinate i)
    hi (F.immersionCoordinate_contMDiff_two i) V N hreads).trans
      (coordinateField_coe_ae e C F hboundary i).symm

end SteklovLean.FullChartGlobalSmoothTrace

section AxiomCheck

/-- info: 'SteklovLean.FullChartGlobalSmoothTrace.patch_value_on_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalSmoothTrace.patch_value_on_core

/-- info: 'SteklovLean.FullChartGlobalSmoothTrace.value_ae_of_C2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalSmoothTrace.value_ae_of_C2

/-- info: 'SteklovLean.FullChartGlobalSmoothTrace.coordinate_value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalSmoothTrace.coordinate_value_eq

end AxiomCheck
