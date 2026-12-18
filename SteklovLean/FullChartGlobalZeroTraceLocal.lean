module

public import SteklovLean.FullChartGlobalL2Traces
public import SteklovLean.FullChartBoundaryLocalizationSystem
public import SteklovLean.FullChartBoundaryTraceWeakLine

@[expose] public section

/-!
# A zero global value trace vanishes in every boundary coordinate core

The global physical trace is read by the original line trace on each compact
patch core.  Hence equality to zero in the physical boundary L² space
transports, through the genuine boundary chart and its induced length measure,
to almost-everywhere vanishing of the original line representative on the
corresponding parameter core.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartGlobalZeroTraceLocal

open LeviCompatibleWeakW22 ImmersionCoordinates BoundaryInteriorAtlas FullChartAffineWeakJet
open FullChartFiniteBoundaryCover FullChartCompactBoundaryCompatibility FullChartBoundaryTransition
open FullChartBoundaryParameter FullChartBoundaryLengthMeasure
open FullChartGlobalBoundaryMeasure FullChartBoundaryPieceL2
open FullChartBoundaryPartition FullChartBoundaryLocalizationSystem
open FullChartBoundaryLineLocalization FullChartBoundaryTraceWeakLine WeakDeriv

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

/-- The actual compact set of line parameters covered by a patch core. -/
def coreParameters (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) : Set ℝ :=
  boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) '' coreBoundary e C P

/-- Parameters whose physical boundary point lies in the open covering
region of a patch. -/
def regionParameters (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) : Set ℝ :=
  parameterDomain e P.modelPoint (C.centres P.chartIndex) ∩
    (physicalPoint e P.modelPoint (C.centres P.chartIndex)) ⁻¹' P.region

theorem isOpen_regionParameters
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    IsOpen (regionParameters e C P) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  exact inter_mem
    ((isOpen_parameterDomain e _ _ P.modelPoint_mem_frontier).mem_nhds ht.1)
    ((contMDiffAt_physicalPoint_smooth e _ _ P.modelPoint_mem_frontier ht.1).continuousAt.preimage_mem_nhds
      (P.open_region.mem_nhds ht.2))

theorem isCompact_coreParameters
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    IsCompact (coreParameters e C P) :=
  FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image e P.modelPoint
    (C.centres P.chartIndex) (isCompact_coreBoundary e C P)
    (coreBoundary_subset_source e C P)

theorem coreParameters_subset_domain
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    coreParameters e C P ⊆ parameterDomain e P.modelPoint (C.centres P.chartIndex) := by
  rintro _ ⟨p, hp, rfl⟩
  exact boundaryCoordinate_mem_domain e _ _ P.modelPoint_mem_frontier
    (coreBoundary_subset_source e C P hp) hp.2

theorem regionParameters_subset_coreParameters
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    regionParameters e C P ⊆ coreParameters e C P := by
  intro t ht
  refine ⟨physicalPoint e P.modelPoint (C.centres P.chartIndex) t,
    ⟨P.region_subset_core ht.2,
      physicalPoint_isBoundaryPoint e _ _ P.modelPoint_mem_frontier ht.1⟩, ?_⟩
  exact boundaryCoordinate_physicalPoint e _ _ ht.1

/-- The line support of a genuine subordinate weight lies in the open
parameter region, giving room for weak derivative uniqueness. -/
theorem support_weight_subset_regionParameters
    {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P) (i : Fin r) :
    tsupport (weight e C P Q i) ⊆ regionParameters e C (P i) := by
  have hs : tsupport (Q.weights i) ⊆
      (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source := by
    intro p hp
    simpa only [extChartAt_source] using
      (P i).core_subset_source ((P i).region_subset_core (Q.subordinate i hp))
  intro t ht
  obtain ⟨p, hp, htp⟩ := tsupport_lineWeight_subset e (P i).modelPoint
    (C.centres (P i).chartIndex) (Q.weights i) (P i).modelPoint_mem_frontier
    (Q.compact_support i) hs ht
  have htD := boundaryCoordinate_mem_domain e _ _ (P i).modelPoint_mem_frontier
    (by simpa only [extChartAt_source] using hs hp.1) hp.2
  refine ⟨?_, ?_⟩
  · rwa [← htp]
  · rw [← htp]
    change physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
      (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p) ∈ (P i).region
    rw [physicalPoint_boundaryCoordinate e _ _ (P i).modelPoint_mem_frontier
    (by simpa only [extChartAt_source] using hs hp.1) hp.2]
    exact Q.subordinate i hp.1

/-- A zero global physical trace makes the original coordinate reading vanish
almost everywhere on the physical core of every patch. -/
theorem valueTrace_zero_on_physical_core
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0)
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    ∀ᵐ p ∂(ν).restrict (coreBoundary e C P),
      (valueTrace e μ C F rho δ hE hrho hpos P x : ℝ → ℝ)
        (boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) p) = 0 := by
  have hV : (V x : M → ℝ) =ᵐ[ν] 0 := by
    rw [hx]
    exact Lp.coeFn_zero ℝ 2 ν
  filter_upwards [(hread P x).1, ae_restrict_of_ae hV] with p hp hzero
  exact hp.symm.trans hzero

/-- The same conclusion in the genuine line coordinate and Lebesgue measure.
This is the local Dirichlet condition required by flat odd reflection after a
localization supported in the core. -/
theorem valueTrace_zero_on_coreParameters
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0)
    (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) :
    ∀ᵐ t ∂volume.restrict (coreParameters e C P),
      (valueTrace e μ C F rho δ hE hrho hpos P x : ℝ → ℝ) t = 0 := by
  have hp := (ae_physicalPoint_iff e C F hboundary P.modelPoint
    (C.centres P.chartIndex) P.modelPoint_mem_frontier
    (isCompact_coreBoundary e C P) (coreBoundary_subset_source e C P)
    (fun p hp ↦ hp.2) _).mp
      (valueTrace_zero_on_physical_core e μ C F rho δ hE hrho hpos hboundary
        V N hread x hx P)
  have hl := (ae_lengthMeasure_iff e P.modelPoint (C.centres P.chartIndex) F
    P.modelPoint_mem_frontier (isCompact_coreParameters e C P).measurableSet
    (coreParameters_subset_domain e C P) _).mp hp
  filter_upwards [hl, ae_restrict_mem (isCompact_coreParameters e C P).measurableSet] with t ht htK
  rw [boundaryCoordinate_physicalPoint e _ _ (coreParameters_subset_domain e C P htK)] at ht
  exact ht

/-- Multiplication by a function supported in a measurable set turns an
almost-everywhere zero restriction into a globally zero product. -/
theorem mul_eq_zero_of_ae_restrict_tsupport
    {q χ : ℝ → ℝ} {K : Set ℝ} (hK : MeasurableSet K)
    (hχ : tsupport χ ⊆ K) (hq : ∀ᵐ t ∂volume.restrict K, q t = 0) :
    (fun t ↦ χ t * q t) =ᵐ[volume] (0 : ℝ → ℝ) := by
  filter_upwards [ae_imp_of_ae_restrict hq] with t ht
  by_cases hmem : t ∈ K
  · simp only [ht hmem, mul_zero, Pi.zero_apply]
  · have hz : χ t = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hmem (hχ h))
    simp only [hz, zero_mul, Pi.zero_apply]

/-- Every genuine partition weight therefore localizes a globally zero
physical trace to the zero line field on the whole real axis.  This closes
the support issue left by a statement only on a patch core. -/
theorem weighted_valueTrace_zero
    {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    (fun t ↦ weight e C P Q i t *
      (valueTrace e μ C F rho δ hE hrho hpos (P i) x : ℝ → ℝ) t) =ᵐ[volume]
        (0 : ℝ → ℝ) := by
  exact mul_eq_zero_of_ae_restrict_tsupport
    (isCompact_coreParameters e C (P i)).measurableSet
    (support_weight e C P Q i)
    (valueTrace_zero_on_coreParameters e μ C F rho δ hE hrho hpos hboundary
      V N hread x hx (P i))

/-- The derivative of a genuine line weight has no larger support.  Hence
its product with the same zero value trace also vanishes globally; this is
the extra Leibniz term in the tangential first trace of a cutoff product. -/
theorem weightedDerivative_valueTrace_zero
    {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    (fun t ↦ deriv (weight e C P Q i) t *
      (valueTrace e μ C F rho δ hE hrho hpos (P i) x : ℝ → ℝ) t) =ᵐ[volume]
        (0 : ℝ → ℝ) := by
  exact mul_eq_zero_of_ae_restrict_tsupport
    (isCompact_coreParameters e C (P i)).measurableSet
    ((tsupport_deriv_subset (f := weight e C P Q i)).trans
      (support_weight e C P Q i))
    (valueTrace_zero_on_coreParameters e μ C F rho δ hE hrho hpos hboundary
      V N hread x hx (P i))

/-- On every open patch region, global zero Dirichlet data also force the
canonical tangential first trace to vanish.  This is derived from the genuine
H³/² tangential derivative relation and local uniqueness of weak derivatives. -/
theorem firstTrace_tangential_zero_on_regionParameters
    {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → FullChartBoundaryJetSystem.Jet e μ C F rho δ hE hrho hpos
      (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    ∀ᵐ t ∂volume, t ∈ regionParameters e C (P i) →
      (firstTrace e μ C F rho δ hE hrho hpos (P i) 1 x : ℝ → ℝ) t = 0 := by
  let U := regionParameters e C (P i)
  have hUI : U ⊆ Ioo (-scale * Real.pi) (scale * Real.pi) :=
    (regionParameters_subset_coreParameters e C (P i)).trans (hwindow i)
  have H := (trace_tangential_weakLine e μ C F rho δ hE hrho hpos (J i) x).restrict hUI
  have hfcore := valueTrace_zero_on_coreParameters e μ C F rho δ hE hrho hpos
    hboundary V N hread x hx (P i)
  have hf : ∀ᵐ t ∂volume, t ∈ U →
      (valueTrace e μ C F rho δ hE hrho hpos (P i) x : ℝ → ℝ) t = 0 := by
    have hc := (ae_restrict_iff' (isCompact_coreParameters e C (P i)).measurableSet).mp hfcore
    exact hc.mono fun t ht htu ↦ ht (regionParameters_subset_coreParameters e C (P i) htu)
  have HzeroValue : HasWeakLineDerivAtOnLocallyL2 volume (0 : ℝ → ℝ)
      (firstTrace e μ C F rho δ hE hrho hpos (P i) 1 x) 1 U :=
    H.congr_ae_on hf (.of_forall fun _ _ ↦ rfl)
  have Hzero : HasWeakLineDerivAtOnLocallyL2 volume (0 : ℝ → ℝ) (0 : ℝ → ℝ) 1 U :=
    ⟨(hasWeakLineDerivAt_const (μ := volume) 0 (1 : ℝ)).toOn,
      fun _ _ _ ↦ ⟨MemLp.zero, MemLp.zero⟩⟩
  exact HzeroValue.unique_on (isOpen_regionParameters e C (P i)) Hzero

/-- Consequently each subordinate weight times the tangential trace is the
zero field on the entire real line. -/
theorem weighted_firstTrace_tangential_zero
    {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → FullChartBoundaryJetSystem.Jet e μ C F rho δ hE hrho hpos
      (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    (fun t ↦ weight e C P Q i t *
      (firstTrace e μ C F rho δ hE hrho hpos (P i) 1 x : ℝ → ℝ) t) =ᵐ[volume]
        (0 : ℝ → ℝ) := by
  exact mul_eq_zero_of_ae_restrict_tsupport
    (isOpen_regionParameters e C (P i)).measurableSet
    (support_weight_subset_regionParameters e C P Q i)
    ((ae_restrict_iff' (isOpen_regionParameters e C (P i)).measurableSet).mpr
      (firstTrace_tangential_zero_on_regionParameters e μ C F rho δ hE hrho hpos
        hboundary P J hwindow V N hread x hx i))

end SteklovLean.FullChartGlobalZeroTraceLocal

/-- info: 'SteklovLean.FullChartGlobalZeroTraceLocal.coreParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalZeroTraceLocal.coreParameters

/-- info: 'SteklovLean.FullChartGlobalZeroTraceLocal.valueTrace_zero_on_physical_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalZeroTraceLocal.valueTrace_zero_on_physical_core

/-- info: 'SteklovLean.FullChartGlobalZeroTraceLocal.valueTrace_zero_on_coreParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalZeroTraceLocal.valueTrace_zero_on_coreParameters

/-- info: 'SteklovLean.FullChartGlobalZeroTraceLocal.weighted_valueTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalZeroTraceLocal.weighted_valueTrace_zero

/-- info: 'SteklovLean.FullChartGlobalZeroTraceLocal.weightedDerivative_valueTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalZeroTraceLocal.weightedDerivative_valueTrace_zero

/-- info: 'SteklovLean.FullChartGlobalZeroTraceLocal.firstTrace_tangential_zero_on_regionParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalZeroTraceLocal.firstTrace_tangential_zero_on_regionParameters

/-- info: 'SteklovLean.FullChartGlobalZeroTraceLocal.weighted_firstTrace_tangential_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartGlobalZeroTraceLocal.weighted_firstTrace_tangential_zero
