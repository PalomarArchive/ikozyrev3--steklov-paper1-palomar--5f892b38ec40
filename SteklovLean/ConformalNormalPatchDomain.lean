module

public import SteklovLean.ConformalNormalPatchData

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalPatchDomain
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalPhysicalNormalCoordinates ConformalAngularMetric ConformalRegionMetricReading
open ConformalFermiMixedVariation ConformalNormalBilinearForm
open ConformalReflectedInitialNormal ConformalSmoothBoundaryInitialData FullChartBoundaryParameter
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

open ConformalNormalPatchData ConformalIntrinsicFermiPatch ConformalBoundaryReparameterization
open CompactOneSidedCollar
local notation "∂M" => {p : M // ModelWithCorners.IsBoundaryPoint I p}

variable {z : E} {c : M}

def domain (P : Data e z c) : Set ∂M :=
  boundaryDomain e z c (Ioo (-min P.s P.rho) (min P.s P.rho)) ∩
    {p | (0,parameter e z c p.1) ∈ P.W}

theorem isOpen_domain (P : Data e z c) : IsOpen (domain e P) := by
  have hp : ContinuousOn (fun p : ∂M => ((0 : ℝ),parameter e z c p.1))
      (boundaryDomain e z c (Ioo (-min P.s P.rho) (min P.s P.rho))) := by
    intro p hpc
    exact (continuousAt_const.prodMk
      ((parameter_continuousAt e z c p.1 hpc.1).comp continuous_subtype_val.continuousAt)).continuousWithinAt
  exact hp.isOpen_inter_preimage (isOpen_boundaryDomain e z c isOpen_Ioo) P.open_W

/-- Every point of this domain has all base-parameter conditions required
by the actual two-flow comparison, as well as the source Fermi radius. -/
theorem domain_data (P : Data e z c) {p : ∂M} (hp : p ∈ domain e P) :
    p.1 ∈ (chartAt (EuclideanHalfSpace 2) c).source ∧
    parameter e z c p.1 ∈ parameterDomain e z c ∧
    parameter e z c p.1 ∈ Ioo (-P.s) P.s ∧
    parameter e z c p.1 ∈ Ioo (-P.rho) P.rho ∧
    (0,parameter e z c p.1) ∈ P.W := by
  have hs := min_le_left P.s P.rho
  have hr := min_le_right P.s P.rho
  exact ⟨hp.1.1,(parameter_represents e z c p.1 P.boundary hp.1.1 p.property).1,
    ⟨by linarith [hp.1.2.1],by linarith [hp.1.2.2]⟩,
    ⟨by linarith [hp.1.2.1],by linarith [hp.1.2.2]⟩,hp.2⟩

theorem center_mem_domain (P : Data e z c) {p : ∂M}
    (hp : p.1 ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hz : z = extChartAt I c p.1) : p ∈ domain e P := by
  have hpar : parameter e z c p.1 = 0 := by rw [hz,parameter_center]
  have hr := lt_min P.s_pos P.rho_pos
  exact ⟨⟨hp,by rw [hpar]; exact ⟨by linarith,hr⟩⟩,by simpa only [mem_setOf_eq,hpar] using P.zero_W⟩

theorem local_data (P : Data e z c) {p : ∂M} (hp : p ∈ domain e P) :
    patch e z c P.F (p,zeroTime) = p.1 ∧
    ContinuousAt (patch e z c P.F) (p,zeroTime) ∧
    ∃ W ∈ 𝓝 (p,zeroTime), InjOn (patch e z c P.F) W := by
  have hd := domain_data e P hp
  exact patch_local_data e z c P.boundary P.s_pos P.smooth_F P.injective_F P.trace_F
    ⟨hd.1,hd.2.2.1⟩

/-- Every original boundary point has a source-constructed patch whose open
domain retains both the Fermi and comparison data and contains that point. -/
theorem exists_patch_at (p : ∂M) :
    ∃ P : Data e (extChartAt I p.1 p.1) p.1, p ∈ domain e P := by
  obtain ⟨P⟩ := nonempty_data e (extChartAt I p.1 p.1) p.1
    ((extChartAt I p.1).map_source (mem_extChartAt_source p.1)) p.property
  exact ⟨P,center_mem_domain e P (mem_chart_source _ p.1) rfl⟩

/-- Compactness extracts a finite cover by patches constructed from the
original metric. The family retains all comparison and Fermi witnesses. -/
theorem exists_finite_patch_cover [CompactSpace ∂M] [Nonempty ∂M] :
    ∃ (P : ∀ p : ∂M, Data e (extChartAt I p.1 p.1) p.1) (S : Finset ∂M),
      S.Nonempty ∧ (∀ p, p ∈ domain e (P p)) ∧
      ∀ x : ∂M, ∃ p ∈ S, x ∈ domain e (P p) := by
  classical
  choose P hp using (exists_patch_at (M := M) e)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun p => domain e (P p)) (fun p => isOpen_domain e (P p))
    (fun p _ => mem_iUnion.mpr ⟨p,hp p⟩)
  have hc : ∀ x : ∂M, ∃ p ∈ S, x ∈ domain e (P p) := by
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hS (mem_univ x))
    obtain ⟨hiS,hxi⟩ := mem_iUnion.mp hi
    exact ⟨i,hiS,hxi⟩
  obtain ⟨p,hpS,_⟩ := hc (Classical.choice (inferInstance : Nonempty ∂M))
  exact ⟨P,S,⟨p,hpS⟩,hp,hc⟩

end SteklovLean.ConformalNormalPatchDomain

/-- info: 'SteklovLean.ConformalNormalPatchDomain.isOpen_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchDomain.isOpen_domain

/-- info: 'SteklovLean.ConformalNormalPatchDomain.domain_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchDomain.domain_data

/-- info: 'SteklovLean.ConformalNormalPatchDomain.center_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchDomain.center_mem_domain

/-- info: 'SteklovLean.ConformalNormalPatchDomain.local_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchDomain.local_data

/-- info: 'SteklovLean.ConformalNormalPatchDomain.exists_patch_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchDomain.exists_patch_at

/-- info: 'SteklovLean.ConformalNormalPatchDomain.exists_finite_patch_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchDomain.exists_finite_patch_cover
