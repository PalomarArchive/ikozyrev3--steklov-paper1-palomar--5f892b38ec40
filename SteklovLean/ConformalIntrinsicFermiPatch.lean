module

public import SteklovLean.ConformalBoundaryReparameterization
public import SteklovLean.ConformalSourceFermiForm
public import SteklovLean.CompactOneSidedCollar

@[expose] public section

/-! Express an original source Fermi chart using an intrinsic boundary point
and nonpositive normal time. Domain, continuity, injectivity and seam trace
are derived from the same source chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Manifold Module Filter
open scoped Topology ContDiff
namespace SteklovLean.ConformalIntrinsicFermiPatch
open ProductHalfPlaneC1Splice FullChartAffineWeakJet ConformalSourceMetricExtension
open ConformalBoundaryReparameterization FullChartBoundaryParameter CompactOneSidedCollar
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
local notation "∂M" => {p : M // ModelWithCorners.IsBoundaryPoint I p}

/-- The boundary point is intrinsic; the chart parameter is recovered. -/
def patch (z : E) (c : M) (F : Plane → M) (p : ∂M × OldTime) : M :=
  F ((p.2 : ℝ), parameter e z c p.1.1)

def boundaryDomain (z : E) (c : M) (J : Set ℝ) : Set ∂M :=
  {p | p.1 ∈ (chartAt (EuclideanHalfSpace 2) c).source ∧ parameter e z c p.1 ∈ J}

theorem isOpen_boundaryDomain (z : E) (c : M) {J : Set ℝ} (hJ : IsOpen J) :
    IsOpen (boundaryDomain e z c J) := by
  have hc : IsOpen {p : ∂M | p.1 ∈ (chartAt (EuclideanHalfSpace 2) c).source} :=
    (chartAt (EuclideanHalfSpace 2) c).open_source.preimage continuous_subtype_val
  have hp : ContinuousOn (fun p : ∂M => parameter e z c p.1)
      {p | p.1 ∈ (chartAt (EuclideanHalfSpace 2) c).source} := by
    intro p hpc
    exact ((parameter_continuousAt e z c p.1 hpc).comp continuous_subtype_val.continuousAt).continuousWithinAt
  exact hp.isOpen_inter_preimage hc hJ

theorem parameter_injOn (z : E) (c : M) (hz : z ∈ frontier (range I)) :
    InjOn (fun p : ∂M => parameter e z c p.1)
      {p | p.1 ∈ (chartAt (EuclideanHalfSpace 2) c).source} := by
  intro p hp q hq he
  apply Subtype.ext
  have hpr := (parameter_represents e z c p.1 hz hp p.property).2.1
  have hqr := (parameter_represents e z c q.1 hz hq q.property).2.1
  change parameter e z c p.1 = parameter e z c q.1 at he
  rw [← hpr, ← hqr, he]

theorem patch_trace (z : E) (c : M) (hz : z ∈ frontier (range I))
    {r : ℝ} {F : Plane → M}
    (htrace : ∀ θ ∈ Ioo (-r) r, F (0,θ) = physicalPoint e z c θ)
    {p : ∂M} (hp : p ∈ boundaryDomain e z c (Ioo (-r) r)) :
    patch e z c F (p,zeroTime) = p.1 := by
  change F (0,parameter e z c p.1) = p.1
  rw [htrace _ hp.2]
  exact (parameter_represents e z c p.1 hz hp.1 p.property).2.1

theorem patch_injOn (z : E) (c : M) (hz : z ∈ frontier (range I))
    {r : ℝ} {F : Plane → M} (hF : InjOn F (Ioc (-r) 0 ×ˢ Ioo (-r) r)) :
    InjOn (patch e z c F) (boundaryDomain e z c (Ioo (-r) r) ×ˢ strip r) := by
  intro p hp q hq he
  have hep := hF (x₁ := ((p.2 : ℝ),parameter e z c p.1.1))
    ⟨⟨hp.2,p.2.property⟩,hp.1.2⟩
    (x₂ := ((q.2 : ℝ),parameter e z c q.1.1)) ⟨⟨hq.2,q.2.property⟩,hq.1.2⟩ he
  apply Prod.ext
  · have hpar := congrArg (fun v : Plane => v.2) hep
    exact parameter_injOn e z c hz hp.1.1 hq.1.1 hpar
  · exact Subtype.ext (congrArg Prod.fst hep)

theorem patch_continuousOn (z : E) (c : M) {r : ℝ} {F : Plane → M}
    (hF : ContinuousOn F (Ioc (-r) 0 ×ˢ Ioo (-r) r)) :
    ContinuousOn (patch e z c F) (boundaryDomain e z c (Ioo (-r) r) ×ˢ strip r) := by
  have hp : ContinuousOn (fun p : ∂M => parameter e z c p.1)
      (boundaryDomain e z c (Ioo (-r) r)) := by
    intro p hpc
    exact ((parameter_continuousAt e z c p.1 hpc.1).comp continuous_subtype_val.continuousAt).continuousWithinAt
  apply hF.comp
    (continuous_subtype_val.continuousOn.comp continuousOn_snd (fun _ _ => mem_univ _)
      |>.prodMk (hp.comp continuousOn_fst (fun _ hp => hp.1)))
  intro p hp
  exact ⟨⟨hp.2,p.2.property⟩,hp.1.2⟩

/-- Source Fermi data give the local inputs needed by the finite gluing theorem. -/
theorem patch_local_data (z : E) (c : M) (hz : z ∈ frontier (range I))
    {r : ℝ} (hr : 0 < r) {F : Plane → M}
    (hF : ContMDiffOn 𝓘(ℝ, Plane) I ∞ F (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (hinj : InjOn F (Ioc (-r) 0 ×ˢ Ioo (-r) r))
    (htrace : ∀ θ ∈ Ioo (-r) r, F (0,θ) = physicalPoint e z c θ)
    {p : ∂M} (hp : p ∈ boundaryDomain e z c (Ioo (-r) r)) :
    patch e z c F (p,zeroTime) = p.1 ∧
    ContinuousAt (patch e z c F) (p,zeroTime) ∧
    ∃ W ∈ 𝓝 (p,zeroTime), InjOn (patch e z c F) W := by
  have hs : IsOpen (strip r) := isOpen_Ioi.preimage continuous_subtype_val
  have hz0 : zeroTime ∈ strip r := by change -r < (0 : ℝ); linarith
  have hn : boundaryDomain e z c (Ioo (-r) r) ×ˢ strip r ∈ 𝓝 (p,zeroTime) :=
    ((isOpen_boundaryDomain e z c isOpen_Ioo).prod hs).mem_nhds ⟨hp,hz0⟩
  exact ⟨patch_trace e z c hz htrace hp,
    (patch_continuousOn e z c hF.continuousOn _ ⟨hp,hz0⟩).continuousAt hn,
    _,hn,patch_injOn e z c hz hinj⟩

/-- A uniform coordinate comparison near a seam point becomes equality of
intrinsic one-sided patch germs. The original boundary point is recovered
before evaluating the target parameter. -/
theorem patch_eventuallyEq (z zd : E) (c d : M)
    (hz : z ∈ frontier (range I)) {F G : Plane → M} {p : ∂M}
    (hp : p.1 ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    {r : ℝ} (hr : 0 < r)
    (he : ∀ θ ∈ Metric.ball (parameter e z c p.1) r, ∀ t ∈ Ioc (-r) 0,
      F (t,θ) = G (t,parameter e zd d (physicalPoint e z c θ))) :
    patch e z c F =ᶠ[𝓝 (p,zeroTime)] patch e zd d G := by
  have hs : IsOpen (strip r) := isOpen_Ioi.preimage continuous_subtype_val
  have hz0 : zeroTime ∈ strip r := by change -r < (0 : ℝ); linarith
  have hn : boundaryDomain e z c (Metric.ball (parameter e z c p.1) r) ×ˢ strip r ∈
      𝓝 (p,zeroTime) :=
    ((isOpen_boundaryDomain e z c Metric.isOpen_ball).prod hs).mem_nhds
      ⟨⟨hp,Metric.mem_ball_self hr⟩,hz0⟩
  apply Filter.mem_of_superset hn
  intro q hq
  have hrep := (parameter_represents e z c q.1.1 hz hq.1.1 q.1.property).2.1
  have h := he _ hq.1.2 (q.2 : ℝ) ⟨hq.2,q.2.property⟩
  rw [hrep] at h
  exact h

/-- Every boundary point belongs to the patch domain centered at its own
coordinates in any original chart containing it. -/
theorem center_mem_boundaryDomain (c : M) {p : ∂M}
    (hp : p.1 ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    {r : ℝ} (hr : 0 < r) :
    p ∈ boundaryDomain e (extChartAt I c p.1) c (Ioo (-r) r) := by
  refine ⟨hp,?_⟩
  rw [parameter_center]
  exact ⟨by linarith,hr⟩

end SteklovLean.ConformalIntrinsicFermiPatch

/-- info: 'SteklovLean.ConformalIntrinsicFermiPatch.isOpen_boundaryDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicFermiPatch.isOpen_boundaryDomain

/-- info: 'SteklovLean.ConformalIntrinsicFermiPatch.parameter_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicFermiPatch.parameter_injOn

/-- info: 'SteklovLean.ConformalIntrinsicFermiPatch.patch_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicFermiPatch.patch_trace

/-- info: 'SteklovLean.ConformalIntrinsicFermiPatch.patch_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicFermiPatch.patch_injOn

/-- info: 'SteklovLean.ConformalIntrinsicFermiPatch.patch_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicFermiPatch.patch_continuousOn

/-- info: 'SteklovLean.ConformalIntrinsicFermiPatch.patch_local_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicFermiPatch.patch_local_data

/-- info: 'SteklovLean.ConformalIntrinsicFermiPatch.patch_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicFermiPatch.patch_eventuallyEq

/-- info: 'SteklovLean.ConformalIntrinsicFermiPatch.center_mem_boundaryDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicFermiPatch.center_mem_boundaryDomain
