module

public import SteklovLean.ConformalNormalPatchCompatibility
public import SteklovLean.FiniteOneSidedCollarGluing

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalGluedNormalMap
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

open ConformalNormalPatchDomain

/-- A uniformly injective one-sided map is constructed from the original
smooth metric and compact nonempty boundary. The actual finite Fermi cover
and local germ identities are retained for subsequent smooth collar transfer.
This endpoint does not yet assert global smoothness or neighborhood coverage. -/
theorem exists_injective_normal_map [CompactSpace ∂M] [Nonempty ∂M] :
    ∃ (P : ∀ p : ∂M, Data e (extChartAt I p.1 p.1) p.1) (S : Finset ∂M)
      (r : ℝ) (F : ∂M × OldTime → M),
      S.Nonempty ∧ (∀ x : ∂M, ∃ p ∈ S, x ∈ domain e (P p)) ∧ 0 < r ∧
      (∀ i ∈ S, ∀ x ∈ domain e (P i),
        F =ᶠ[𝓝 (x,zeroTime)] patch e (extChartAt I i.1 i.1) i.1 (P i).F) ∧
      (∀ x, F (x,zeroTime) = x.1) ∧
      (∀ x, ContinuousAt F (x,zeroTime)) ∧ InjOn F (univ ×ˢ strip r) := by
  classical
  obtain ⟨P,S,hS,hcent,hcover⟩ := exists_finite_patch_cover (M := M) e
  obtain ⟨i,hiS⟩ := hS
  letI : Nonempty S := ⟨⟨i,hiS⟩⟩
  let O : S → Set ∂M := fun i => domain e (P i.1)
  let f : S → ∂M × OldTime → M := fun i =>
    patch e (extChartAt I i.1.1 i.1.1) i.1.1 (P i.1).F
  have hcoverO : ∀ x : ∂M, ∃ i : S, x ∈ O i := by
    intro x
    obtain ⟨i,hi,hxi⟩ := hcover x
    exact ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨r,F,hr,hg,ht,hc,hinj⟩ :=
    FiniteOneSidedCollarGluing.exists_injective_gluing_of_open_cover O
      (fun i => isOpen_domain e (P i.1)) hcoverO f (fun p : ∂M => p.1)
      Subtype.val_injective
      (fun i x hx => (local_data e (P i.1) hx).1)
      (fun i j x hx => ConformalNormalPatchCompatibility.eventuallyEq e (P i.1) (P j.1) hx)
      (fun i x hx => (local_data e (P i.1) hx).2.1)
      (fun i x hx => (local_data e (P i.1) hx).2.2)
  refine ⟨P,S,r,F,⟨i,hiS⟩,hcover,hr,?_,ht,hc,hinj⟩
  intro i hi x hx
  exact hg ⟨i,hi⟩ x hx

end SteklovLean.ConformalGluedNormalMap

/-- info: 'SteklovLean.ConformalGluedNormalMap.exists_injective_normal_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalGluedNormalMap.exists_injective_normal_map
