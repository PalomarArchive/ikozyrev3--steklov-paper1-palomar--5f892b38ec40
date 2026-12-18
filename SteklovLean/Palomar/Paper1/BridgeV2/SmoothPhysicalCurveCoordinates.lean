module
public import SteklovLean.Palomar.Paper1.BridgeV2.SmoothBoundaryCurveCoordinates
public import SteklovLean.Palomar.Paper1.BridgeV2.CanonicalBoundaryCharts
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean FullChartAffineWeakJet FullChartBoundaryParameter RiemannianBoundaryAtlas
open Palomar.Paper1.Bridge (boundaryModel boundaryIdentity boundaryModel_eq canonicalBoundaryChart canonicalBoundaryChart_coe canonicalBoundaryChart_source)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

theorem exists_smooth_physical_curve_coordinate
    (γ : OpenPartialHomeomorph ℝ (Boundary (M := M))) (hγ : V2.RegularCurve γ)
    {t : ℝ} (ht : t ∈ γ.source) :
    ∃ (c : boundaryModel.boundary M) (Q : OpenPartialHomeomorph ℝ ℝ),
      t ∈ Q.source ∧ Q.source ⊆ γ.source ∧
      Q.target ⊆ (canonicalBoundaryChart c).source ∧
      (∀ s ∈ Q.source, ContDiffAt ℝ ∞ Q s) ∧
      (∀ y ∈ Q.target, ContDiffAt ℝ ∞ Q.symm y) ∧
      (∀ s ∈ Q.source, canonicalBoundaryChart c (Q s) = γ s) := by
  obtain ⟨Q,htQ,hQt,hsub,hsmooth,hinv,hread,htarget⟩ :=
    exists_smooth_boundary_curve_coordinate γ hγ ht
  let c : boundaryModel.boundary M := ⟨γ t,by simpa only [boundaryModel_eq] using (γ t).property⟩
  have hcentre : centre boundaryIdentity c = extChartAt I (γ t : M) (γ t : M) := by
    change extChartAt boundaryModel (γ t : M) (γ t : M) = _
    rw [boundaryModel_eq]
  have hline (r : ℝ) : linePoint boundaryIdentity (centre boundaryIdentity c) r =
      extChartAt I (γ t : M) (γ t : M) + r • EuclideanSpace.single (1 : Fin 2) 1 := by
    rw [linePoint,hcentre,SteklovLean.HuberLocalBoundarySpeedMeasure.axis_id]
  have hdom : Q.target ⊆ (canonicalBoundaryChart c).source := by
    intro r hr
    rw [canonicalBoundaryChart_source]
    change linePoint boundaryIdentity (centre boundaryIdentity c) r ∈ (extChartAt boundaryModel (γ t : M)).target
    rw [hline,boundaryModel_eq]
    exact htarget r hr
  refine ⟨c,Q,htQ,hsub,hdom,hsmooth,hinv,?_⟩
  intro s hs
  apply Subtype.ext
  rw [canonicalBoundaryChart_coe c (hdom (Q.map_source hs))]
  change (extChartAt boundaryModel (γ t : M)).symm
    (linePoint boundaryIdentity (centre boundaryIdentity c) (Q s)) = _
  rw [hline,boundaryModel_eq]
  exact hread s hs
end Palomar.Paper1.BridgeV2
