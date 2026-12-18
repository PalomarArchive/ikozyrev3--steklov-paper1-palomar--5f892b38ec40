module
public import SteklovLean.Palomar.Paper1.BridgeV2.PhysicalBoundaryChart
public import SteklovLean.Palomar.Paper1.BridgeV2.CanonicalWeakH1
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryL2
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean WeakDeriv FullChartBoundaryParameter RiemannianBoundaryAtlas
open Palomar.Paper1.Bridge (boundaryModel boundaryIdentity boundaryModel_eq canonicalBoundaryChart canonicalBoundaryChart_coe canonicalBoundaryChart_source)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

theorem isH1_iff_physical_local_weak (f : BoundaryL2 (boundaryMeasure G)) :
    V2.IsH1 (boundaryMeasure G) f ↔
      ∀ (z : Plane) (c : M), z ∈ frontier (range boundaryModel) →
        ∀ x ∈ parameterDomain boundaryIdentity z c,
          ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧ ∃ g : ℝ → ℝ,
            HasWeakLineDerivAtOnLocallyL2 volume
              (fun y ↦ boundaryZeroExtend f (physicalPoint boundaryIdentity z c y)) g 1 W := by
  constructor
  · intro H z c hz x hx
    have hbd : I.IsBoundaryPoint (physicalPoint boundaryIdentity z c x) := by
      simpa only [boundaryModel_eq] using
        physicalPoint_isBoundaryPoint boundaryIdentity z c hz hx
    letI : Nonempty (Boundary (M := M)) := ⟨⟨physicalPoint boundaryIdentity z c x,hbd⟩⟩
    let γ := physicalBoundaryChart z c hz
    obtain ⟨g,hg⟩ := (isH1_iff_curve_weak G f).mp H γ (physicalBoundaryChart_regularCurve z c hz)
    refine ⟨γ.source,γ.open_source,hx,g,hg.congr_on ?_ (fun _ _ ↦ rfl)⟩
    intro y hy
    rw [← physicalBoundaryChart_coe z c hz hy,boundaryZeroExtend_coe]
  · intro H
    apply (isH1_iff_canonical_weak G f).mpr
    intro c
    apply WeakLineLocalWitnessGluing.exists_global_witness
    intro x hx
    have hx' := hx
    rw [canonicalBoundaryChart_source] at hx'
    obtain ⟨W,hW,hxW,g,hg⟩ := H (centre boundaryIdentity c) (c : M)
      (centre_mem_frontier boundaryIdentity c) x hx'
    refine ⟨W ∩ (canonicalBoundaryChart c).source,
      hW.inter (canonicalBoundaryChart c).open_source,⟨hxW,hx⟩,g,
      (hg.restrict inter_subset_left).congr_on ?_ (fun _ _ ↦ rfl)⟩
    intro y hy
    rw [← canonicalBoundaryChart_coe c hy.2,boundaryZeroExtend_coe]
end Palomar.Paper1.BridgeV2
