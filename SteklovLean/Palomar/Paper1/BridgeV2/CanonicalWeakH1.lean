module
public import SteklovLean.Palomar.Paper1.BridgeV2.SmoothPhysicalCurveCoordinates
public import SteklovLean.Palomar.Paper1.BridgeV2.CurveWeakH1
public import SteklovLean.WeakLineCompactChain
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean WeakDeriv
open Palomar.Paper1.Bridge (boundaryModel canonicalBoundaryChart)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

theorem isH1_iff_canonical_weak (f : BoundaryL2 (boundaryMeasure G)) :
    V2.IsH1 (boundaryMeasure G) f ↔
      ∀ c : boundaryModel.boundary M, ∃ h : ℝ → ℝ,
        HasWeakLineDerivAtOnLocallyL2 volume
          (fun t ↦ f (canonicalBoundaryChart c t)) h 1 (canonicalBoundaryChart c).source := by
  rw [isH1_iff_curve_weak]
  constructor
  · intro H c
    exact H (canonicalBoundaryChart c) (canonicalBoundaryChart_regularCurve c)
  · intro H γ hγ
    apply WeakLineLocalWitnessGluing.exists_global_witness
    intro t ht
    obtain ⟨c,Q,htQ,hsub,hdom,hsmooth,hinv,hread⟩ :=
      exists_smooth_physical_curve_coordinate γ hγ ht
    obtain ⟨h,hh⟩ := H c
    have hw := WeakLineCompactChain.weakLine_comp_locallyL2 Q hsmooth hinv hh
    have he : Q.source ∩ Q ⁻¹' (canonicalBoundaryChart c).source = Q.source :=
      inter_eq_left.mpr (fun s hs ↦ hdom (Q.map_source hs))
    rw [he] at hw
    refine ⟨Q.source,Q.open_source,htQ,_,hw.congr_on ?_ (fun _ _ ↦ rfl)⟩
    intro s hs
    exact congrArg f (hread s hs)
end Palomar.Paper1.BridgeV2
