module

public import SteklovLean.Palomar.Paper1.Bridge.BoundaryLengthUnique
public import SteklovLean.Palomar.Paper1.Bridge.BoundaryL2

@[expose] public section

/-! B5.17: coordinate-smooth boundary data equal actual global smooth traces. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

theorem smoothBoundary_iff (f : Boundary (M := M) → ℝ) :
    SmoothBoundary (M := M) f ↔ f ∈ smoothBoundaryData := by
  constructor
  · rintro ⟨u, hu, hf⟩
    have he : f = ConformalSmoothHarmonicSpace.boundaryRestriction I u := funext hf
    rw [he]
    exact boundaryRestriction_mem hu
  · intro hf
    obtain ⟨u, hu, he⟩ := ConformalSmoothBoundaryL2.exists_extension ⟨f, hf⟩
    refine ⟨u, hu, fun q ↦ ?_⟩
    have h := he q.property
    simpa only [zeroExtension_at_boundary] using h.symm

variable [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

theorem boundaryL2Equiv_toL2 (f : smoothBoundaryData (M := M)) :
    boundaryL2Equiv S (ConformalSmoothBoundaryL2.toL2 (surfaceMetricOne S) S.boundary_compact f)
      =ᵐ[boundaryMeasure S] f.val := by
  let g := ConformalSmoothBoundaryL2.toL2 (surfaceMetricOne S) S.boundary_compact f
  have he : g =ᵐ[physicalMeasure S] zeroExtension f.val :=
    ConformalSmoothBoundaryL2.toL2_ae _ _ f
  have hm : ∀ᵐ q ∂Measure.map (Subtype.val : Boundary (M := M) → M) (boundaryMeasure S),
      g q = zeroExtension f.val q := by rwa [map_boundaryMeasure S]
  have hb := ae_of_ae_map
    (boundary_inclusion_measurableEmbedding (M := M)).measurable.aemeasurable hm
  filter_upwards [boundaryL2Equiv_coe S g, hb] with q hq hq'
  exact hq.trans (hq'.trans (zeroExtension_at_boundary f.val q))

theorem trace_toL2 {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    Trace (boundaryMeasure S) u
      (boundaryL2Equiv S (ConformalSmoothBoundaryL2.toL2 (surfaceMetricOne S) S.boundary_compact
        ⟨ConformalSmoothHarmonicSpace.boundaryRestriction I u, boundaryRestriction_mem hu⟩)) :=
  boundaryL2Equiv_toL2 S _

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.smoothBoundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.smoothBoundary_iff
