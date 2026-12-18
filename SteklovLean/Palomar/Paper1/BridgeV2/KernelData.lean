module
public import SteklovLean.Palomar.Paper1.BridgeV2.DataUniqueness
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalArticleAsymptoticExtraction ConformalPhysicalInteractionMap
open ConformalSmoothHarmonicSpace FinitePunctureConformalHarmonicity
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)

abbrev publicKernel := KernelSpace order (analyticGeometry G)

theorem mem_publicKernel_iff (u : M → ℝ) :
    u ∈ publicKernel G order ↔ V2.Admissible G order u ∧
      ∀ b : Boundary (M := M), u b = 0 := by
  change u ∈ paperZeroBoundaryKernel I order (endRadii G)
    (endCharts G) (metricAtOne (analyticGeometry G).metric) ↔ _
  rw [mem_paperZeroBoundaryKernel_iff, admissible_iff_publicHarmonicSpace]
  change _ ↔ (u ∈ paperHarmonicSpace I order (endRadii G)
    (endCharts G) (metricAtOne (analyticGeometry G).metric)) ∧ _
  rw [mem_paperHarmonicSpace_iff]
  constructor
  · rintro ⟨hs, hz, hc, hb⟩
    exact ⟨⟨hs, hz, hc⟩, fun b ↦ hb b b.property⟩
  · rintro ⟨⟨hs, hz, hc⟩, hb⟩
    exact ⟨hs, hz, hc, fun b h ↦ hb ⟨b, h⟩⟩

def publicKernelDataMap : publicKernel G order →ₗ[ℝ] V2.Data order :=
  (publicDataMap G order).comp (kernelToHarmonic order (analyticGeometry G))

theorem kernelData_eq_range : V2.kernelData G order = Set.range (publicKernelDataMap G order) := by
  ext q
  constructor
  · rintro ⟨u, hu, hb, hd⟩
    let ku : publicKernel G order := ⟨u, (mem_publicKernel_iff G order u).mpr ⟨hu, hb⟩⟩
    refine ⟨ku, ?_⟩
    exact (hasData_iff_publicDataMap G order
      (kernelToHarmonic order (analyticGeometry G) ku) q).mp hd
  · rintro ⟨ku, rfl⟩
    have hh := (mem_publicKernel_iff G order ku.val).mp ku.property
    exact ⟨ku.val, hh.1, hh.2,
      hasData_publicDataMap G order
        (kernelToHarmonic order (analyticGeometry G) ku)⟩

end Palomar.Paper1.BridgeV2
