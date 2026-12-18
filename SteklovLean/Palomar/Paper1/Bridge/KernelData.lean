module

public import SteklovLean.Palomar.Paper1.Bridge.DataUniqueness

@[expose] public section

/-! B4.12: the public kernel data is the true image of the physical zero-boundary kernel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalArticleAsymptoticExtraction ConformalPhysicalInteractionMap
open ConformalSmoothHarmonicSpace FinitePunctureConformalHarmonicity
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

abbrev publicKernel := KernelSpace (fun _ : Unit ↦ 1) (punctureGeometry S P)

theorem mem_publicKernel_iff (u : M → ℝ) :
    u ∈ publicKernel S P ↔ Admissible S P u ∧
      ∀ b : Boundary (M := M), u b = 0 := by
  change u ∈ paperZeroBoundaryKernel I (fun _ : Unit ↦ 1) (fun _ ↦ P.radius)
    (fun _ ↦ P.chart) (metricAtOne (punctureGeometry S P).metric) ↔ _
  rw [mem_paperZeroBoundaryKernel_iff, admissible_iff_publicHarmonicSpace]
  change _ ↔ (u ∈ paperHarmonicSpace I (fun _ : Unit ↦ 1) (fun _ ↦ P.radius)
    (fun _ ↦ P.chart) (metricAtOne (punctureGeometry S P).metric)) ∧ _
  rw [mem_paperHarmonicSpace_iff]
  constructor
  · rintro ⟨hs, hz, hc, hb⟩
    exact ⟨⟨hs, hz, hc⟩, fun b ↦ hb b b.property⟩
  · rintro ⟨⟨hs, hz, hc⟩, hb⟩
    exact ⟨hs, hz, hc, fun b h ↦ hb ⟨b, h⟩⟩

def publicKernelDataMap : publicKernel S P →ₗ[ℝ] DataSpace :=
  (publicDataMap S P).comp (kernelToHarmonic (fun _ : Unit ↦ 1) (punctureGeometry S P))

theorem kernelData_eq_range : kernelData S P = Set.range (publicKernelDataMap S P) := by
  ext q
  constructor
  · rintro ⟨u, hu, hb, hd⟩
    let ku : publicKernel S P := ⟨u, (mem_publicKernel_iff S P u).mpr ⟨hu, hb⟩⟩
    refine ⟨ku, ?_⟩
    exact (hasData_iff_publicDataMap S P
      (kernelToHarmonic (fun _ : Unit ↦ 1) (punctureGeometry S P) ku) q).mp hd
  · rintro ⟨ku, rfl⟩
    have hh := (mem_publicKernel_iff S P ku.val).mp ku.property
    exact ⟨ku.val, hh.1, hh.2,
      hasData_publicDataMap S P
        (kernelToHarmonic (fun _ : Unit ↦ 1) (punctureGeometry S P) ku)⟩

end Palomar.Paper1.Bridge
