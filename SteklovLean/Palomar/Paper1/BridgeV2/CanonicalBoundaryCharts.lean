module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryLength
import all Mathlib.Basic.Real.Basic
public import SteklovLean.Palomar.Paper1.Bridge.CanonicalBoundaryCharts
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean FullChartAffineWeakJet RiemannianBoundaryAtlas FullChartBoundaryParameter FullChartBoundaryTransition
open Palomar.Paper1.Bridge (boundaryModel boundaryIdentity boundaryModel_eq identity_halfSpace_model canonicalBoundaryChart canonicalBoundaryChart_source canonicalBoundaryChart_coe canonicalBoundaryChart_cover)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
theorem canonicalBoundaryChart_regularCurve (c : boundaryModel.boundary M) :
    V2.RegularCurve (canonicalBoundaryChart c) := by
  have he {t : ℝ} (ht : t ∈ (canonicalBoundaryChart c).source) :
      (fun s ↦ (canonicalBoundaryChart c s : M)) =ᶠ[𝓝 t]
        physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M) := by
    filter_upwards [(canonicalBoundaryChart c).open_source.mem_nhds ht] with s hs
    exact canonicalBoundaryChart_coe c hs
  constructor
  · intro t ht
    have ht' := ht
    rw [canonicalBoundaryChart_source] at ht'
    have hp := contMDiffAt_physicalPoint_smooth boundaryIdentity (centre boundaryIdentity c)
      (c : M) (centre_mem_frontier boundaryIdentity c) ht'
    have hp' : ContMDiffAt 𝓘(ℝ, ℝ) I ∞
        (physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M)) t := by
      simpa only [boundaryModel_eq] using hp
    exact ((he ht).contMDiffAt_iff.mpr hp').contMDiffWithinAt
  · intro t ht
    have ht' := ht
    rw [canonicalBoundaryChart_source] at ht'
    unfold V2.velocity
    rw [(he ht).mfderiv_eq]
    have hd := FullChartBoundaryLength.mfderiv_physicalPoint_one boundaryIdentity
      (centre boundaryIdentity c) (c : M) (centre_mem_frontier boundaryIdentity c) ht'
    have hn := ImmersionChartConormal.axis_ne_zero (I := boundaryModel)
      (halfSpaceBasis boundaryIdentity) (c : M)
      (physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M) t)
      (physicalPoint_mem_source boundaryIdentity (centre boundaryIdentity c) (c : M) ht') (1 : Fin 2)
    have hne : mfderiv 𝓘(ℝ, ℝ) I
        (physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M)) t 1 ≠ 0 := by
      have hn₀ := hd.trans_ne hn
      change @Ne Plane _ 0 at hn₀ ⊢
      rw [identity_halfSpace_model] at hn₀
      exact hn₀
    intro hz
    apply hne
    exact (tangentSpaceCast I _ _).injective (hz.trans (map_zero _).symm)
end Palomar.Paper1.BridgeV2
