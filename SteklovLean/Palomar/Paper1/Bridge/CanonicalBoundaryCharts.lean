module

public import SteklovLean.Palomar.Paper1.Bridge.BoundaryLength

@[expose] public section

/-! Genuine regular arclength-test charts cover the actual boundary subtype. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean RiemannianBoundaryAtlas FullChartBoundaryParameter FullChartBoundaryTransition
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

def boundaryModelHomeomorph : boundaryModel.boundary M ≃ₜ Boundary (M := M) :=
  Homeomorph.setCongr (by rw [boundaryModel_eq])

def canonicalBoundaryChart (c : boundaryModel.boundary M) :
    OpenPartialHomeomorph ℝ (Boundary (M := M)) :=
  (RiemannianBoundaryAtlas.chart boundaryIdentity c).symm.trans
    (boundaryModelHomeomorph (M := M)).toOpenPartialHomeomorph

theorem canonicalBoundaryChart_source (c : boundaryModel.boundary M) :
    (canonicalBoundaryChart c).source =
      parameterDomain boundaryIdentity (centre boundaryIdentity c) (c : M) := by
  simp [canonicalBoundaryChart, OpenPartialHomeomorph.trans_source]
  rfl

theorem canonicalBoundaryChart_coe (c : boundaryModel.boundary M) {t : ℝ}
    (ht : t ∈ (canonicalBoundaryChart c).source) :
    (canonicalBoundaryChart c t : M) = physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M) t := by
  change (RiemannianBoundaryAtlas.inverse boundaryIdentity c t : M) = _
  exact RiemannianBoundaryAtlas.inverse_coe boundaryIdentity c
    (by rwa [canonicalBoundaryChart_source] at ht)

theorem canonicalBoundaryChart_smooth (c : boundaryModel.boundary M) :
    ContDiffOn ℝ ∞ (boundaryPosition S ∘ canonicalBoundaryChart c) (canonicalBoundaryChart c).source := by
  have hS : ContMDiff boundaryModel 𝓘(ℝ, Ambient) ∞ S.position := by
    simpa only [boundaryModel_eq] using S.smooth
  apply ContDiffOn.congr (f := fun t ↦ S.position
    (physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M) t))
  · intro t ht
    have ht' := ht
    rw [canonicalBoundaryChart_source] at ht'
    exact ((hS.contMDiffAt.comp t
      (contMDiffAt_physicalPoint_smooth boundaryIdentity (centre boundaryIdentity c) (c : M)
        (centre_mem_frontier boundaryIdentity c) ht')).contDiffAt).contDiffWithinAt
  · intro t ht
    exact congrArg S.position (canonicalBoundaryChart_coe c ht)

theorem canonicalBoundaryChart_regular (c : boundaryModel.boundary M) :
    ∀ t ∈ (canonicalBoundaryChart c).source,
      deriv (boundaryPosition S ∘ canonicalBoundaryChart c) t ≠ 0 := by
  intro t ht
  let F := (fixedImmersion S).transContinuousLinearEquiv boundaryIdentity
  have ht' := ht
  rw [canonicalBoundaryChart_source] at ht'
  have hd := FullChartBoundaryLength.density_eq_norm_deriv boundaryIdentity
    (centre boundaryIdentity c) (c : M) F (centre_mem_frontier boundaryIdentity c) ht'
  have hp := FullChartBoundaryLength.density_pos boundaryIdentity
    (centre boundaryIdentity c) (c : M) F ht'
  have he : (boundaryPosition S ∘ canonicalBoundaryChart c) =ᶠ[𝓝 t]
      FullChartBoundaryLength.immersedCurve boundaryIdentity (centre boundaryIdentity c) (c : M) F := by
    filter_upwards [(canonicalBoundaryChart c).open_source.mem_nhds ht] with s hs
    exact congrArg S.position (canonicalBoundaryChart_coe c hs)
  intro hz
  rw [← he.deriv_eq, hz, norm_zero] at hd
  linarith

theorem canonicalBoundaryChart_cover (q : Boundary (M := M)) :
    ∃ c : boundaryModel.boundary M, q ∈ (canonicalBoundaryChart c).target := by
  let c := (boundaryModelHomeomorph (M := M)).symm q
  have hc := RiemannianBoundaryAtlas.chart_self_mem boundaryIdentity c
  refine ⟨c, ?_⟩
  change q ∈ ((RiemannianBoundaryAtlas.chart boundaryIdentity c).symm.trans
    (boundaryModelHomeomorph (M := M)).toOpenPartialHomeomorph).target
  change q ∈ univ ∧ (boundaryModelHomeomorph (M := M)).symm q ∈
    (RiemannianBoundaryAtlas.chart boundaryIdentity c).source
  exact ⟨mem_univ _, hc⟩

end Palomar.Paper1.Bridge
