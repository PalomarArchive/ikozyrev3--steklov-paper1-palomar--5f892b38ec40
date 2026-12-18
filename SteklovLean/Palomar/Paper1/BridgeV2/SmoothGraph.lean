module
public import SteklovLean.Palomar.Paper1.BridgeV2.NormalizedExtensions
public import SteklovLean.IsometricOperatorGraphTransport
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalPhysicalInteractionMap ConformalHarmonicSelection ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (D : CorrectedModes order (analyticGeometry G)) (M₀ : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order)
  (horder : ∀ j, 1 ≤ order j)
include horder

theorem smoothGraph_eq_range : V2.smoothGraph G order (boundaryMeasure G) (publicNormalization G order D M₀) =
    Set.range (fun f : smoothBoundaryData (M := M) ↦
      (libraryL2Equiv G (libraryToL2 G f),
        libraryL2Equiv G (libraryToL2 G (librarySmoothAction G order D M₀ f)))) := by
  ext fg
  constructor
  · rintro ⟨u, hu, htrace, hd, hnormal⟩
    let uh : publicHarmonicSpace G order := ⟨u, (admissible_iff_publicHarmonicSpace G order u).mp hu⟩
    let f := boundaryTrace order (endRadii G) (endCharts G)
      (analyticGeometry G).metric uh
    have hext : V2.Extension G order (publicNormalization G order D M₀) f.val u := ⟨hu, fun _ ↦ rfl, hd⟩
    have hn := extension_normal_eq_smoothAction G order D M₀ horder f uh hext
    refine ⟨f, Prod.ext ?_ ?_⟩
    · apply Lp.ext
      filter_upwards [libraryL2Equiv_toL2 G f, htrace] with p hpf hpu
      exact hpf.trans hpu.symm
    · apply Lp.ext
      filter_upwards [libraryL2Equiv_toL2 G (librarySmoothAction G order D M₀ f), hnormal]
        with p hpf hpn
      have hnp := congrArg (fun f : smoothBoundaryData (M := M) ↦ f.val p) hn
      change ConformalSmoothNormalTrace.normalDerivative (nativeMetric G.metric) u p =
        (librarySmoothAction G order D M₀ f).val p at hnp
      exact hpf.trans (hnp.symm.trans ((hasNormal_iff_normalDerivative G u p _).mp hpn))
  · rintro ⟨f, rfl⟩
    obtain ⟨u, hu, _⟩ := unique_matrix_extension G order D M₀ horder f.val ((Palomar.Paper1.Bridge.smoothBoundary_iff f.val).mpr f.property)
    let uh : publicHarmonicSpace G order := ⟨u, (admissible_iff_publicHarmonicSpace G order u).mp hu.1⟩
    have hn := extension_normal_eq_smoothAction G order D M₀ horder f uh hu
    refine ⟨u, hu.1, ?_, hu.2.2, ?_⟩
    · filter_upwards [libraryL2Equiv_toL2 G f] with p hp
      exact hp.trans (hu.2.1 p).symm
    · filter_upwards [libraryL2Equiv_toL2 G (librarySmoothAction G order D M₀ f)] with p hp
      apply (hasNormal_iff_normalDerivative G u p _).mpr
      have hnp := congrArg (fun f : smoothBoundaryData (M := M) ↦ f.val p) hn
      exact hnp.trans hp.symm

theorem smoothGraph_eq_transport : V2.smoothGraph G order (boundaryMeasure G) (publicNormalization G order D M₀) =
    ((libraryL2Equiv G).toContinuousLinearEquiv.prodCongr (libraryL2Equiv G).toContinuousLinearEquiv) ''
      ((librarySmoothOperator G order D M₀).graph : Set (libraryHilbert G × libraryHilbert G)) := by
  rw [smoothGraph_eq_range G order D M₀ horder]
  unfold librarySmoothOperator ConformalPhysicalSpectralRealization.smoothOperator
  rw [IsometricOperatorGraphTransport.embedded_graph]
  ext fg
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(libraryToL2 G f, libraryToL2 G (librarySmoothAction G order D M₀ f)), ⟨f, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨f, rfl⟩, rfl⟩
    exact ⟨f, rfl⟩

end Palomar.Paper1.BridgeV2
