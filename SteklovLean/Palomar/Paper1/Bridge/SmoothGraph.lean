module

public import SteklovLean.Palomar.Paper1.Bridge.NormalizedExtensions
public import SteklovLean.IsometricOperatorGraphTransport

@[expose] public section

/-! B6.19: the literal smooth graph is precisely the parametrized physical smooth graph. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalPhysicalInteractionMap ConformalHarmonicSelection ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (D : CorrectedModes (fun _ : Unit ↦ 1) (punctureGeometry S P)) (M₀ : Coeff →ₗ[ℝ] Coeff)

theorem smoothGraph_eq_range : smoothGraph S P (boundaryMeasure S) (publicNormalization S P D M₀) =
    Set.range (fun f : smoothBoundaryData (M := M) ↦
      (libraryL2Equiv S P (libraryToL2 S P f),
        libraryL2Equiv S P (libraryToL2 S P (librarySmoothAction S P D M₀ f)))) := by
  ext fg
  constructor
  · rintro ⟨u, hu, htrace, hd, hnormal⟩
    let uh : publicHarmonicSpace S P := ⟨u, (admissible_iff_publicHarmonicSpace S P u).mp hu⟩
    let f := boundaryTrace (fun _ : Unit ↦ 1) (fun _ ↦ P.radius) (fun _ ↦ P.chart)
      (punctureGeometry S P).metric uh
    have hext : Extension S P (publicNormalization S P D M₀) f.val u := ⟨hu, fun _ ↦ rfl, hd⟩
    have hn := extension_normal_eq_smoothAction S P D M₀ f uh hext
    refine ⟨f, Prod.ext ?_ ?_⟩
    · apply Lp.ext
      filter_upwards [libraryL2Equiv_toL2 S P f, htrace] with p hpf hpu
      exact hpf.trans hpu.symm
    · apply Lp.ext
      filter_upwards [libraryL2Equiv_toL2 S P (librarySmoothAction S P D M₀ f), hnormal]
        with p hpf hpn
      have hnp := congrArg (fun f : smoothBoundaryData (M := M) ↦ f.val p) hn
      change ConformalSmoothNormalTrace.normalDerivative (surfaceMetric S) u p =
        (librarySmoothAction S P D M₀ f).val p at hnp
      exact hpf.trans (hnp.symm.trans ((hasNormal_iff_normalDerivative S u p _).mp hpn))
  · rintro ⟨f, rfl⟩
    obtain ⟨u, hu, _⟩ := unique_normalized_extension S P D M₀ f.val ((smoothBoundary_iff f.val).mpr f.property)
    let uh : publicHarmonicSpace S P := ⟨u, (admissible_iff_publicHarmonicSpace S P u).mp hu.1⟩
    have hn := extension_normal_eq_smoothAction S P D M₀ f uh hu
    refine ⟨u, hu.1, ?_, hu.2.2, ?_⟩
    · filter_upwards [libraryL2Equiv_toL2 S P f] with p hp
      exact hp.trans (hu.2.1 p).symm
    · filter_upwards [libraryL2Equiv_toL2 S P (librarySmoothAction S P D M₀ f)] with p hp
      apply (hasNormal_iff_normalDerivative S u p _).mpr
      have hnp := congrArg (fun f : smoothBoundaryData (M := M) ↦ f.val p) hn
      exact hnp.trans hp.symm

theorem smoothGraph_eq_transport : smoothGraph S P (boundaryMeasure S) (publicNormalization S P D M₀) =
    ((libraryL2Equiv S P).toContinuousLinearEquiv.prodCongr (libraryL2Equiv S P).toContinuousLinearEquiv) ''
      ((librarySmoothOperator S P D M₀).graph : Set (libraryHilbert S P × libraryHilbert S P)) := by
  rw [smoothGraph_eq_range]
  unfold librarySmoothOperator ConformalPhysicalSpectralRealization.smoothOperator
  rw [IsometricOperatorGraphTransport.embedded_graph]
  ext fg
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(libraryToL2 S P f, libraryToL2 S P (librarySmoothAction S P D M₀ f)), ⟨f, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨f, rfl⟩, rfl⟩
    exact ⟨f, rfl⟩

end Palomar.Paper1.Bridge
