module
public import SteklovLean.Palomar.Paper1.BridgeV2.ClosedGraph
public import SteklovLean.Palomar.Paper1.Bridge.SpectralDictionary
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open Palomar.Paper1.Bridge (conjugateSteklov conjugatePartial conjugatePartial_graph spectral_of_steklov identity_halfSpace_model)
open SteklovLean ConformalBoundedAsymptoticSurjectivity ConformalPhysicalInteractionMap ConformalHarmonicSelection ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (D : CorrectedModes order (analyticGeometry G)) (M₀ : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order)

  (hM : M₀.IsSymmetric)


theorem library_formBddBelow : ∃ C : ℝ, (libraryOperator G order D M₀ hM).FormBddBelow C := by
  exact ⟨_, ConformalPhysicalSpectralRealization.formBddBelow
    (endCharts G) (endRadii G) (analyticGeometry G).standing
    (analyticGeometry G).chart_smooth (analyticGeometry G).chart_inverse_smooth
    (analyticGeometry G).metric (analyticGeometry G).factor (analyticGeometry G).conformal
    (analyticGeometry G).factor_smooth G.component_boundary (analyticGeometry G).factor_pos
    (boundaryCompact (analyticGeometry G)) D M₀ hM⟩

theorem boundaryOperator_spectral : Spectral (boundaryOperator G order D M₀ hM).S := by
  obtain ⟨C, hC⟩ := library_formBddBelow G order D M₀ hM
  have hCb : (boundaryOperator G order D M₀ hM).FormBddBelow C := by
    intro x
    change -C * ‖(x : BoundaryL2 (boundaryMeasure G))‖ ^ 2 ≤
      inner ℝ ((libraryL2Equiv G) ((libraryOperator G order D M₀ hM).S
        ⟨(libraryL2Equiv G).symm x, x.property⟩)) (x : BoundaryL2 (boundaryMeasure G))
    have hh := hC ⟨(libraryL2Equiv G).symm x, x.property⟩
    have hi := (libraryL2Equiv G).inner_map_map
      ((libraryOperator G order D M₀ hM).S ⟨(libraryL2Equiv G).symm x, x.property⟩)
      ((libraryL2Equiv G).symm x)
    simpa only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] using (hh.trans_eq hi.symm)
  have hlib : ¬ FiniteDimensional ℝ (libraryHilbert G) := by
    obtain ⟨q, hq, hb⟩ := G.component_boundary (Classical.arbitrary M)
    exact ConformalBoundaryL2Infinite.not_finiteDimensional I
      (ContinuousLinearEquiv.refl ℝ Plane) identity_halfSpace_model.symm
      (FinitePunctureConformalHarmonicity.metricAtOne (analyticGeometry G).metric)
      (boundaryCompact (analyticGeometry G)) ⟨q, hb⟩
  apply spectral_of_steklov (boundaryOperator G order D M₀ hM) hCb
  intro hf
  letI := hf
  exact hlib (FiniteDimensional.of_injective (libraryL2Equiv G).toLinearMap
    (libraryL2Equiv G).injective)

end Palomar.Paper1.BridgeV2

