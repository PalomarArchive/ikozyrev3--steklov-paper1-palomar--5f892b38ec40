module

public import SteklovLean.Palomar.Paper1.Bridge.ClosedGraph
public import SteklovLean.Palomar.Paper1.Bridge.SpectralDictionary

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalBoundedAsymptoticSurjectivity ConformalPhysicalInteractionMap ConformalHarmonicSelection ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (D : CorrectedModes (fun _ : Unit ↦ 1) (punctureGeometry S P)) (M₀ : Coeff →ₗ[ℝ] Coeff)

  (hM : M₀.IsSymmetric)


theorem library_formBddBelow : ∃ C : ℝ, (libraryOperator S P D M₀ hM).FormBddBelow C := by
  exact ⟨_, ConformalPhysicalSpectralRealization.formBddBelow
    (fun _ : Unit ↦ P.chart) (fun _ ↦ P.radius) (punctureGeometry S P).standing
    (punctureGeometry S P).chart_smooth (punctureGeometry S P).chart_inverse_smooth
    (punctureGeometry S P).metric (punctureGeometry S P).factor (punctureGeometry S P).conformal
    (punctureGeometry S P).factor_smooth S.component_boundary (punctureGeometry S P).factor_pos
    (boundaryCompact (punctureGeometry S P)) D (libraryParameter M₀) (libraryParameter_symmetric M₀ hM)⟩

theorem boundaryOperator_spectral : Spectral (boundaryOperator S P D M₀ hM).S := by
  obtain ⟨C, hC⟩ := library_formBddBelow S P D M₀ hM
  have hCb : (boundaryOperator S P D M₀ hM).FormBddBelow C := by
    intro x
    change -C * ‖(x : BoundaryL2 (boundaryMeasure S))‖ ^ 2 ≤
      inner ℝ ((libraryL2Equiv S P) ((libraryOperator S P D M₀ hM).S
        ⟨(libraryL2Equiv S P).symm x, x.property⟩)) (x : BoundaryL2 (boundaryMeasure S))
    have hh := hC ⟨(libraryL2Equiv S P).symm x, x.property⟩
    have hi := (libraryL2Equiv S P).inner_map_map
      ((libraryOperator S P D M₀ hM).S ⟨(libraryL2Equiv S P).symm x, x.property⟩)
      ((libraryL2Equiv S P).symm x)
    simpa only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] using (hh.trans_eq hi.symm)
  have hlib : ¬ FiniteDimensional ℝ (libraryHilbert S P) := by
    obtain ⟨q, hq, hb⟩ := S.component_boundary (Classical.arbitrary M)
    exact ConformalBoundaryL2Infinite.not_finiteDimensional I
      (ContinuousLinearEquiv.refl ℝ Plane) identity_halfSpace_model.symm
      (FinitePunctureConformalHarmonicity.metricAtOne (punctureGeometry S P).metric)
      (boundaryCompact (punctureGeometry S P)) ⟨q, hb⟩
  apply spectral_of_steklov (boundaryOperator S P D M₀ hM) hCb
  intro hf
  letI := hf
  exact hlib (FiniteDimensional.of_injective (libraryL2Equiv S P).toLinearMap
    (libraryL2Equiv S P).injective)

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.boundaryOperator_spectral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.boundaryOperator_spectral
