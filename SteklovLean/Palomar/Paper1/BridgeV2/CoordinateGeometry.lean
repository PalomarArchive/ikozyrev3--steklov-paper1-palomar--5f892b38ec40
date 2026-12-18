module
public import SteklovLean.Palomar.Paper1.BridgeV2.CoordinateSpaces
public import SteklovLean.Palomar.Paper1.BridgeV2.KernelData
public import SteklovLean.HigherCodimensionCoordinateSpectral
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean HigherCodimensionCoordinateNormalization HigherCodimensionAdmissibleCoordinates
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L n : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ) (S : V2.Exterior G n)
  (horder : ∀ j, 1 ≤ order j)
include horder

theorem coordinateDataSpace_finrank : Module.finrank ℝ (coordinateDataSpace G order S) =
    V2.coordinateRank G order S := by
  rw [coordinateRank_eq]
  exact finrank_euclideanCoordinateDataSpace (surfaceC2Immersion S) order (analyticGeometry G)
    (nativeMetricOne_eq_pullback S)
    (fun q hq ↦ (surfaceExteriorFBMS S).boundaryPointData q hq)
    (fun _ _ ↦ rfl) G.component_boundary horder

theorem coordinateDataSpace_isotropic :
    IsIsotropic ConformalLagrangianDictionary.omega (coordinateDataSpace G order S) :=
  euclideanCoordinateDataSpace_isotropic (surfaceC2Immersion S) order (analyticGeometry G)
    (nativeMetricOne_eq_pullback S)
    (fun q hq ↦ (surfaceExteriorFBMS S).boundaryPointData q hq)
    (fun _ _ ↦ rfl) horder

theorem coordinateDataSpace_omega : ∀ x ∈ coordinateDataSpace G order S,
    ∀ y ∈ coordinateDataSpace G order S, V2.omega order x y = 0 := by
  intro x hx y hy
  exact (coordinateDataSpace_isotropic G order S horder) hy x hx

theorem nativeKernelData_carrier :
    (EuclideanKernelDataSpace order (analyticGeometry G) : Set _) = V2.kernelData G order := by
  rw [kernelData_eq_range]
  rfl

theorem coordinateDataSpace_kernel_inter :
    (coordinateDataSpace G order S : Set _) ∩ V2.kernelData G order = {0} := by
  have hd := euclideanCoordinateDataSpace_disjoint_kernelDataSpace
    (surfaceC2Immersion S) order (analyticGeometry G) (nativeMetricOne_eq_pullback S)
    (fun q hq ↦ (surfaceExteriorFBMS S).boundaryPointData q hq)
    (fun _ _ ↦ rfl) G.component_boundary horder
  rw [← nativeKernelData_carrier G order horder]
  ext q
  constructor
  · rintro ⟨hq,hk⟩
    exact Set.mem_singleton_iff.mpr ((Submodule.disjoint_def.mp hd) q hk hq)
  · rintro rfl
    exact ⟨(coordinateDataSpace G order S).zero_mem,
      (EuclideanKernelDataSpace order (analyticGeometry G)).zero_mem⟩

theorem coordinateRank_le_modes : V2.coordinateRank G order S ≤ V2.modeCount order := by
  have h := (coordinateDataSpace_isotropic G order S horder).two_mul_finrank_le
    (ConformalLagrangianDictionary.omega_isSymplectic (E := V2.Coefficients order))
  rw [coordinateDataSpace_finrank G order S horder] at h
  have he : Module.finrank ℝ (V2.Data order) = 2 * V2.modeCount order := by
    simp [V2.Data,V2.Coefficients,V2.Modes,V2.modeCount,Fintype.card_sigma,two_mul]
  change 2 * V2.coordinateRank G order S ≤ Module.finrank ℝ (V2.Data order) at h
  rw [he] at h
  omega

theorem coordinateRank_le_ambient : V2.coordinateRank G order S ≤ n := by
  rw [coordinateRank_eq]
  rw [← finrank_coordinateFunctionSpace]
  exact finrank_coordinateFunctionSpace_le_ambient _ _ _

theorem coordinateDataSpace_lagrangian_iff :
    V2.IsLagrangian order (coordinateDataSpace G order S) ↔
      V2.coordinateRank G order S = V2.modeCount order := by
  unfold V2.IsLagrangian
  rw [coordinateDataSpace_finrank G order S horder]
  exact and_iff_right (coordinateDataSpace_omega G order S horder)
end Palomar.Paper1.BridgeV2
