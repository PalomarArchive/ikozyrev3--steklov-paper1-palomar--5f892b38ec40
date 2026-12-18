module

public import SteklovLean.Palomar.Paper1.Bridge.NormalizationParameters

@[expose] public section

/-! Named existing physical operators and exact measure-equality transport for their carrier. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalPhysicalInteractionMap ConformalBoundedAsymptoticSurjectivity
open FinitePunctureConformalHarmonicity
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

abbrev libraryMeasure := ConformalBoundaryMeasure.measure (metricAtOne (punctureGeometry S P).metric)
  (boundaryCompact (punctureGeometry S P))

abbrev libraryHilbert := Lp ℝ 2 (libraryMeasure S P)

theorem libraryMeasure_eq : libraryMeasure S P = physicalMeasure S := by
  unfold libraryMeasure
  rw [punctureGeometry_metric]
  rfl

def lpMeasureEquiv {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : μ = ν) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℝ _

@[simp] theorem lpMeasureEquiv_coe {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) (f : Lp ℝ 2 μ) (a : α) : lpMeasureEquiv h f a = f a := by
  subst ν
  rfl

variable [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

def libraryL2Equiv : libraryHilbert S P ≃ₗᵢ[ℝ] Lp ℝ 2 (boundaryMeasure S) :=
  (lpMeasureEquiv (libraryMeasure_eq S P)).trans (boundaryL2Equiv S)

abbrev libraryToL2 := ConformalSmoothBoundaryL2.toL2
  (metricAtOne (punctureGeometry S P).metric) (boundaryCompact (punctureGeometry S P))

theorem libraryToL2_eq (f : ConformalSmoothBoundaryData.smoothBoundaryData (M := M)) :
    lpMeasureEquiv (libraryMeasure_eq S P) (libraryToL2 S P f) =
      ConformalSmoothBoundaryL2.toL2 (surfaceMetricOne S) S.boundary_compact f := by
  apply Lp.ext
  have hlib : libraryToL2 S P f =ᵐ[physicalMeasure S]
      ConformalSmoothBoundaryData.zeroExtension f.val := by
    rw [← libraryMeasure_eq S P]
    exact ConformalSmoothBoundaryL2.toL2_ae _ _ f
  filter_upwards [hlib, ConformalSmoothBoundaryL2.toL2_ae (surfaceMetricOne S) S.boundary_compact f]
    with q hq hq'
  exact (lpMeasureEquiv_coe _ _ _).trans (hq.trans hq'.symm)

theorem libraryL2Equiv_toL2 (f : ConformalSmoothBoundaryData.smoothBoundaryData (M := M)) :
    libraryL2Equiv S P (libraryToL2 S P f) =ᵐ[boundaryMeasure S] f.val := by
  change boundaryL2Equiv S (lpMeasureEquiv (libraryMeasure_eq S P) (libraryToL2 S P f)) =ᵐ[_] _
  rw [libraryToL2_eq]
  exact boundaryL2Equiv_toL2 S f

variable (D : CorrectedModes (fun _ : Unit ↦ 1) (punctureGeometry S P))
  (M₀ : Coeff →ₗ[ℝ] Coeff)

abbrev librarySmoothAction := ConformalPhysicalSpectralRealization.smoothAction
  (fun _ : Unit ↦ P.chart) (fun _ ↦ P.radius) (punctureGeometry S P).standing
  (punctureGeometry S P).chart_smooth (punctureGeometry S P).chart_inverse_smooth
  (punctureGeometry S P).metric (punctureGeometry S P).factor (punctureGeometry S P).conformal
  (punctureGeometry S P).factor_smooth S.component_boundary (punctureGeometry S P).factor_pos
  (boundaryCompact (punctureGeometry S P)) D (libraryParameter M₀)

abbrev librarySmoothOperator := ConformalPhysicalSpectralRealization.smoothOperator
  (fun _ : Unit ↦ P.chart) (fun _ ↦ P.radius) (punctureGeometry S P).standing
  (punctureGeometry S P).chart_smooth (punctureGeometry S P).chart_inverse_smooth
  (punctureGeometry S P).metric (punctureGeometry S P).factor (punctureGeometry S P).conformal
  (punctureGeometry S P).factor_smooth S.component_boundary (punctureGeometry S P).factor_pos
  (boundaryCompact (punctureGeometry S P)) D (libraryParameter M₀)

abbrev libraryOperator (hM : M₀.IsSymmetric) := ConformalPhysicalSpectralRealization.operator
  (fun _ : Unit ↦ P.chart) (fun _ ↦ P.radius) (punctureGeometry S P).standing
  (punctureGeometry S P).chart_smooth (punctureGeometry S P).chart_inverse_smooth
  (punctureGeometry S P).metric (punctureGeometry S P).factor (punctureGeometry S P).conformal
  (punctureGeometry S P).factor_smooth S.component_boundary (punctureGeometry S P).factor_pos
  (boundaryCompact (punctureGeometry S P)) D (libraryParameter M₀) (libraryParameter_symmetric M₀ hM)

end Palomar.Paper1.Bridge
