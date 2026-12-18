module

public import SteklovLean.HigherCodimensionCoordinateBoundaryRelation
public import SteklovLean.ConformalPhysicalSymplecticForm

@[expose] public section

/-!
# Isotropy of higher-codimension coordinate data

The actual exterior free-boundary equation makes the antisymmetric physical
boundary flux of any two admissible ambient coordinates vanish.  The proved
global Green/cut-flux theorem then identifies this zero with the article's
asymptotic symplectic form.  Hence the literal space
`V = {q(ell_a) : a ∈ X}` is isotropic in every ambient dimension and at every
positive choice of end orders.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

open Bundle Filter InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace SteklovLean.HigherCodimensionCoordinateIsotropy

open ConformalArticleAsymptoticExtraction
open ConformalBoundaryMeasure
open ConformalBoundedAsymptoticSurjectivity
open ConformalPhysicalSymplecticForm
open ConformalSmoothNormalTrace
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity
open HigherCodimensionAdmissibleCoordinates
open HigherCodimensionCoordinateBoundaryRelation
open HigherCodimensionConformalCoordinateHarmonic
open HigherCodimensionImmersionChartConormal
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry
open FullChartAffineWeakJet

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

variable (F : C2Immersion n (M := M) (𝓡∂ 2))
  (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
  (G : Geometry p R)
  (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
  (hfree : ∀ q, q ∈ (𝓡∂ 2).boundary M →
    IntrinsicExteriorFreeBoundaryPointData F q)
  (hout : ∀ q (hq : q ∈ (𝓡∂ 2).boundary M),
    (hfree q hq).outwardConormal =
      conormal F
        (halfSpaceBasis (ContinuousLinearEquiv.refl ℝ Model2)) q q)

include hmetric hfree hout

/-- The asymptotic data of two actual admissible coordinate functions have
zero symplectic pairing. -/
theorem coordinateData_omega_eq_zero
    (horder : ∀ l, 1 ≤ order l)
    (a b : AdmissibleDirections F order G) :
    omega J order
      (asymptoticDataMap order G (coordinate F order G a))
      (asymptoticDataMap order G (coordinate F order G b)) = 0 := by
  let u := coordinate F order G a
  let v := coordinate F order G b
  have hflux := boundaryFlux_eq_neg_physicalSymplecticForm
    order G horder u v
  have hboundary : boundaryFlux G.metric (boundaryCompact G) u.1 v.1 = 0 := by
    unfold boundaryFlux
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mem_boundary (metricAtOne G.metric)
      (boundaryCompact G)] with q hq
    have hua := normalDerivativeRaw_linearCoordinate_eq_neg
      F G.metric hmetric hfree hout a.1 q hq
    have hvb := normalDerivativeRaw_linearCoordinate_eq_neg
      F G.metric hmetric hfree hout b.1 q hq
    change linearCoordinate F b.1 q *
        normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ Model2) G.metric
          (linearCoordinate F a.1) q -
      linearCoordinate F a.1 q *
        normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ Model2) G.metric
          (linearCoordinate F b.1) q = 0
    rw [hua, hvb]
    ring
  change boundaryFlux G.metric (boundaryCompact G) u.1 v.1 =
    -omega J order (asymptoticDataMap order G u)
      (asymptoticDataMap order G v) at hflux
  rw [hboundary] at hflux
  linarith

/-- The literal higher-codimension coordinate-data space `V` is isotropic. -/
theorem coordinateDataSpace_isotropic
    (horder : ∀ l, 1 ≤ order l) :
    IsIsotropic (omega J order) (CoordinateDataSpace F order G) := by
  rw [IsIsotropic]
  rintro _ ⟨a, rfl⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rintro _ ⟨b, rfl⟩
  exact coordinateData_omega_eq_zero F order G hmetric hfree hout horder b a

end SteklovLean.HigherCodimensionCoordinateIsotropy

/-! Axiom audit. -/

/-- info: 'SteklovLean.HigherCodimensionCoordinateIsotropy.coordinateData_omega_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateIsotropy.coordinateData_omega_eq_zero

/-- info: 'SteklovLean.HigherCodimensionCoordinateIsotropy.coordinateDataSpace_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateIsotropy.coordinateDataSpace_isotropic
