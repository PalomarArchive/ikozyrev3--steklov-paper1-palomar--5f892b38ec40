module

public import SteklovLean.FraserSargentCoordinateDataRank
public import SteklovLean.HigherCodimensionStandardExteriorFBMSSpectral

@[expose] public section

/-! # Constructed physical coordinate-compatible Fraser–Sargent realizations -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Topology
namespace SteklovLean.FraserSargentPhysicalRealizations
open FraserSargentStandingGeometry FraserSargentProperEmbedding FraserSargentLocalThickening
open FraserSargentParametrization FraserSargentHarmonicCoordinates
open ConformalArticleAsymptoticExtraction ConformalArticleHarmonicStructure
open ConformalVariableOrderAsymptoticData HigherCodimensionCoordinateNormalization
open ConformalPhysicalLagrangianNormalization ConformalPhysicalInteractionMap

variable (k l N : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀)
local notation "G" => geometry k l s T t₀ hk hl hs hT
local notation "p" => (fun _ : Unit => FraserSargentEndChart.chart T t₀ hT)
local notation "R" => (fun _ : Unit => Real.exp (-t₀))
local notation "order" => (fun _ : Unit => N)
set_option quotPrecheck false in
local notation "H" => Lp ℝ 2 (ConformalBoundaryMeasure.measure
  (FinitePunctureConformalHarmonicity.metricAtOne (G).metric)
  (FraserSargentPhysicalBoundaryL2.isCompact_boundary T))

/-- Corrected physical modes are constructed from the actual Geometry;
no mode family, Poisson solution or DtN is supplied. -/
theorem correctedModes_nonempty : Nonempty (CorrectedModes order G) :=
  ConformalArticleCorrectedModes.exists_correctedModes order p R (G).standing
    (G).chart_smooth (G).chart_inverse_smooth
    (FraserSargentImmersionBoundaryGeometry.boundary_on_component T)
    (G).metric (G).factor (G).conformal (G).factor_smooth (G).factor_pos


def realization (D : CorrectedModes order G)
    (A : EuclideanCoefficients Unit order →ₗ[ℝ] EuclideanCoefficients Unit order)
    (hA : A.IsSymmetric) : PMapSpectral.SteklovOperator H :=
  ConformalPhysicalSpectralRealization.operator p R (G).standing
    (G).chart_smooth (G).chart_inverse_smooth (G).metric (G).factor (G).conformal (G).factor_smooth
    (FraserSargentImmersionBoundaryGeometry.boundary_on_component T) (G).factor_pos
    (FraserSargentPhysicalBoundaryL2.isCompact_boundary T) D A hA


theorem realization_selfAdjoint (D : CorrectedModes order G)
    (A : EuclideanCoefficients Unit order →ₗ[ℝ] EuclideanCoefficients Unit order)
    (hA : A.IsSymmetric) :
    IsSelfAdjoint (realization k l N s T t₀ hk hl hs hT D A hA).S :=
  (realization k l N s T t₀ hk hl hs hT D A hA).isSelfAdjoint

theorem realization_compact_resolvent (D : CorrectedModes order G)
    (A : EuclideanCoefficients Unit order →ₗ[ℝ] EuclideanCoefficients Unit order)
    (hA : A.IsSymmetric) :
    IsCompactOperator ((realization k l N s T t₀ hk hl hs hT D A hA).R :
      H → H) := (realization k l N s T t₀ hk hl hs hT D A hA).R_compact


set_option linter.defProp false in
/-- A common genuine H1 presentation works for the whole physical matrix
family and the actual smooth operators have exactly these closures. -/
def constructedPhysicalFamily :=
  ConformalPhysicalSpectralRealization.exists_geometric_family p R (G).standing
    (G).chart_smooth (G).chart_inverse_smooth (G).metric (G).factor (G).conformal (G).factor_smooth
    (FraserSargentImmersionBoundaryGeometry.boundary_on_component T) (G).factor_pos
    (FraserSargentPhysicalBoundaryL2.isCompact_boundary T) order

set_option linter.defProp false in
/-- Exact H1 domain for any constructed mode choice, including the one
chosen by coordinate compatibility. -/
def constructedH1Presentation (D : CorrectedModes order G) :=
  ConformalPhysicalSpectralRealization.exists_h1_presentation p R (G).standing
    (G).chart_smooth (G).chart_inverse_smooth (G).metric (G).factor (G).conformal (G).factor_smooth
    (FraserSargentImmersionBoundaryGeometry.boundary_on_component T) (G).factor_pos
    (FraserSargentPhysicalBoundaryL2.isCompact_boundary T) D

set_option linter.defProp false in
/-- The full real spectral basis, with exact eigenspace multiplicities,
is inherited on the actual metric boundary L2. -/
def constructedSpectralDecomposition (D : CorrectedModes order G)
    (A : EuclideanCoefficients Unit order →ₗ[ℝ] EuclideanCoefficients Unit order)
    (hA : A.IsSymmetric) :=
  ConformalPhysicalSpectralRealization.exists_spectral_decomposition p R (G).standing
    (G).chart_smooth (G).chart_inverse_smooth (G).metric (G).factor (G).conformal (G).factor_smooth
    (FraserSargentImmersionBoundaryGeometry.boundary_on_component T) (G).factor_pos
    (FraserSargentPhysicalBoundaryL2.isCompact_boundary T) D A hA

end SteklovLean.FraserSargentPhysicalRealizations

/-- info: 'SteklovLean.FraserSargentPhysicalRealizations.correctedModes_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalRealizations.correctedModes_nonempty

/-- info: 'SteklovLean.FraserSargentPhysicalRealizations.realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalRealizations.realization

/-- info: 'SteklovLean.FraserSargentPhysicalRealizations.realization_selfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalRealizations.realization_selfAdjoint

/-- info: 'SteklovLean.FraserSargentPhysicalRealizations.realization_compact_resolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalRealizations.realization_compact_resolvent

/-- info: 'SteklovLean.FraserSargentPhysicalRealizations.constructedPhysicalFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalRealizations.constructedPhysicalFamily

/-- info: 'SteklovLean.FraserSargentPhysicalRealizations.constructedH1Presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalRealizations.constructedH1Presentation

/-- info: 'SteklovLean.FraserSargentPhysicalRealizations.constructedSpectralDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalRealizations.constructedSpectralDecomposition
