module

public import SteklovLean.Palomar.Paper1.Bridge.IntrinsicLaplacian
public import SteklovLean.HigherCodimensionIntrinsicMinimality

@[expose] public section

/-! B1.3: geometric minimality follows from the literal harmonic coordinates. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

theorem surface_isMinimal (hE : Module.finrank ℝ Plane = 2) :
    HigherCodimensionImmersionMinimalCoordinates.IsMinimalImmersion
      (surfaceC2Immersion S) hE := by
  intro p
  apply (HigherCodimensionIntrinsicMinimality.pointwiseMinimalAt_iff_coordinates_harmonic
    (surfaceC2Immersion S) hE p).mpr
  intro i
  exact ((harmonic_iff_intrinsic S (fun q ↦ S.position q i)).mp (S.minimal i)).2 p

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.surface_isMinimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.surface_isMinimal

/-- info: 'Palomar.Paper1.Bridge.harmonic_iff_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.harmonic_iff_intrinsic
