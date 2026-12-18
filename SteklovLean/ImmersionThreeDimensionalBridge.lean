module

public import SteklovLean.ImmersionMinimalCoordinates
public import SteklovLean.HigherCodimensionImmersionMinimalCoordinates

@[expose] public section

/-!
# The fixed three-dimensional immersion API is the `n = 3` API

The project contains an older API specialized to Euclidean three-space and
a generated higher-codimension API.  Their ambient types and definitions
coincide at `n = 3`; this file records that fact as a reusable interface.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionThreeDimensionalBridge

open ImmersionCoordinates ImmersionPullbackMetric
open HigherCodimensionImmersionCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- Regard a fixed three-dimensional immersion as a higher-codimension
immersion with `n = 3`. -/
def toHigher (F : ImmersionCoordinates.C2Immersion (M := M) I) :
    HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I where
  toFun := F.toFun
  isImmersion := F.isImmersion

/-- Forget the generic ambient-dimension wrapper at `n = 3`. -/
def toFixed
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I) :
    ImmersionCoordinates.C2Immersion (M := M) I where
  toFun := F.toFun
  isImmersion := F.isImmersion

@[simp] theorem toHigher_toFun
    (F : ImmersionCoordinates.C2Immersion (M := M) I) :
    (toHigher F).toFun = F.toFun := rfl

@[simp] theorem toFixed_toFun
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I) :
    (toFixed F).toFun = F.toFun := rfl

@[simp] theorem toFixed_toHigher
    (F : ImmersionCoordinates.C2Immersion (M := M) I) :
    toFixed (toHigher F) = F := by
  cases F
  rfl

@[simp] theorem toHigher_toFixed
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I) :
    toHigher (toFixed F) = F := by
  cases F
  rfl

@[simp] theorem immersionCoordinate_toHigher
    (F : ImmersionCoordinates.C2Immersion (M := M) I) (i : Fin 3) :
    HigherCodimensionImmersionCoordinates.C2Immersion.immersionCoordinate
        (toHigher F) i =
      ImmersionCoordinates.C2Immersion.immersionCoordinate F i :=
  rfl

@[simp] theorem immersionCoordinate_toFixed
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I)
    (i : Fin 3) :
    ImmersionCoordinates.C2Immersion.immersionCoordinate (toFixed F) i =
      HigherCodimensionImmersionCoordinates.C2Immersion.immersionCoordinate F i :=
  rfl

@[simp] theorem ambientDifferential_toHigher
    (F : ImmersionCoordinates.C2Immersion (M := M) I) (p : M) :
    HigherCodimensionImmersionInducedMetric.ambientDifferential (toHigher F) p =
      ImmersionInducedMetric.ambientDifferential F p :=
  rfl

@[simp] theorem ambientDifferential_toFixed
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I)
    (p : M) :
    ImmersionInducedMetric.ambientDifferential (toFixed F) p =
      HigherCodimensionImmersionInducedMetric.ambientDifferential F p :=
  rfl

@[simp] theorem pullbackInner_toHigher
    (F : ImmersionCoordinates.C2Immersion (M := M) I) :
    ImmersionPullbackMetric.pullbackInner F =
      HigherCodimensionImmersionPullbackMetric.pullbackInner (toHigher F) :=
  rfl

@[simp] theorem pullbackInner_toFixed
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I) :
    ImmersionPullbackMetric.pullbackInner (toFixed F) =
      HigherCodimensionImmersionPullbackMetric.pullbackInner F :=
  rfl

variable [IsManifold I 2 M] [IsManifold I 1 M]

@[simp] theorem pullbackMetric_toHigher
    (F : ImmersionCoordinates.C2Immersion (M := M) I) :
    ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric
        (toHigher F) :=
  rfl

@[simp] theorem pullbackMetric_toFixed
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I) :
    ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric (toFixed F) =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F :=
  rfl

theorem smoothPullbackMetric_toHigher
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    ImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric F hF =
      HigherCodimensionImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric
        (toHigher F) hF :=
  rfl

theorem smoothPullbackMetric_toFixed
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ,
      HigherCodimensionImmersionCoordinates.AmbientN 3) ∞ F.toFun) :
    ImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric (toFixed F) hF =
      HigherCodimensionImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric
        F hF :=
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [T2Space M] [IsManifold I ∞ M]

/-- The geometric mean-curvature definition in the fixed API is literally
the `n = 3` specialization of the higher-codimension definition. -/
theorem isMinimalImmersion_toHigher_iff
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (hE : Module.finrank ℝ E = 2) :
    ImmersionMinimalCoordinates.IsMinimalImmersion F hE ↔
      HigherCodimensionImmersionMinimalCoordinates.IsMinimalImmersion
        (toHigher F) hE :=
  Iff.rfl

theorem isMinimalImmersion_toFixed_iff
    (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I)
    (hE : Module.finrank ℝ E = 2) :
    ImmersionMinimalCoordinates.IsMinimalImmersion (toFixed F) hE ↔
      HigherCodimensionImmersionMinimalCoordinates.IsMinimalImmersion F hE :=
  Iff.rfl

end SteklovLean.ImmersionThreeDimensionalBridge

section AxiomCheck

open SteklovLean.ImmersionThreeDimensionalBridge

/-- info: 'SteklovLean.ImmersionThreeDimensionalBridge.pullbackMetric_toFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullbackMetric_toFixed

/-- info: 'SteklovLean.ImmersionThreeDimensionalBridge.isMinimalImmersion_toFixed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isMinimalImmersion_toFixed_iff

end AxiomCheck
