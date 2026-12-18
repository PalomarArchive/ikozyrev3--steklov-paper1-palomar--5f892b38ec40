module

public import SteklovLean.Palomar.Paper1.Bridge.Definitions
public import Mathlib.Geometry.Manifold.ImmersionDiff

/-! Initial B1 facts for the exact input carrier and its induced metric.
A split differential is established here; no local-normal-form immersion
or spectral conclusion is added as an assumption. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Manifold
open scoped Manifold ContDiff
namespace Palomar.Paper1.Bridge

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

/-- The actual immersion differential in the fixed model vector spaces. -/
def positionDifferential (p : M) : Plane →L[ℝ] Ambient :=
  mfderiv I 𝓘(ℝ, Ambient) S.position p

theorem positionDifferential_injective (p : M) :
    Function.Injective (positionDifferential S p) :=
  S.immersion p

/-- Finite ambient dimension upgrades injectivity to a continuous splitting. -/
theorem differential_hasLeftInverse (p : M) :
    (positionDifferential S p).HasLeftInverse :=
  ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (positionDifferential_injective S p)

theorem isDiffImmersionAt_position (p : M) :
    IsDiffImmersionAt I 𝓘(ℝ, Ambient) S.position p :=
  IsDiffImmersionAt.of_injective_of_finiteDimensional (S.immersion p)

/-- The induced metric is the pullback of the physical ambient inner product. -/
def inducedInner (p : M) (v w : Plane) : ℝ :=
  inner ℝ (positionDifferential S p v) (positionDifferential S p w)

theorem inducedInner_pos (p : M) (v : Plane) (hv : v ≠ 0) :
    0 < inducedInner S p v v := by
  apply real_inner_self_pos.mpr
  intro h
  apply hv
  apply positionDifferential_injective S p
  simpa only [map_zero] using h

/-- The outward tangent lift is uniquely determined by the original immersion. -/
theorem existsUnique_outward_lift (p : Boundary (M := M)) :
    ∃! v : Plane, positionDifferential S p v = -S.position p := by
  obtain ⟨v, hv⟩ := S.free_boundary p p.property
  exact ⟨v, hv, fun w hw ↦ positionDifferential_injective S p (hw.trans hv.symm)⟩

theorem inducedInner_outward_unit (p : Boundary (M := M)) (v : Plane)
    (hv : positionDifferential S p v = -S.position p) :
    inducedInner S p v v = 1 := by
  have hnorm : ‖S.position p‖ = 1 := (S.boundary_eq p).mp p.property
  simp [inducedInner, hv, hnorm]

end Palomar.Paper1.Bridge
