module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

@[expose] public section

/-!
# Boundary-valid approximation of the differentiated geometric source

The retained child source has a weak first derivative only on the strict
physical core.  Its one-sided representative, however, is globally `L²` on
the closed upper half-plane.  A cutoff may therefore cross the seam as long
as its strict-upper support stays in the core.  This file packages precisely
that relative localization for the boundary energy bootstrap.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter
open scoped ContDiff Manifold ENNReal

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport HalfSpaceWeakFirstApprox
open FullChartAffineWeakJet AffineHaarWeakTransport

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- A seam-crossing cutoff of the genuine physical child source admits the
first-order smooth approximation required by the boundary energy argument.
Only the strict-upper part of its support is required to lie in the retained
equation core. -/
def RootData.reflectedChildBoundaryLocalizedSourceApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hηcore : tsupport η ∩ openUpperHalfPlane ⊆ data.core) :
    HalfSpaceWeakFirstApprox.Approx
      (fun x ↦ η x *
        RootData.reflectedChildSource e c z data k (pairToArrow.symm x))
      (fun direction x ↦ η x *
          RootData.reflectedChildSourceDerivative e c z data k direction x +
        RootData.reflectedChildSource e c z data k (pairToArrow.symm x) *
          fderiv ℝ η x (coordinateAxis direction)) := by
  let S : CoordinatePlane → ℝ :=
    RootData.reflectedChildSource e c z data k ∘ pairToArrow.symm
  let DS : Fin 2 → CoordinatePlane → ℝ :=
    RootData.reflectedChildSourceDerivative e c z data k
  have hS : MemLp S 2 (volume.restrict upperHalfPlane) := by
    exact ((RootData.reflectedChildSource_memLp e c z data k).comp_measurePreserving
      (volume_preserving_finTwoArrow ℝ)).restrict upperHalfPlane
  have hηtop : MemLp η (⊤ : ℝ≥0∞) (volume.restrict upperHalfPlane) :=
    (hη.continuous.memLp_top_of_hasCompactSupport hηc volume).restrict
      upperHalfPlane
  have hvalue : MemLp (fun x ↦ η x * S x) 2 (volume.restrict upperHalfPlane) :=
    hηtop.fun_mul hS
  have hD (direction : Fin 2) : MemLp (DS direction) 2
      (volume.restrict upperHalfPlane) :=
    RootData.reflectedChildSourceDerivative_memLp e c z data k direction
  have hηDtop (direction : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ η x (coordinateAxis direction)) (⊤ : ℝ≥0∞)
      (volume.restrict upperHalfPlane) := by
    exact ((EuclideanClosable.contDiff_fderiv_apply hη
      (coordinateAxis direction)).continuous.memLp_top_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hηc
          (coordinateAxis direction)) volume).restrict upperHalfPlane
  have hfirst (direction : Fin 2) : MemLp
      (fun x ↦ η x * DS direction x +
        S x * fderiv ℝ η x (coordinateAxis direction)) 2
      (volume.restrict upperHalfPlane) := by
    exact (hηtop.fun_mul (hD direction)).add (hS.fun_mul (hηDtop direction))
  exact HalfSpaceWeakFirstApprox.ofRelativeUpperCutoff
    (RootData.reflectedChildSource_weak_physical e c z data k)
    η hη hηc hηcore hvalue hfirst

/-- The complete seam-crossing source package consumed by the boundary
energy step: one common cutoff supplies the support geometry, the smooth
first-order load approximation, and the exact weak child equation. -/
structure RootData.BoundarySourcePackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) where
  η : CoordinatePlane → ℝ
  U : Set CoordinatePlane
  D : ℝ
  η_smooth : ContDiff ℝ ∞ η
  η_compact : HasCompactSupport η
  support_carrier : tsupport η ⊆ data.coreCarrier
  support_core : tsupport η ∩ openUpperHalfPlane ⊆ data.core
  U_open : IsOpen U
  center_mem : T z ∈ U
  U_carrier : U ⊆ data.coreCarrier
  U_core : U ∩ openUpperHalfPlane ⊆ data.core
  η_one : ∀ x ∈ U, η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)
  η_range : ∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ η x ^ 2 ≤ 1
  D_pos : 0 < D
  derivative_bound : ∀ x,
    (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D
  sourceApprox : HalfSpaceWeakFirstApprox.Approx
    (fun x ↦ η x *
      RootData.reflectedChildSource e c z data k (pairToArrow.symm x))
    (fun direction x ↦ η x *
        RootData.reflectedChildSourceDerivative e c z data k direction x +
      RootData.reflectedChildSource e c z data k (pairToArrow.symm x) *
        fderiv ℝ η x (coordinateAxis direction))
  equation : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
    HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
    tsupport φ ∩ upperHalfPlane ⊆ U →
    (∫ x, ∑ i, ∑ j,
      RiemannianCenteredSmoothFluxCoefficients.coefficient
          e c z data.coefficientCutoff i j x *
        (transportedState
          (RootData.reflectedChildState e c z data k)).gradient j x *
        fderiv ℝ φ x (coordinateAxis i)
      ∂(volume.restrict upperHalfPlane)) =
      ∫ x, η x *
        RootData.reflectedChildSource e c z data k (pairToArrow.symm x) *
          φ x ∂(volume.restrict upperHalfPlane)

theorem RootData.exists_boundarySourcePackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h))
    (k : Fin 2) : Nonempty (RootData.BoundarySourcePackage e c z data k) := by
  obtain ⟨η, U, D, hη, hηc, hsupportCarrier, hsupportCore, hU,
    hcenter, hUcarrier, hUcore, hηone, hηrange, hD, hderiv⟩ :=
    RootData.exists_boundaryEnergyCutoff e c z data
  refine ⟨
    { η := η
      U := U
      D := D
      η_smooth := hη
      η_compact := hηc
      support_carrier := hsupportCarrier
      support_core := hsupportCore
      U_open := hU
      center_mem := hcenter
      U_carrier := hUcarrier
      U_core := hUcore
      η_one := hηone
      η_range := hηrange
      D_pos := hD
      derivative_bound := hderiv
      sourceApprox := RootData.reflectedChildBoundaryLocalizedSourceApprox
        e c z data k η hη hηc hsupportCore
      equation := ?_ }⟩
  exact RootData.reflectedChildZeroBoundaryEquation e c z data k η hη hηc
    hU hUcore (fun x hx ↦ hηone x hx.1)

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildBoundaryLocalizedSourceApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.reflectedChildBoundaryLocalizedSourceApprox

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_boundarySourcePackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_boundarySourcePackage

end AxiomCheck
