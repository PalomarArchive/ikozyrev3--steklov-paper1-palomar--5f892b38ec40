module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndGraphTransitionVolume
public import SteklovLean.RegularEndCoordinateGlobalAssembly

@[expose] public section

/-!
# Automatic global coordinate assembly from genuine regular graph ends

This module removes the last endpoint-shaped field from the finite-end coordinate assembly.
Each end is supplied as a genuine C2 immersed regular graph identification together with the
source asymptotic bounds.  The literal transport, induced metric, Riemannian area, first and
second derivative identities, weighted integrability, strong Sobolev representatives, and
minimal-coordinate Laplacian equations are all constructed.

The only extra positivity assumption concerns the compact core: the global weight used by the
literal end transport is the planar radius of the immersion, which is automatically positive on
every graph end but need not be positive on an arbitrary compact core.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.RegularEndCoordinateAutomaticAssembly

open SteklovLean
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionLeviCivita
open SteklovLean.ImmersionMinimalCoordinates
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.RegularEndCoordinateGlobalAssembly
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateHessianCompatibility
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndGraphTransitionVolume
open SteklovLean.RegularEndGraphTransportConstructor

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ GraphBase H)
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Source-shaped data for one genuine C2 regular graph end.  In contrast to
`LiteralRegularGraphEndDatum`, this structure has no transport field. -/
structure C2RegularGraphEndDatum (F : C2Immersion (M := M) I) where
  R : ℝ
  hR : 0 < R
  f : GraphBase → ℝ
  hf : ContDiff ℝ 2 f
  identification :
    C2SmoothImmersedRegularGraphEndIdentification hR f hf F
  a : ℝ
  b0 : ℝ
  C : ℝ × ℝ
  A0 : ℝ
  A2 : ℝ
  Cslope : ℝ
  hA0 : 0 ≤ A0
  hA2 : 0 ≤ A2
  hCslope : 0 ≤ Cslope
  residual_value : ∀ x : exteriorBase R,
    |cartesianRegularResidual f a b0 C x.1| ≤
      A0 / ‖(x : GraphBase)‖ ^ 2
  residual_hessian : ∀ x : exteriorBase R, ∀ m : Fin 2 → GraphBase,
    |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b0 C) x.1 m| ≤
      A2 * ‖m 0‖ * ‖m 1‖ / ‖(x : GraphBase)‖ ^ 4
  slope : ∀ p : exteriorCylinderDomain R,
    ‖fderiv ℝ f (exteriorBaseCylinderMap hR p : GraphBase)‖ ≤ Cslope

set_option linter.unusedSectionVars false in
/-- The planar radius of a C2 immersion is continuous. -/
theorem continuous_immersionPlanarRadius (F : C2Immersion (M := M) I) :
    Continuous (immersionPlanarRadius F) := by
  exact Real.continuous_sqrt.comp
    (((F.immersionCoordinate_contMDiff_two 0).continuous.pow 2).add
      ((F.immersionCoordinate_contMDiff_two 1).continuous.pow 2))

set_option linter.unusedSectionVars false in
/-- The planar immersion radius is strictly positive at every point of a genuine graph end. -/
theorem C2RegularGraphEndDatum.immersionPlanarRadius_pos_on_end
    {F : C2Immersion (M := M) I} (D : C2RegularGraphEndDatum I F)
    {p : M} (hp : p ∈ D.identification.toSmooth.toImmersed.endSet) :
    0 < immersionPlanarRadius F p := by
  let q : D.identification.toSmooth.toImmersed.endSet := ⟨p, hp⟩
  let x := (D.identification.toSmooth.toImmersed.chart I D.hf.continuous).symm q
  have hr := D.identification.toSmooth.toImmersed.immersionPlanarRadius_chart
    I D.hf.continuous x
  have hx : (D.identification.toSmooth.toImmersed.chart I D.hf.continuous x : M) = p := by
    simp [x, q]
  rw [hx] at hr
  rw [hr]
  exact Real.exp_pos _

set_option linter.style.haveILetI false in
/-- A genuine C2 graph-end identification constructs the exact datum consumed by the existing
global assembly.  No transport, metric, area, derivative, integrability, Sobolev, or Laplacian
field is accepted. -/
def C2RegularGraphEndDatum.toLiteralRegularGraphEndDatum
    {F : C2Immersion (M := M) I} (hE : Module.finrank ℝ GraphBase = 2)
    (D : C2RegularGraphEndDatum I F) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    LiteralRegularGraphEndDatum I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis (immersionPlanarRadius F)
      (inducedLeviConnection F) hE F := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  exact
    { R := D.R
      hR := D.hR
      f := D.f
      hf := D.hf
      a := D.a
      b0 := D.b0
      C := D.C
      A0 := D.A0
      A2 := D.A2
      Cslope := D.Cslope
      hA0 := D.hA0
      hA2 := D.hA2
      hCslope := D.hCslope
      residual_value := D.residual_value
      residual_hessian := D.residual_hessian
      slope := D.slope
      transport := fun i ↦
        SteklovLean.RegularEndGraphTransitionVolume.C2SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport
          I D.identification hE i }

set_option linter.style.haveILetI false in
/-- The automatically constructed transport remembers exactly the geometric end set and is
therefore independent of the chosen ambient coordinate. -/
theorem C2RegularGraphEndDatum.toLiteralRegularGraphEndDatum_transport_endSet
    {F : C2Immersion (M := M) I} (hE : Module.finrank ℝ GraphBase = 2)
    (D : C2RegularGraphEndDatum I F) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ((D.toLiteralRegularGraphEndDatum I hE).transport i).endSet =
      D.identification.toSmooth.toImmersed.endSet := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  rfl

set_option linter.style.haveILetI false in
/-- Paper-facing finite-end endpoint.  Genuine C2 graph-end identifications and their source
asymptotic estimates automatically produce the strong coordinate kernel package.  The compact
core/end cover is stated using the geometric end sets and is independent of the ambient
coordinate index.  Positivity of the planar radius is required only on the compact core and is
then proved globally from the cover. -/
noncomputable def coordinateKernelPackageOfFiniteC2RegularGraphEnds
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ GraphBase = 2)
    (hminimal : IsMinimalImmersion F hE)
    {δ : ℝ} {κ : Type*} [Fintype κ]
    (D : κ → C2RegularGraphEndDatum I F)
    {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ e : κ, (D e).identification.toSmooth.toImmersed.endSet = Set.univ)
    (hcorePos : ∀ p ∈ K, 0 < immersionPlanarRadius F p)
    (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    CoordinateKernelPackage I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis
      (rho := immersionPlanarRadius F) (δ := δ)
      (inducedLeviConnection F) hE (inducedLeviConnection_contMDiff_zero F) F := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  let DL : κ → LiteralRegularGraphEndDatum I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis (immersionPlanarRadius F)
      (inducedLeviConnection F) hE F :=
    fun e ↦ (D e).toLiteralRegularGraphEndDatum I hE
  have hrhop : ∀ p, 0 < immersionPlanarRadius F p := by
    intro p
    have hp : p ∈ K ∪ ⋃ e : κ, (D e).identification.toSmooth.toImmersed.endSet := by
      rw [hcover]
      exact Set.mem_univ p
    rcases hp with hpK | hpEnds
    · exact hcorePos p hpK
    · simp only [mem_iUnion] at hpEnds
      rcases hpEnds with ⟨e, hpe⟩
      exact (D e).immersionPlanarRadius_pos_on_end I hpe
  have hcoverL : ∀ i : Fin 3,
      K ∪ ⋃ e : κ, ((DL e).transport i).endSet = Set.univ := by
    intro i
    calc
      K ∪ ⋃ e : κ, ((DL e).transport i).endSet =
          K ∪ ⋃ e : κ, (D e).identification.toSmooth.toImmersed.endSet := by
        congr 1
      _ = Set.univ := hcover
  exact coordinateKernelPackageOfFiniteLiteralGraphEnds
    I (volume : Measure GraphBase) polarCoordinateOrthonormalBasis.toBasis
      F hE hminimal (continuous_immersionPlanarRadius I F) hrhop DL hK hcoverL hδ

end SteklovLean.RegularEndCoordinateAutomaticAssembly

section AxiomCheck

/-- info: 'SteklovLean.RegularEndCoordinateAutomaticAssembly.C2RegularGraphEndDatum.toLiteralRegularGraphEndDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateAutomaticAssembly.C2RegularGraphEndDatum.toLiteralRegularGraphEndDatum

/-- info: 'SteklovLean.RegularEndCoordinateAutomaticAssembly.coordinateKernelPackageOfFiniteC2RegularGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateAutomaticAssembly.coordinateKernelPackageOfFiniteC2RegularGraphEnds

end AxiomCheck
