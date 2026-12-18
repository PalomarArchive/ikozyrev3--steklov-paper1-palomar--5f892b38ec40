module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import SteklovLean.ExteriorGraphEndIdentificationWitness
public import SteklovLean.RegularEndCoordinateAutomaticAssembly

@[expose] public section

/-!
# The concrete literal graph-end transport and datum of the exterior-graph immersion

The previous waves built, in full generality, the two residual geometric identities that a
`C2SmoothImmersedRegularGraphEndIdentification` needs in order to produce a
`LiteralGraphEndTransport`:

* the **area-measure identity** — the intrinsic Riemannian area measure of the end pushes forward,
  under the end chart, to the explicit log-polar geometric area measure
  `positiveLiteralGraphGeometricAreaMeasure` (proved through the canonical transition atlas in
  `RegularEndGraphTransitionVolume.riemannianMeasure_restrict_eq_map_geometricArea`);
* the **Hessian-norm identity** — the intrinsic Hilbert–Schmidt norm of the coordinate Hessian for
  the induced Levi–Civita connection equals the explicit Euclidean graph Hessian norm
  `exteriorCoordinateHessianNorm` (proved in
  `RegularEndCoordinateHessianCompatibility.…hessianHilbertSchmidtNorm_coordinate_eq_exterior`).

Both are assembled, with **no** area, metric, Jacobian, or Hessian equality accepted as a premise,
into `C2SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport`.

This file discharges the remaining obligation named by the audits: it *instantiates* that machinery
for the **concrete, non-degenerate exterior-graph `C2Immersion`** built in
`ExteriorGraphImmersionWitness` / `ExteriorGraphEndIdentificationWitness`.  Before this file the two
identities existed only as general theorems about an abstract immersed end; nothing exhibited a
genuine immersion for which a `LiteralGraphEndTransport` (and hence a `LiteralRegularGraphEndDatum`)
is actually inhabited.

## What is proved here

* `exteriorGraphLiteralGraphEndTransport` — for **every** `C²` height `f` on the exterior of a disc
  and every ambient coordinate `i`, the concrete `LiteralGraphEndTransport` of the exterior-graph
  immersion `exteriorGraphC2Immersion hf`.  Its fields `riemannianMeasure_restrict` and
  `hessian_pullback` are exactly the two geometric identities, now witnessed for a genuine
  immersion.
* `exteriorGraphFlatC2RegularGraphEndDatum` / `exteriorGraphFlatLiteralRegularGraphEndDatum` — the
  concrete `LiteralRegularGraphEndDatum` for the **flat** exterior plane `f = 0`.  The flat plane is
  a genuine non-degenerate immersion (rank-two differential everywhere, nonempty open end); the
  regular-end residual is identically zero, so the source asymptotic bounds hold with the honest
  constants `A0 = A2 = Cslope = 0` — not an endpoint-shaped or vacuous premise.
* `nonempty_exteriorGraphLiteralRegularGraphEndDatum` — packaged non-vacuity.

## What is *not* done here

`EnrichedCoordinateSemanticTriple` is **not** inhabited.  It additionally requires a
`CoordinateSemanticInvariantWeakW22Package` (a weak-`W²·²` D1/D2 semantic package) for all three
coordinates, together with an atlas cover and corrected-Hessian measurability; the codebase provides
consumers of that structure but no constructor building one, so its inhabitation is a genuinely
larger obligation that is left open.  Nothing here promotes any ledger row.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.ExteriorGraphLiteralEndWitness

open SteklovLean
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionLeviCivita
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.RegularEndCoordinateGlobalAssembly
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.RegularEndCoordinateHessianCompatibility
open SteklovLean.RegularEndCoordinateAutomaticAssembly
open SteklovLean.RegularEndGraphTransitionVolume
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.ExteriorGraphImmersionWitness
open SteklovLean.ExteriorGraphEndIdentificationWitness

set_option linter.style.haveILetI false

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

/-- `Module.finrank ℝ` of the exterior graph base is `2`. -/
theorem finrank_graphBase : Module.finrank ℝ GraphBase = 2 :=
  finrank_cartesianGraphSource

/-! ### The two geometric identities, witnessed for the concrete immersion -/

/-- **The concrete literal graph-end transport of the exterior-graph immersion.**  For every `C²`
height `f` over the exterior of a disc of radius `R > 0` and every ambient coordinate `i`, the
genuine `C2SmoothImmersedRegularGraphEndIdentification` supplied by `exteriorGraphC2SmoothEnd`
produces a full `LiteralGraphEndTransport`.  Its `riemannianMeasure_restrict` field is the
area-measure identity and its `hessian_pullback` field is the Hessian-norm identity, both witnessed
for a genuine non-degenerate immersion. -/
def exteriorGraphLiteralGraphEndTransport {R : ℝ} (hR : 0 < R)
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    let F := exteriorGraphC2Immersion (R := R) hf
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    LiteralGraphEndTransport positiveExteriorGraphModel (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis hR f (immersionPlanarRadius F)
        (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ))
        (fun p ↦ ((Pointwise.dfNorm positiveExteriorGraphModel
          (F.immersionCoordinate i) p : ℝ) : ℂ))
        (fun p ↦ ((SecondOrderPre.hessianHilbertSchmidtNorm positiveExteriorGraphModel
          finrank_graphBase (inducedLeviConnection F) (F.immersionCoordinate i) p : ℝ) : ℂ))
        (exteriorCoordinateValue hR f i)
        (exteriorCoordinateGradientNorm hR f i)
        (exteriorCoordinateHessianNorm hR f hf i) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  exact SteklovLean.RegularEndGraphTransitionVolume.C2SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport
    positiveExteriorGraphModel (exteriorGraphC2SmoothEnd hR hf) finrank_graphBase i

/-! ### The two geometric identities, extracted as named theorems

The `riemannianMeasure_restrict` and `hessian_pullback` fields of
`exteriorGraphLiteralGraphEndTransport` are exactly the area-measure and Hessian-norm identities.
The following two theorems name them (their statements are inferred from the transport fields). -/

/-- **Area-measure identity, witnessed for the concrete immersion.** -/
theorem exteriorGraph_area_measure_identity {R : ℝ} (hR : 0 < R)
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    let F := exteriorGraphC2Immersion (R := R) hf
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let T := exteriorGraphLiteralGraphEndTransport hR hf i
    (riemannianMeasure positiveExteriorGraphModel (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis).restrict T.endSet =
      Measure.map (fun p ↦ (T.chart p : positiveExteriorBase R))
        (positiveLiteralGraphGeometricAreaMeasure hR f) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  let F := exteriorGraphC2Immersion (R := R) hf
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact (exteriorGraphLiteralGraphEndTransport hR hf i).riemannianMeasure_restrict

/-- **Hessian-norm identity, witnessed for the concrete immersion.**  Pulled back along the end
chart, the intrinsic Hilbert–Schmidt Hessian norm of the ambient coordinate (for the induced
Levi–Civita connection) equals the explicit Euclidean graph coordinate-Hessian norm. -/
theorem exteriorGraph_hessian_norm_identity {R : ℝ} (hR : 0 < R)
    {f : GraphBase → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    let F := exteriorGraphC2Immersion (R := R) hf
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let T := exteriorGraphLiteralGraphEndTransport hR hf i
    ∀ p, ((SecondOrderPre.hessianHilbertSchmidtNorm positiveExteriorGraphModel
        finrank_graphBase (inducedLeviConnection F) (F.immersionCoordinate i)
        (T.chart p : positiveExteriorBase R) : ℝ) : ℂ) =
      exteriorCoordinateHessianNorm hR f hf i p := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  let F := exteriorGraphC2Immersion (R := R) hf
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact (exteriorGraphLiteralGraphEndTransport hR hf i).hessian_pullback

/-! ### The concrete literal regular-graph end datum (flat exterior plane) -/

/-- The regular-end residual of the flat height `f = 0` with zero expansion coefficients is
identically zero. -/
theorem flatCartesianRegularResidual_eq_zero :
    cartesianRegularResidual (fun _ : GraphBase => (0 : ℝ)) 0 0 (0, 0) = fun _ => 0 := by
  funext x
  simp [cartesianRegularResidual]

/-- **A concrete `C2RegularGraphEndDatum`** for the flat exterior plane `f = 0`.  The immersion is
genuine and non-degenerate (rank-two differential everywhere, nonempty open end); the residual is
identically zero, so the source asymptotic estimates hold with the honest constants
`A0 = A2 = Cslope = 0`. -/
def exteriorGraphFlatC2RegularGraphEndDatum {R : ℝ} (hR : 0 < R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    C2RegularGraphEndDatum positiveExteriorGraphModel
      (exteriorGraphC2Immersion (R := R) (f := fun _ => (0 : ℝ)) contDiff_const) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  exact
    { R := R
      hR := hR
      f := fun _ => 0
      hf := contDiff_const
      identification := exteriorGraphC2SmoothEnd hR contDiff_const
      a := 0
      b0 := 0
      C := (0, 0)
      A0 := 0
      A2 := 0
      Cslope := 0
      hA0 := le_refl 0
      hA2 := le_refl 0
      hCslope := le_refl 0
      residual_value := fun x => by
        rw [flatCartesianRegularResidual_eq_zero]; simp
      residual_hessian := fun x m => by
        rw [flatCartesianRegularResidual_eq_zero]
        simp [iteratedFDeriv_const_of_ne (show (2 : ℕ) ≠ 0 by norm_num)]
      slope := fun p => by
        simp [fderiv_fun_const] }

/-- **The concrete literal regular-graph end datum** of the flat exterior plane, obtained from the
automatic assembly.  Its `transport` field is the concrete literal graph-end transport whose two
fields are the area-measure and Hessian-norm identities; the analytic residual/slope fields are the
honest zero estimates of the flat plane.  This is a genuinely inhabited `LiteralRegularGraphEndDatum`
for a concrete immersion. -/
def exteriorGraphFlatLiteralRegularGraphEndDatum {R : ℝ} (hR : 0 < R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    let F := exteriorGraphC2Immersion (R := R) (f := fun _ => (0 : ℝ)) contDiff_const
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    LiteralRegularGraphEndDatum positiveExteriorGraphModel (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis (immersionPlanarRadius F)
      (inducedLeviConnection F) finrank_graphBase F := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  exact (exteriorGraphFlatC2RegularGraphEndDatum hR).toLiteralRegularGraphEndDatum
    positiveExteriorGraphModel finrank_graphBase

/-- **Non-vacuity.**  For every `R > 0` the concrete `LiteralRegularGraphEndDatum` of the flat
exterior plane is inhabited. -/
theorem nonempty_exteriorGraphLiteralRegularGraphEndDatum {R : ℝ} (hR : 0 < R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    let F := exteriorGraphC2Immersion (R := R) (f := fun _ => (0 : ℝ)) contDiff_const
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Nonempty (LiteralRegularGraphEndDatum positiveExteriorGraphModel (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis (immersionPlanarRadius F)
      (inducedLeviConnection F) finrank_graphBase F) :=
  ⟨exteriorGraphFlatLiteralRegularGraphEndDatum hR⟩

end SteklovLean.ExteriorGraphLiteralEndWitness

section AxiomCheck

/-- info: 'SteklovLean.ExteriorGraphLiteralEndWitness.finrank_graphBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphLiteralEndWitness.finrank_graphBase

/-- info: 'SteklovLean.ExteriorGraphLiteralEndWitness.exteriorGraphLiteralGraphEndTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphLiteralEndWitness.exteriorGraphLiteralGraphEndTransport

/-- info: 'SteklovLean.ExteriorGraphLiteralEndWitness.exteriorGraph_area_measure_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphLiteralEndWitness.exteriorGraph_area_measure_identity

/-- info: 'SteklovLean.ExteriorGraphLiteralEndWitness.exteriorGraph_hessian_norm_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphLiteralEndWitness.exteriorGraph_hessian_norm_identity

/-- info: 'SteklovLean.ExteriorGraphLiteralEndWitness.flatCartesianRegularResidual_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphLiteralEndWitness.flatCartesianRegularResidual_eq_zero

/-- info: 'SteklovLean.ExteriorGraphLiteralEndWitness.exteriorGraphFlatC2RegularGraphEndDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphLiteralEndWitness.exteriorGraphFlatC2RegularGraphEndDatum

/-- info: 'SteklovLean.ExteriorGraphLiteralEndWitness.exteriorGraphFlatLiteralRegularGraphEndDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphLiteralEndWitness.exteriorGraphFlatLiteralRegularGraphEndDatum

/-- info: 'SteklovLean.ExteriorGraphLiteralEndWitness.nonempty_exteriorGraphLiteralRegularGraphEndDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphLiteralEndWitness.nonempty_exteriorGraphLiteralRegularGraphEndDatum

end AxiomCheck
