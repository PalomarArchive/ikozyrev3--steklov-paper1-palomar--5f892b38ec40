module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ExteriorGraphImmersionWitness
public import SteklovLean.RegularEndCoordinateHessianCompatibility

@[expose] public section

/-!
# Instantiating the immersed regular-graph end identification for the concrete witness

The previous wave built a genuine, non-degenerate `C2Immersion` — the exterior graph
`positiveExteriorGraphAmbient3 f : positiveExteriorBase R → Ambient3`, `x ↦ (x, f x)`, over the
open Cartesian exterior base — and proved it is a real Mathlib `IsImmersion`
(`ExteriorGraphImmersionWitness.exteriorGraphC2Immersion`).  It could go no further because the
interface `ImmersedRegularGraphEndIdentification` states its `endToGraph` homeomorphism in the
**log-polar cylinder** parametrization `positiveExteriorCylinderDomain R = Ioi (log R) × AddCircle (2π)`,
whereas the witness lives in the **Cartesian** base `positiveExteriorBase R`.

The Cartesian ↔ log-polar change of variables `(x, y) ↦ (log r, θ)` and its inverse — descending
correctly to the angular quotient `AddCircle (2π)` and continuous both ways — is precisely the
already-audited homeomorphism
`RegularEndSmoothParametrization.positiveExteriorBaseHomeomorph hR :
    positiveExteriorCylinderDomain R ≃ₜ positiveExteriorBase R`
(built on `HuberOssermanGraphCarrier.exteriorBaseCylinderMap`, whose complex pole coordinate
`z = exp (t + iθ)` supplies the descent to the circle).  This module *uses* that bridge to close
the gap.

## What is proved here

* `positiveExteriorGraphAmbient3_positiveExteriorBaseMap` — the definitional bridge equation: the
  Cartesian graph parametrization pulled back along the log-polar map is exactly the literal
  log-polar graph-cylinder reading `exteriorGraphCylinderAmbient3`.
* `exteriorGraphImmersedEnd` — a concrete, non-degenerate
  `ImmersedRegularGraphEndIdentification` for the exterior-graph witness: its end is the *entire*
  Cartesian base (`endSet = univ`, open and nonempty), its `endToGraph` is the composite
  `univ ≃ₜ base ≃ₜ cylinder ≃ₜ (literal graph range)`, and `immersion_preserving` holds by the
  bridge equation.  This makes `ImmersedRegularGraphEndIdentification` provably inhabited for a
  genuine immersion.
* `exteriorGraphSmoothEnd` — the smooth refinement.  Because the derived Cartesian parameter map
  is *literally the identity* on `positiveExteriorBase R` (proved in
  `exteriorGraphImmersedEnd_cartesianParam_eq_id`), the required local-diffeomorphism property is
  the identity's, so no new differential-geometric input is needed.
* `exteriorGraphC2SmoothEnd` — the `C²` refinement, again from the identity Cartesian parameter.

## What is *not* proved here (honest boundary)

`LiteralRegularGraphEndDatum` and, above it, an inhabited `EnrichedCoordinateSemanticTriple`
remain out of reach from this module.  They are **not** blocked by the coordinate bridge (that is
now closed); they are blocked by the genuinely geometric residual theorems that
`SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport` still takes as
hypotheses, and that no topological identification can supply:

* `harea`: the intrinsic Riemannian area measure of the end equals the pushforward of the explicit
  log-polar geometric area measure, and
* `hhessian`: the intrinsic Hilbert–Schmidt Hessian norm of each ambient coordinate equals the
  explicit Euclidean graph Hessian norm.

These are exactly the "separate residual geometric theorems" flagged at
`RegularEndGraphTransportConstructor` and are not fabricated here.  The deliverable of this module
is the coordinate bridge together with the immersed / smooth / `C²` end identifications it unlocks.
-/

open Bundle MeasureTheory Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace SteklovLean.ExteriorGraphEndIdentificationWitness

set_option linter.style.haveILetI false

open SteklovLean.ImmersionCoordinates
open SteklovLean.RegularEndGraph
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.RegularEndCoordinateHessianCompatibility
open SteklovLean.ExteriorGraphImmersionWitness

/-- **The bridge equation.**  Pulling the Cartesian graph parametrization back along the log-polar
change of variables `positiveExteriorBaseMap` is definitionally the literal log-polar
graph-cylinder reading in `Ambient3`.  Both sides are
`graphAmbientToAmbient3 (graphMap f (exteriorBaseCylinderMap hR p.1))`. -/
theorem positiveExteriorGraphAmbient3_positiveExteriorBaseMap {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (p : positiveExteriorCylinderDomain R) :
    positiveExteriorGraphAmbient3 f (positiveExteriorBaseMap hR p) =
      exteriorGraphCylinderAmbient3 hR f p.1 := rfl

/-- **A concrete immersed regular-graph end identification.**  For any `C²` Cartesian height `f`
and radius `R`, the exterior-graph `C2Immersion` witness carries a genuine
`ImmersedRegularGraphEndIdentification`: the end is the whole (nonempty, open) Cartesian base, and
the `endToGraph` homeomorphism is the composite of the universal-set homeomorphism, the log-polar
bridge, and the literal graph-range homeomorphism. -/
def exteriorGraphImmersedEnd {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    ImmersedRegularGraphEndIdentification positiveExteriorGraphModel hR f
      (exteriorGraphC2Immersion (R := R) hf) :=
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  { endSet := Set.univ
    endSet_open := isOpen_univ
    endToGraph :=
      (Homeomorph.Set.univ (positiveExteriorBase R)).trans
        ((positiveExteriorBaseHomeomorph hR).symm.trans
          (positiveExteriorGraphAmbient3Homeomorph hR hf.continuous))
    immersion_preserving := by
      intro q
      show positiveExteriorGraphAmbient3 f (q : positiveExteriorBase R) =
        ((positiveExteriorGraphAmbient3Homeomorph hR hf.continuous
          ((positiveExteriorBaseHomeomorph hR).symm (q : positiveExteriorBase R))) : Ambient3)
      rw [positiveExteriorGraphAmbient3Homeomorph]
      rw [Topology.IsEmbedding.toHomeomorph_apply_coe]
      rw [← positiveExteriorGraphAmbient3_positiveExteriorBaseMap hR f
        ((positiveExteriorBaseHomeomorph hR).symm (q : positiveExteriorBase R))]
      congr 1
      show (q : positiveExteriorBase R) =
        positiveExteriorBaseMap hR ((positiveExteriorBaseHomeomorph hR).symm
          (q : positiveExteriorBase R))
      exact (positiveExteriorBaseMap_mapInv hR (q : positiveExteriorBase R)).symm }

/-- The derived Cartesian parameter map of the concrete immersed end is **literally the identity**
on `positiveExteriorBase R`.  The log-polar bridge and the literal graph-range homeomorphism cancel
against each other, so the Cartesian end parameter is the tautological chart of the open base — no
new differential-geometric content is introduced. -/
theorem exteriorGraphImmersedEnd_cartesianParam_apply {R : ℝ} (hR : 0 < R)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    ∀ x : positiveExteriorBase R,
      (((exteriorGraphImmersedEnd hR hf).chart positiveExteriorGraphModel hf.continuous
        ((positiveExteriorBaseHomeomorph hR).symm x)) : positiveExteriorBase R) = x := by
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  intro x
  let p : positiveExteriorCylinderDomain R := (positiveExteriorBaseHomeomorph hR).symm x
  -- Apply the (invertible) `endToGraph` to both sides; the chart is its inverse composed with `H2`.
  have hchart :
      (exteriorGraphImmersedEnd hR hf).endToGraph
          ((exteriorGraphImmersedEnd hR hf).chart positiveExteriorGraphModel hf.continuous p) =
        positiveExteriorGraphAmbient3Homeomorph hR hf.continuous p := by
    simp [ImmersedRegularGraphEndIdentification.chart]
  -- `endToGraph` sends the universal-set point `⟨x, _⟩` to `H2 p` as well.
  have htarget :
      (exteriorGraphImmersedEnd hR hf).endToGraph
          ((Homeomorph.Set.univ (positiveExteriorBase R)).symm x) =
        positiveExteriorGraphAmbient3Homeomorph hR hf.continuous p := by
    show ((Homeomorph.Set.univ (positiveExteriorBase R)).trans
        ((positiveExteriorBaseHomeomorph hR).symm.trans
          (positiveExteriorGraphAmbient3Homeomorph hR hf.continuous)))
        ((Homeomorph.Set.univ (positiveExteriorBase R)).symm x) = _
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, Homeomorph.trans_apply]
  have hval := (exteriorGraphImmersedEnd hR hf).endToGraph.injective (hchart.trans htarget.symm)
  calc
    (((exteriorGraphImmersedEnd hR hf).chart positiveExteriorGraphModel hf.continuous p) :
          positiveExteriorBase R)
        = (((Homeomorph.Set.univ (positiveExteriorBase R)).symm x :
            (Set.univ : Set (positiveExteriorBase R))) : positiveExteriorBase R) := by
          rw [hval]
    _ = x := rfl

section GeometricEnd

/-- **The smooth refinement is inhabited.**  Because the Cartesian parameter of the concrete
immersed end is the identity, its required local-`C¹`-diffeomorphism property is the identity's. -/
def exteriorGraphSmoothEnd {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    SmoothImmersedRegularGraphEndIdentification positiveExteriorGraphModel hR f hf
      (exteriorGraphC2Immersion (R := R) hf) :=
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel 2 (positiveExteriorBase R) :=
    (positiveExteriorBase_isManifold R).of_le (by norm_num)
  { toImmersed := exteriorGraphImmersedEnd hR hf
    cartesianParam_isLocalDiffeomorph := by
      have hid :
          (fun x : positiveExteriorBase R =>
            (((exteriorGraphImmersedEnd hR hf).chart positiveExteriorGraphModel hf.continuous
              ((positiveExteriorBaseHomeomorph hR).symm x)) : positiveExteriorBase R)) = id := by
        funext x
        exact exteriorGraphImmersedEnd_cartesianParam_apply hR hf x
      rw [hid]
      have hrefl := (Diffeomorph.refl positiveExteriorGraphModel (positiveExteriorBase R)
        (1 : WithTop ℕ∞)).isLocalDiffeomorph
      rwa [Diffeomorph.coe_refl] at hrefl }

/-- **The `C²` refinement is inhabited.**  The identity Cartesian parameter is `C²`. -/
def exteriorGraphC2SmoothEnd {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    C2SmoothImmersedRegularGraphEndIdentification hR f hf
      (exteriorGraphC2Immersion (R := R) hf) :=
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel 2 (positiveExteriorBase R) :=
    (positiveExteriorBase_isManifold R).of_le (by norm_num)
  { toSmooth := exteriorGraphSmoothEnd hR hf
    cartesianParam_contMDiff_two := by
      have hid :
          (exteriorGraphSmoothEnd hR hf).cartesianParam positiveExteriorGraphModel = id := by
        funext x
        exact exteriorGraphImmersedEnd_cartesianParam_apply hR hf x
      rw [hid]
      exact contMDiff_id }

/-- **Non-vacuity, packaged.**  For every radius `R > 0` and every `C²` Cartesian height `f`, the
concrete exterior-graph `C2Immersion` carries a `C²`-smooth immersed regular-graph end
identification.  In particular `ImmersedRegularGraphEndIdentification`,
`SmoothImmersedRegularGraphEndIdentification`, and `C2SmoothImmersedRegularGraphEndIdentification`
are all provably inhabited for a genuine, non-degenerate immersion — e.g. the flat exterior plane
`f = 0`, or any `C²` graph over the exterior of a disc. -/
theorem nonempty_C2SmoothImmersedRegularGraphEndIdentification {R : ℝ} (hR : 0 < R)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    Nonempty (C2SmoothImmersedRegularGraphEndIdentification hR f hf
      (exteriorGraphC2Immersion (R := R) hf)) :=
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  ⟨exteriorGraphC2SmoothEnd hR hf⟩

end GeometricEnd

end SteklovLean.ExteriorGraphEndIdentificationWitness

section AxiomCheck

/-- info: 'SteklovLean.ExteriorGraphEndIdentificationWitness.positiveExteriorGraphAmbient3_positiveExteriorBaseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphEndIdentificationWitness.positiveExteriorGraphAmbient3_positiveExteriorBaseMap

/-- info: 'SteklovLean.ExteriorGraphEndIdentificationWitness.exteriorGraphImmersedEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphEndIdentificationWitness.exteriorGraphImmersedEnd

/-- info: 'SteklovLean.ExteriorGraphEndIdentificationWitness.exteriorGraphImmersedEnd_cartesianParam_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphEndIdentificationWitness.exteriorGraphImmersedEnd_cartesianParam_apply

/-- info: 'SteklovLean.ExteriorGraphEndIdentificationWitness.exteriorGraphSmoothEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphEndIdentificationWitness.exteriorGraphSmoothEnd

/-- info: 'SteklovLean.ExteriorGraphEndIdentificationWitness.exteriorGraphC2SmoothEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphEndIdentificationWitness.exteriorGraphC2SmoothEnd

/-- info: 'SteklovLean.ExteriorGraphEndIdentificationWitness.nonempty_C2SmoothImmersedRegularGraphEndIdentification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphEndIdentificationWitness.nonempty_C2SmoothImmersedRegularGraphEndIdentification

end AxiomCheck
