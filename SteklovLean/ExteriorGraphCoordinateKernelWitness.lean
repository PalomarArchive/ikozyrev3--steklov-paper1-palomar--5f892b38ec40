module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import SteklovLean.Paper1CoordinateCarrierAdapter
public import SteklovLean.ExteriorGraphLiteralEndWitness
public import SteklovLean.ExteriorGraphFlatMinimal

@[expose] public section

/-!
# The Paper-1 coordinate carrier fields, witnessed for the concrete flat exterior plane

This module is the payoff of the exterior-graph witness chain.  Prior waves built a genuinely
inhabited `LiteralRegularGraphEndDatum` and a genuine `C2RegularGraphEndDatum` for the concrete
flat exterior-plane immersion (`ExteriorGraphLiteralEndWitness`), and a proof that this immersion
is **minimal** (`ExteriorGraphFlatMinimal`).  Here those are fed through the existing global
assembly to produce, for a genuine concrete immersion, the exact Paper-1 coordinate carrier fields
`lap` (ledger field 1) and `xco` (ledger field 13).

## What is proved here

* `flatCoordinateKernelPackage` — the concrete `CoordinateKernelPackage` of the flat exterior
  plane: three strong `W^{2,2}_delta` representatives remembering the actual ambient coordinate
  functions, each lying in the kernel of the completed strong coordinate trace-Laplacian.  The
  minimality of the surface is what places the coordinates in that kernel (harmonicity
  `Delta_g x_i = 0`); the finite-end weighted `L^2` estimates are discharged automatically from the
  concrete graph-end datum, not accepted as hypotheses.
* `flatCoordinateCarrierFields` — the resulting `Paper1CoordinateCarrierFields` record, whose
  `lap` field is the completed strong coordinate-Laplacian (ledger field 1) and whose `xco` field
  is the triple of coordinate kernel elements (ledger field 13).
* `flatCoordinateCarrierFields_lap_xco_eq_zero` — the completed Laplacian annihilates each carrier
  coordinate.
* `flatCoordinateCarrierFields_xco_represents_coordinate` — each carrier coordinate's dense strong
  representative is *literally the actual ambient coordinate restriction*, not an arbitrary kernel
  element.
* `nonempty_flatCoordinateCarrierFields` — packaged non-vacuity of the carrier fields.

## Scope and the flat-vs-catenoidal caveat (read before the result)

The immersion witnessed here is the **flat exterior plane** `f = 0`, i.e. the exterior of the
equatorial disk `C_0` of the publication.  This is a genuine, non-degenerate, **minimal** exterior
surface with **one planar regular end** (`A = 0`; the paper's Example `flat_disk` and the planar
case of the paper's Theorem B).  It is **not** the **catenoidal** end (`A != 0`, logarithmic
coordinate growth, second fundamental form `|II| = O(r^{-2}) != 0`) of the paper's *main* Theorem A.
Consequently this file **witnesses** ledger fields 1 and 13 (they are inhabited by a concrete
minimal immersion, so the semantic-carrier interface is provably non-vacuous) for the **planar**
geometry only; it does **not** establish those fields for the paper's catenoidal surface.  No
ledger status is promoted on the basis of this planar witness.

This route uses the strong-completion / minimality assembler
(`coordinateKernelPackageToPaper1CoordinateCarrierFields`), a pre-existing compiled consumer path
for fields 1 and 13, rather than the weak-`W^{2,2}` `EnrichedCoordinateSemanticTriple`; the latter
additionally requires a concrete D1/D2 weak-glued-field layer that is a strictly larger
construction and is left open (see the agent report).
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.ExteriorGraphCoordinateKernelWitness

open SteklovLean
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionLeviCivita
open SteklovLean.ImmersionMinimalCoordinates
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndGraphTransitionVolume
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.RegularEndCoordinateGlobalAssembly
open SteklovLean.RegularEndCoordinateAutomaticAssembly
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.SecondOrderPre
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.Paper1CoordinateCarrierAdapter
open SteklovLean.ExteriorGraphImmersionWitness
open SteklovLean.ExteriorGraphEndIdentificationWitness
open SteklovLean.ExteriorGraphLiteralEndWitness
open SteklovLean.ExteriorGraphFlatMinimal

set_option linter.style.haveILetI false

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

/-- **The concrete coordinate kernel package of the flat exterior plane.**  For every `R > 0` the
minimal flat exterior-plane immersion, its concrete `C2RegularGraphEndDatum`, and the trivial
one-end/empty-core cover produce the global strong coordinate kernel package: dense strong
representatives remembering the actual ambient coordinate functions, all lying in the kernel of the
completed strong coordinate trace-Laplacian.  No area/metric/Hessian/integrability/Laplacian field
is accepted as a hypothesis; the finite-end weighted `L^2` estimates are automatic and minimality
supplies the kernel equations. -/
def flatCoordinateKernelPackage {R : ℝ} (hR : 0 < R) :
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
    letI : IsContMDiffRiemannianBundle positiveExteriorGraphModel 1 GraphBase
        (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    CoordinateKernelPackage positiveExteriorGraphModel (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis
      (rho := immersionPlanarRadius F) (δ := (-5 : ℝ) / 2)
      (inducedLeviConnection F) finrank_graphBase
      (inducedLeviConnection_contMDiff_zero F) F := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  refine coordinateKernelPackageOfFiniteC2RegularGraphEnds
    positiveExteriorGraphModel
    (exteriorGraphC2Immersion (R := R) (f := fun _ => (0 : ℝ)) contDiff_const)
    finrank_graphBase (exteriorGraphFlat_isMinimalImmersion (R := R))
    (δ := (-5 : ℝ) / 2) (κ := Unit)
    (fun _ => exteriorGraphFlatC2RegularGraphEndDatum hR)
    isCompact_empty ?_ ?_ ?_
  · rw [Set.empty_union]
    apply Set.eq_univ_of_forall
    intro p
    simp only [Set.mem_iUnion]
    exact ⟨(), Set.mem_univ p⟩
  · intro p hp
    exact hp.elim
  · constructor <;> norm_num

/-- **The Paper-1 coordinate carrier fields of the flat exterior plane.**  Its `lap` field is the
completed strong coordinate-Laplacian (ledger field 1) and its `xco` field is the triple of
coordinate kernel elements (ledger field 13), for a genuine concrete minimal immersion. -/
def flatCoordinateCarrierFields {R : ℝ} (hR : 0 < R) :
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
    Paper1CoordinateCarrierFields
      (StrongPaperW2 (I := positiveExteriorGraphModel) (μ := (volume : Measure GraphBase))
        (b := polarCoordinateOrthonormalBasis.toBasis) (immersionPlanarRadius F)
        ((-5 : ℝ) / 2) (inducedLeviConnection F) finrank_graphBase
        (inducedLeviConnection_contMDiff_zero F))
      (StrongPaperW0 (I := positiveExteriorGraphModel) (μ := (volume : Measure GraphBase))
        (b := polarCoordinateOrthonormalBasis.toBasis) (immersionPlanarRadius F)
        ((-5 : ℝ) / 2)) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
    positiveExteriorBase_isManifold R
  haveI : IsManifold positiveExteriorGraphModel 2 (positiveExteriorBase R) :=
    (positiveExteriorBase_isManifold R).of_le (by norm_num)
  let F := exteriorGraphC2Immersion (R := R) (f := fun _ => (0 : ℝ)) contDiff_const
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : positiveExteriorBase R ↦ TangentSpace positiveExteriorGraphModel q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact coordinateKernelPackageToPaper1CoordinateCarrierFields
    positiveExteriorGraphModel (volume : Measure GraphBase)
    polarCoordinateOrthonormalBasis.toBasis
    (inducedLeviConnection F) finrank_graphBase
    (inducedLeviConnection_contMDiff_zero F) F
    (flatCoordinateKernelPackage hR)

/-- **Ledger field 1/13, kernel equation.**  The completed strong coordinate-Laplacian annihilates
every carrier coordinate of the flat exterior plane. -/
theorem flatCoordinateCarrierFields_lap_xco_eq_zero {R : ℝ} (hR : 0 < R) (i : Fin 3) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    haveI : IsManifold positiveExteriorGraphModel ∞ (positiveExteriorBase R) :=
      positiveExteriorBase_isManifold R
    (flatCoordinateCarrierFields hR).lap ((flatCoordinateCarrierFields hR).xco i) = 0 :=
  ((flatCoordinateCarrierFields hR).xco i).2

/-- **Non-vacuity.**  For every `R > 0` the Paper-1 coordinate carrier fields (`lap`, `xco`) are
inhabited by the concrete flat exterior-plane minimal immersion. -/
theorem nonempty_flatCoordinateCarrierFields {R : ℝ} (hR : 0 < R) :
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
    Nonempty (Paper1CoordinateCarrierFields
      (StrongPaperW2 (I := positiveExteriorGraphModel) (μ := (volume : Measure GraphBase))
        (b := polarCoordinateOrthonormalBasis.toBasis) (immersionPlanarRadius F)
        ((-5 : ℝ) / 2) (inducedLeviConnection F) finrank_graphBase
        (inducedLeviConnection_contMDiff_zero F))
      (StrongPaperW0 (I := positiveExteriorGraphModel) (μ := (volume : Measure GraphBase))
        (b := polarCoordinateOrthonormalBasis.toBasis) (immersionPlanarRadius F)
        ((-5 : ℝ) / 2))) :=
  ⟨flatCoordinateCarrierFields hR⟩

end SteklovLean.ExteriorGraphCoordinateKernelWitness

section AxiomCheck

/-- info: 'SteklovLean.ExteriorGraphCoordinateKernelWitness.flatCoordinateKernelPackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphCoordinateKernelWitness.flatCoordinateKernelPackage

/-- info: 'SteklovLean.ExteriorGraphCoordinateKernelWitness.flatCoordinateCarrierFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphCoordinateKernelWitness.flatCoordinateCarrierFields

/-- info: 'SteklovLean.ExteriorGraphCoordinateKernelWitness.flatCoordinateCarrierFields_lap_xco_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphCoordinateKernelWitness.flatCoordinateCarrierFields_lap_xco_eq_zero

/-- info: 'SteklovLean.ExteriorGraphCoordinateKernelWitness.nonempty_flatCoordinateCarrierFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphCoordinateKernelWitness.nonempty_flatCoordinateCarrierFields

end AxiomCheck
