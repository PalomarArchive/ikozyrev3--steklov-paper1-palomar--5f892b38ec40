module

public import SteklovLean.ConformalCylinderWronskianConservation
public import SteklovLean.ConformalHarmonicBoundaryPairing
public import SteklovLean.ConformalBoundedAsymptoticSurjectivity

@[expose] public section

/-!
# Intrinsic physical symplectic form

This module packages the article's cut-flux definition as a bilinear form on
the literal admissible harmonic space.  It proves cut independence on the
whole conformal tails, the limiting statement, and independence of the
chosen admissible conformal coordinates whenever the same physical fields
are represented in both coordinate systems.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalPhysicalSymplecticForm

open CatenoidCutFlux
open ConformalArticleAsymptoticExtraction
open ConformalBoundedAsymptoticSurjectivity
open ConformalCylinderWronskianConservation
open ConformalGlobalAdmissibleSpace
open ConformalHarmonicBoundaryPairing
open ConformalHarmonicTaylorTail
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The symplectic form on the literal article harmonic space, obtained by
pulling the explicit asymptotic-data form back along the genuine data map. -/
def physicalSymplecticForm
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    LinearMap.BilinForm ℝ (HarmonicSpace order G) :=
  (omega J order).comp (asymptoticDataMap order G)
    (asymptoticDataMap order G)

@[simp] theorem physicalSymplecticForm_apply
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) :
    physicalSymplecticForm order G u v =
      omega J order (asymptoticDataMap order G u)
        (asymptoticDataMap order G v) := rfl

/-- At every family of genuine cuts inside the conformal ends, the physical
flux is exactly the pulled-back symplectic form. -/
theorem totalCutFlux_eq_physicalSymplecticForm
    (order : J → ℕ) (horder : ∀ l, 1 ≤ order l)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G)
    (S : J → ℝ) (hS : ∀ l, -Real.log (R l) < S l) :
    totalPhysicalCylinderCutFlux p u.1 v.1 S =
      physicalSymplecticForm order G u v := by
  exact totalPhysicalCylinderCutFlux_eq_omega order horder G u v S hS

/-- Two arbitrary cut families in the genuine tails give the same flux. -/
theorem totalCutFlux_independent
    (order : J → ℕ) (horder : ∀ l, 1 ≤ order l)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G)
    (S T : J → ℝ)
    (hS : ∀ l, -Real.log (R l) < S l)
    (hT : ∀ l, -Real.log (R l) < T l) :
    totalPhysicalCylinderCutFlux p u.1 v.1 S =
      totalPhysicalCylinderCutFlux p u.1 v.1 T := by
  rw [totalCutFlux_eq_physicalSymplecticForm order horder G u v S hS,
    totalCutFlux_eq_physicalSymplecticForm order horder G u v T hT]

/-- Sending one common logarithmic cut height to infinity gives the article's
cut-flux limit.  This is equivalent to sending the puncture radius to zero. -/
theorem tendsto_totalCutFlux_atTop
    (order : J → ℕ) (horder : ∀ l, 1 ≤ order l)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) :
    Tendsto
      (fun t ↦ totalPhysicalCylinderCutFlux p u.1 v.1 (fun _ ↦ t))
      atTop (𝓝 (physicalSymplecticForm order G u v)) := by
  have hall : ∀ᶠ t in atTop, ∀ l, -Real.log (R l) < t :=
    Filter.eventually_all.2 (fun l ↦ eventually_gt_atTop (-Real.log (R l)))
  apply (tendsto_congr' ?_).mpr tendsto_const_nhds
  exact hall.mono (fun t ht ↦
    totalCutFlux_eq_physicalSymplecticForm order horder G u v
      (fun _ ↦ t) ht)

/-- Literal radius form of the article's limit: as the common puncture radius
`rho` tends to zero through positive values, its logarithmic cut flux tends to
the physical symplectic form. -/
theorem tendsto_totalCutFlux_radius_nhdsGT_zero
    (order : J → ℕ) (horder : ∀ l, 1 ≤ order l)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) :
    Tendsto
      (fun ρ ↦ totalPhysicalCylinderCutFlux p u.1 v.1
        (fun _ ↦ -Real.log ρ))
      (𝓝[>] (0 : ℝ)) (𝓝 (physicalSymplecticForm order G u v)) := by
  exact (tendsto_totalCutFlux_atTop order horder G u v).comp
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

/-- The coordinate-free physical boundary flux for two scalar fields. -/
def boundaryFlux
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (hb : IsCompact ((𝓡∂ 2).boundary M)) (u v : M → ℝ) : ℝ :=
  ∫ q, (v q * ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
        (ContinuousLinearEquiv.refl ℝ Model2) g u q -
      u q * ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
        (ContinuousLinearEquiv.refl ℝ Model2) g v q)
    ∂ConformalBoundaryMeasure.measure (metricAtOne g) hb

/-- The pulled-back form agrees with the intrinsic boundary flux, with the
orientation sign in the article's second Green identity. -/
theorem boundaryFlux_eq_neg_physicalSymplecticForm
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (u v : HarmonicSpace order G) :
    boundaryFlux G.metric (boundaryCompact G) u.1 v.1 =
      -physicalSymplecticForm order G u v := by
  exact boundaryForm_eq_neg_omega order G horder u v

/-- Coordinate independence of the physical symplectic form.  The two
geometries may use different puncture charts and radii; only the physical
metric and the represented scalar fields are required to agree.  Membership
in both literal harmonic carriers is supplied by the proved admissible-germ
coordinate transport for an allowed change of puncture coordinates. -/
theorem physicalSymplecticForm_coordinate_invariant
    (order : J → ℕ) (horder : ∀ l, 1 ≤ order l)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    {p' : J → OpenPartialHomeomorph M ℂ} {R' : J → ℝ}
    (G : Geometry p R) (G' : Geometry p' R')
    (u v : HarmonicSpace order G) (u' v' : HarmonicSpace order G')
    (hmetric : G.metric = G'.metric)
    (hu : u.1 = u'.1) (hv : v.1 = v'.1) :
    physicalSymplecticForm order G u v =
      physicalSymplecticForm order G' u' v' := by
  have hG := boundaryFlux_eq_neg_physicalSymplecticForm order G horder u v
  have hG' := boundaryFlux_eq_neg_physicalSymplecticForm order G' horder u' v'
  have hboundary :
      boundaryFlux G.metric (boundaryCompact G) u.1 v.1 =
        boundaryFlux G'.metric (boundaryCompact G') u'.1 v'.1 := by
    rw [hmetric, hu, hv]
  linarith

end SteklovLean.ConformalPhysicalSymplecticForm

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalPhysicalSymplecticForm.totalCutFlux_eq_physicalSymplecticForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalSymplecticForm.totalCutFlux_eq_physicalSymplecticForm

/-- info: 'SteklovLean.ConformalPhysicalSymplecticForm.totalCutFlux_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalSymplecticForm.totalCutFlux_independent

/-- info: 'SteklovLean.ConformalPhysicalSymplecticForm.tendsto_totalCutFlux_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalSymplecticForm.tendsto_totalCutFlux_atTop

/-- info: 'SteklovLean.ConformalPhysicalSymplecticForm.boundaryFlux_eq_neg_physicalSymplecticForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalSymplecticForm.boundaryFlux_eq_neg_physicalSymplecticForm

/-- info: 'SteklovLean.ConformalPhysicalSymplecticForm.tendsto_totalCutFlux_radius_nhdsGT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalSymplecticForm.tendsto_totalCutFlux_radius_nhdsGT_zero

/-- info: 'SteklovLean.ConformalPhysicalSymplecticForm.physicalSymplecticForm_coordinate_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalSymplecticForm.physicalSymplecticForm_coordinate_invariant
