module

public import SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation
public import SteklovLean.PhysicalCapCartesianTransition
public import SteklovLean.HuberH3CoordinateDeterminants
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

/-! The reflected cap coordinates repair the sign of the genuine cap/seam
transition. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Set
open scoped ContDiff Topology

namespace SteklovLean.HuberH3ReflectedCapSeamOrientation

open SteklovLean.ChartLinearCoordinates
open SteklovLean.PhysicalCapCartesianTransition
open SteklovLean.CartesianSeamInverse
open SteklovLean.PolarCoverGeometry
open SteklovLean.RegularEndGraph
open SteklovLean.FinitePhysicalBoundaryCaps
open SteklovLean.PhysicalBoundaryCapPushout
open SteklovLean.PhysicalCapSeamMap
open SteklovLean.HuberH3CoordinateDeterminants

abbrev Plane := ℝ × ℝ

/-- The cap chart transition after reflecting its second Cartesian axis. -/
def reflectedCartesianTransition (R : ℝ) (p : Plane) : Plane :=
  SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.capReflection
    (capCoordinates (toCartesian R p))

theorem reflectedCartesianTransition_eq (R : ℝ) (p : Plane) :
    reflectedCartesianTransition R p =
      ((R - p.1) * Real.cos p.2, -(R - p.1) * Real.sin p.2) := by
  simp [reflectedCartesianTransition,
    SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.capReflection, capCoordinates,
    toCartesian, PolarCoverGeometry.polarMap, RegularEndGraph.polarBase,
    polarCoord]
  ring

public def reflectedCartesianDerivative (R : ℝ) (p : Plane) :
    Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![-Real.cos p.2, -(R-p.1) * Real.sin p.2;
      Real.sin p.2, -(R-p.1) * Real.cos p.2]).toContinuousLinearMap

theorem hasFDerivAt_reflectedCartesianTransition (R : ℝ) (p : Plane) :
    HasFDerivAt (reflectedCartesianTransition R)
      (reflectedCartesianDerivative R p) p := by
  have hr : HasFDerivAt (fun q : Plane => R - q.1)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub R
  have hnr : HasFDerivAt (fun q : Plane => q.1 - R)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const R
  have hc : HasFDerivAt (fun q : Plane => Real.cos q.2)
      ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd
  have hs : HasFDerivAt (fun q : Plane => Real.sin q.2)
      (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd
  let D : Plane →L[ℝ] Plane :=
    ((-Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((p.1 - R) * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (((p.1 - R) * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ +
      Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hpair : HasFDerivAt
      (fun q : Plane => ((R - q.1) * Real.cos q.2, (q.1 - R) * Real.sin q.2)) D p := by
    convert! (hr.mul hc).prodMk (hnr.mul hs) using 2
    all_goals
      try simp
    all_goals
      apply ContinuousLinearMap.ext
      intro v
      simp
      ring
  have hformula : HasFDerivAt (reflectedCartesianTransition R)
      D p := by
    exact hpair.congr_of_eventuallyEq (f' := D)
      (f₁ := reflectedCartesianTransition R)
      (Filter.Eventually.of_forall fun q => by
        rw [reflectedCartesianTransition_eq R q]
        apply Prod.ext
        · rfl
        · simp)
  unfold reflectedCartesianDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! hformula using 2 <;> simp [add_comm]

theorem reflectedCartesianTransition_jacobian (R : ℝ) {p : Plane}
    (hp : p.1 < R) :
    0 < coordinateDeterminant (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (fderiv ℝ (reflectedCartesianTransition R) p).toLinearMap := by
  have hpos : 0 < R - p.1 := sub_pos.mpr hp
  have hderiv := (hasFDerivAt_reflectedCartesianTransition R p).fderiv
  rw [hderiv]
  change 0 < (LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (reflectedCartesianDerivative R p).toLinearMap).det
  rw [reflectedCartesianDerivative]
  simp only [LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix_toLin]
  rw [Matrix.det_fin_two_of]
  calc
    0 < (R - p.1) * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by
      apply mul_pos hpos
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    _ = _ := by ring

variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
  (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R) (i : C(B,M))
  (hi : Function.Injective i) (l : Fin L) {r ε : ℝ}
  (hR : 0 < R l) (hε : ε < R l)
  (e : OpenPartialHomeomorph Plane (attached i (boundaryToCaps R rim)))
  (heD : e.source ⊆ Domain r ε) (C : Plane → M)
  (ho : ∀ q : Domain r ε, q.val ∈ e.source → ∀ ht : q.val.1 ≤ 0,
    e q.val = oldInclusion i (boundaryToCaps R rim) (C q.val))
  (hc : ∀ q : Domain r ε, q.val ∈ e.source → 0 ≤ q.val.1 →
    e q.val = capInclusion i (boundaryToCaps R rim) ⟨l,capPoint (R l) r ε hR hε q⟩)
  (k : OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) Cartesian)
  (hks : k.source = range (fun p : Metric.ball (0 : Cartesian) (R l) =>
    capInclusion i (boundaryToCaps R rim) ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩))
  (hkr : ∀ p : Metric.ball (0 : Cartesian) (R l),
    k (capInclusion i (boundaryToCaps R rim) ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩) = p.val)

include hi hR hε heD C ho hc hks hkr

/-- The literal seam-to-Cartesian transition from the cap construction has
positive determinant after the cap chart is reflected. The overlap is the
actual one from `PhysicalCapCartesianTransition.overlap_reading`. -/
theorem overlap_reflected_cap_seam_jacobian {p : Plane}
    (hp : p ∈ (e.trans k).source) :
    0 < coordinateDeterminant (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (fderiv ℝ (fun q : Plane =>
        SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.capReflection
          (capCoordinates ((e.trans k) q))) p).toLinearMap := by
  let F : Plane → Plane := fun q =>
    SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.capReflection
      (capCoordinates ((e.trans k) q))
  have heq : F =ᶠ[𝓝 p] reflectedCartesianTransition (R l) := by
    filter_upwards [(e.trans k).open_source.mem_nhds hp] with q hq
    exact congrArg (fun z : Cartesian =>
      SteklovLean.ThreeFamilySmoothAtlasPositiveCapOrientation.capReflection
        (capCoordinates z))
      (PhysicalCapCartesianTransition.overlap_reading
        R rim i hi l hR hε e heD C ho hc k hks hkr hq).2
  have hstandard := hasFDerivAt_reflectedCartesianTransition (R l) p
  have hF := hstandard.congr_of_eventuallyEq (f₁ := F) heq
  have hlt : p.1 < R l := ((heD hp.1).1.2).trans hε
  have hderiv : fderiv ℝ F p =
      fderiv ℝ (reflectedCartesianTransition (R l)) p :=
    hF.fderiv.trans hstandard.fderiv.symm
  rw [hderiv]
  exact reflectedCartesianTransition_jacobian (R l) hlt

end SteklovLean.HuberH3ReflectedCapSeamOrientation

/-- info: 'SteklovLean.HuberH3ReflectedCapSeamOrientation.hasFDerivAt_reflectedCartesianTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3ReflectedCapSeamOrientation.hasFDerivAt_reflectedCartesianTransition

/-- info: 'SteklovLean.HuberH3ReflectedCapSeamOrientation.reflectedCartesianTransition_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3ReflectedCapSeamOrientation.reflectedCartesianTransition_jacobian

/-- info: 'SteklovLean.HuberH3ReflectedCapSeamOrientation.overlap_reflected_cap_seam_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3ReflectedCapSeamOrientation.overlap_reflected_cap_seam_jacobian
