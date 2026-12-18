module

public import SteklovLean.HuberOssermanGraphCarrier
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

@[expose] public section

/-! # Smooth local inverses and fibers of the full polar cover

The polar map covers the whole punctured plane, with no global angular cut.
Its derivative is invertible at every positive radius. These statements concern
the ordinary polar map; they do not assert it is conformal for a graph metric.
-/
noncomputable section
open Set
open scoped ContDiff Topology
namespace SteklovLean.PolarCoverGeometry
open RegularEndGraph HuberOssermanGraphCarrier

/-- The full ordinary polar covering map in the original Euclidean graph base. -/
def polarMap (z : ℝ × ℝ) : WithLp 2 (ℝ × ℝ) := polarBase z.1 z.2

/-- A fixed angular representative is used only to define descended values.
No smoothness of this lift across its angular cut is asserted. -/
def polarLift (x : WithLp 2 (ℝ × ℝ)) : ℝ × ℝ :=
  (‖x‖, Complex.arg (Complex.equivRealProdCLM.symm
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ x)))

/-- The selected polar lift maps back to the original point, even on the cut. -/
theorem polarMap_polarLift (x : WithLp 2 (ℝ × ℝ)) : polarMap (polarLift x) = x := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let w := Complex.equivRealProdCLM.symm (e x)
  have he : e.symm (Complex.equivRealProdCLM w) = x := by simp [w]
  have hn : ‖w‖ = ‖x‖ := by
    rw [← norm_complexPoleToWithLp w, he]
  apply e.injective
  change (‖x‖ * Real.cos w.arg, ‖x‖ * Real.sin w.arg) = e x
  rw [← hn, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  exact Complex.equivRealProdCLM.apply_symm_apply (e x)

/-- A periodic scalar has the same value on any two positive-radius polar lifts. -/
theorem periodic_eq_of_polarMap_eq {v : ℝ × ℝ → ℝ} {z w : ℝ × ℝ}
    (hz : 0 < z.1) (hw : 0 < w.1) (heq : polarMap z = polarMap w)
    (hp : Function.Periodic (fun θ ↦ v (z.1, θ)) (2 * Real.pi)) : v z = v w := by
  have hr : z.1 = w.1 := by
    have h := congrArg norm heq
    simpa only [polarMap, norm_polarBase _ _ hz, norm_polarBase _ _ hw] using h
  have hxy := congrArg (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) heq
  change (z.1 * Real.cos z.2, z.1 * Real.sin z.2) =
    (w.1 * Real.cos w.2, w.1 * Real.sin w.2) at hxy
  rw [← hr] at hxy
  have hc := mul_left_cancel₀ (ne_of_gt hz) (congrArg Prod.fst hxy)
  have hs := mul_left_cancel₀ (ne_of_gt hz) (congrArg Prod.snd hxy)
  have ha := Real.Angle.cos_sin_inj hc hs
  have hv := congrArg hp.lift ha
  change v (z.1, z.2) = v (z.1, w.2) at hv
  calc
    v z = v (z.1, w.2) := hv
    _ = v (w.1, w.2) := by rw [hr]
    _ = v w := rfl

/-- The full polar covering map is smooth at every source point. -/
theorem contDiff_polarMap : ContDiff ℝ ∞ polarMap := by
  unfold polarMap polarBase
  simp only [polarCoord_symm_apply]
  fun_prop

private def polarDerivativeEquiv (z : ℝ × ℝ) (hz : 0 < z.1) :
    (ℝ × ℝ) ≃L[ℝ] WithLp 2 (ℝ × ℝ) :=
  ((LinearMap.equivOfIsUnitDet (f := (fderivPolarCoordSymm z).toLinearMap)
    (by simpa only [det_fderivPolarCoordSymm] using isUnit_iff_ne_zero.mpr (ne_of_gt hz))).toContinuousLinearEquiv).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm

private theorem hasFDerivAt_polarMap (z : ℝ × ℝ) (hz : 0 < z.1) :
    HasFDerivAt polarMap (polarDerivativeEquiv z hz : (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)) z := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp z
    (hasFDerivAt_polarCoord_symm z)
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [polarDerivativeEquiv, LinearMap.equivOfIsUnitDet_apply]

/-- The actual derivative covers every Cartesian tangent vector at positive radius. -/
theorem fderiv_polarMap_surjective {z : ℝ × ℝ} (hz : 0 < z.1) :
    Function.Surjective (fderiv ℝ polarMap z) := by
  rw [(hasFDerivAt_polarMap z hz).fderiv]
  exact (polarDerivativeEquiv z hz).surjective

/-- Every point of a positive-radius covering tail has a genuine C2 inverse
chart contained in that tail, with the original polar map as forward map. -/
theorem exists_local_inverse {R : ℝ} (hR : 0 < R) {z : ℝ × ℝ} (hz : R < z.1) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (WithLp 2 (ℝ × ℝ)),
      z ∈ e.source ∧ e.source ⊆ {y | R < y.1} ∧
      (∀ y, e y = polarMap y) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target := by
  have hc (y : ℝ × ℝ) : ContDiffAt ℝ 2 polarMap y :=
    contDiff_polarMap.contDiffAt.of_le (by norm_num)
  have hd := hasFDerivAt_polarMap z (hR.trans hz)
  let U : Set (ℝ × ℝ) := {y | R < y.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  let e0 := (hc z).toOpenPartialHomeomorph polarMap hd (by norm_num)
  let e := e0.restrOpen U hU
  have he : (e : (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) = polarMap := rfl
  refine ⟨e, ⟨(hc z).mem_toOpenPartialHomeomorph_source hd (by norm_num), hz⟩,
    (fun _ hy ↦ hy.2), (fun y ↦ congrFun he y), ?_, ?_⟩
  · rw [he]
    exact (contDiff_polarMap.of_le (by norm_num)).contDiffOn
  · intro y hy
    have hx := e.map_target hy
    have hder := hasFDerivAt_polarMap (e.symm y) (hR.trans hx.2)
    have hsm := hc (e.symm y)
    rw [← he] at hder hsm
    exact (e.contDiffAt_symm hy hder hsm).contDiffWithinAt

/-- On any open positive-radius region, the polar covering map has genuine
`C∞` local inverse charts whose sources stay inside that region. -/
theorem exists_smooth_local_inverse_on {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hpos : U ⊆ {y | 0 < y.1}) {z : ℝ × ℝ} (hz : z ∈ U) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (WithLp 2 (ℝ × ℝ)),
      z ∈ e.source ∧ e.source ⊆ U ∧
      (∀ y, e y = polarMap y) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hc (y : ℝ × ℝ) : ContDiffAt ℝ ∞ polarMap y :=
    contDiff_polarMap.contDiffAt
  have hd := hasFDerivAt_polarMap z (hpos hz)
  let e0 := (hc z).toOpenPartialHomeomorph polarMap hd (by norm_num)
  let e := e0.restrOpen U hU
  have he : (e : (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) = polarMap := rfl
  refine ⟨e, ⟨(hc z).mem_toOpenPartialHomeomorph_source hd (by norm_num), hz⟩,
    (fun _ hy ↦ hy.2), (fun y ↦ congrFun he y), ?_, ?_⟩
  · rw [he]
    exact contDiff_polarMap.contDiffOn
  · intro y hy
    have hx := e.map_target hy
    have hder := hasFDerivAt_polarMap (e.symm y) (hpos hx.2)
    have hsm := hc (e.symm y)
    rw [← he] at hder hsm
    exact (e.contDiffAt_symm hy hder hsm).contDiffWithinAt

/-- In particular every point of a positive-radius bounded annulus has a
`C∞` polar inverse chart contained in that same annulus. -/
theorem exists_smooth_local_inverse_annulus {c : ℝ} {z : ℝ × ℝ}
    (hz0 : 0 < z.1) (hzc : z.1 < c) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (WithLp 2 (ℝ × ℝ)),
      z ∈ e.source ∧ e.source ⊆ {y | 0 < y.1 ∧ y.1 < c} ∧
      (∀ y, e y = polarMap y) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  exact exists_smooth_local_inverse_on
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))
    (fun _ hy ↦ hy.1) ⟨hz0, hzc⟩

end SteklovLean.PolarCoverGeometry

/-- info: 'SteklovLean.PolarCoverGeometry.polarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarCoverGeometry.polarMap

/-- info: 'SteklovLean.PolarCoverGeometry.polarLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarCoverGeometry.polarLift

/-- info: 'SteklovLean.PolarCoverGeometry.polarMap_polarLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarCoverGeometry.polarMap_polarLift

/-- info: 'SteklovLean.PolarCoverGeometry.periodic_eq_of_polarMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarCoverGeometry.periodic_eq_of_polarMap_eq

/-- info: 'SteklovLean.PolarCoverGeometry.contDiff_polarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarCoverGeometry.contDiff_polarMap

/-- info: 'SteklovLean.PolarCoverGeometry.fderiv_polarMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarCoverGeometry.fderiv_polarMap_surjective

/-- info: 'SteklovLean.PolarCoverGeometry.exists_local_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarCoverGeometry.exists_local_inverse

/-- info: 'SteklovLean.PolarCoverGeometry.exists_smooth_local_inverse_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarCoverGeometry.exists_smooth_local_inverse_annulus
