module

public import SteklovLean.ExteriorPunctureChart

@[expose] public section

/-! # The actual exponential cover through an inverse exterior chart

This uses the Euclidean WithLp cylinder carrier. The metric identity is for the
ordinary derivative of the literal composite with the constructed inverse.
-/
noncomputable section
open Set
open scoped ContDiff Topology RealInnerProductSpace
namespace SteklovLean.ExteriorCylinderCover
open ExteriorPunctureChart HuberOssermanBridge RegularEndGraph

/-- The exponential pole map, transported by the fixed Cartesian complex isometry. -/
def poleBase (p : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) :=
  baseComplex.symm (cylinderPoleCoordUncurried (WithLp.ofLp p))

/-- The actual inverse exterior chart composed with the exponential pole map. -/
def coverMap (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))) :
    WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := e.symm ∘ poleBase

/-- The pole map is smooth in the true Euclidean cylinder model. -/
theorem contDiff_poleBase : ContDiff ℝ ∞ poleBase :=
  baseComplex.symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_cylinderPoleCoordUncurried.comp
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap.contDiff)

/-- Its norm is exactly the exponential of the cylinder height. -/
theorem norm_poleBase (p : WithLp 2 (ℝ × ℝ)) :
    ‖poleBase p‖ = Real.exp (WithLp.ofLp p).1 := by
  rw [poleBase, baseComplex.symm.norm_map]
  exact norm_cylinderPoleCoord _ _

/-- Every nonzero point has a pole preimage with height equal to its log radius.
This is only a pointwise choice of angle; it asserts no global smooth argument. -/
theorem exists_poleBase {x : WithLp 2 (ℝ × ℝ)} (hx : x ≠ 0) :
    ∃ p : WithLp 2 (ℝ × ℝ), poleBase p = x ∧ (WithLp.ofLp p).1 = Real.log ‖x‖ := by
  have hz : baseComplex x ≠ 0 := by
    intro h
    apply hx
    apply baseComplex.injective
    simpa only [map_zero] using h
  let z := Complex.log (baseComplex x)
  refine ⟨WithLp.toLp 2 (z.re, z.im), ?_, ?_⟩
  · dsimp only [poleBase, WithLp.ofLp_toLp, cylinderPoleCoordUncurried, cylinderPoleCoord]
    have harg : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      rw [mul_comm, Complex.re_add_im]
    rw [harg, Complex.exp_log hz, baseComplex.symm_apply_apply]
  · change (Complex.log (baseComplex x)).re = _
    rw [Complex.log_re, baseComplex.norm_map]

/-- The inverse composite retains the actual angular period. -/
theorem coverMap_add_two_pi
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))) (t θ : ℝ) :
    coverMap e (WithLp.toLp 2 (t, θ + 2 * Real.pi)) =
      coverMap e (WithLp.toLp 2 (t, θ)) := by
  dsimp only [coverMap, Function.comp_apply, poleBase, WithLp.ofLp_toLp,
    cylinderPoleCoordUncurried]
  rw [cylinderPoleCoord_add_two_pi]

/-- C2 regularity holds on the full inverse image of the exterior target. -/
theorem contDiffOn_coverMap
    {e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))}
    (hci : ContDiffOn ℝ 2 e.symm e.target) :
    ContDiffOn ℝ 2 (coverMap e) (poleBase ⁻¹' e.target) :=
  hci.comp (contDiff_poleBase.of_le (by norm_num)).contDiffOn (fun _ h ↦ h)

private theorem inner_pole_derivative (p a b : WithLp 2 (ℝ × ℝ)) :
    inner ℝ (fderiv ℝ poleBase p a) (fderiv ℝ poleBase p b) =
      Real.exp (2 * (WithLp.ofLp p).1) * inner ℝ a b := by
  let c : WithLp 2 (ℝ × ℝ) → ℂ := cylinderPoleCoordUncurried ∘ WithLp.ofLp
  have hc : DifferentiableAt ℝ c p :=
    (contDiff_cylinderPoleCoordUncurried.comp
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap.contDiff).differentiable
        (by norm_num) p
  have hd := baseComplex.symm.toContinuousLinearEquiv.hasFDerivAt.comp p hc.hasFDerivAt
  have hd' := hd.congr_of_eventuallyEq (f₁ := poleBase)
    (Filter.Eventually.of_forall (fun _ ↦ rfl))
  rw [hd'.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change inner ℝ (baseComplex.symm (fderiv ℝ c p a)) (baseComplex.symm (fderiv ℝ c p b)) = _
  rw [baseComplex.symm.inner_map_map]
  have hm := conformalFactorAt_inner_eq_mul_inner'
    (HuberOssermanConformal.conformalAt_cylinderPoleCoordUncurried_model p) a b
  rw [HuberOssermanConformal.conformalFactorAt_cylinderPoleCoordUncurried_model] at hm
  exact hm

/-- The genuine inverse differential transfers the original graph metric to the
cylinder, with the explicit quotient factor. No inverse derivative is postulated. -/
theorem graph_metric_coverMap
    {e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))}
    (hce : ContDiffOn ℝ 2 e e.source) (hci : ContDiffOn ℝ 2 e.symm e.target)
    {p : WithLp 2 (ℝ × ℝ)} (hp : poleBase p ∈ e.target)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hm : ∀ a b : WithLp 2 (ℝ × ℝ),
      inner ℝ (fderiv ℝ e (coverMap e p) a) (fderiv ℝ e (coverMap e p) b) =
        c * graphPullbackMetric (fderiv ℝ f (coverMap e p)) a b)
    (a b : WithLp 2 (ℝ × ℝ)) :
    graphPullbackMetric (fderiv ℝ f (coverMap e p))
      (fderiv ℝ (coverMap e) p a) (fderiv ℝ (coverMap e) p b) =
        (Real.exp (2 * (WithLp.ofLp p).1) / c) * inner ℝ a b := by
  have hU : IsOpen (poleBase ⁻¹' e.target) := e.open_target.preimage contDiff_poleBase.continuous
  have hphi : DifferentiableAt ℝ (coverMap e) p :=
    ((contDiffOn_coverMap hci).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have he : DifferentiableAt ℝ e (coverMap e p) :=
    (hce.contDiffAt (e.open_source.mem_nhds (e.symm.map_source hp))).differentiableAt (by norm_num)
  have heq : (e ∘ coverMap e) =ᶠ[𝓝 p] poleBase := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact e.right_inv hq
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p he hphi] at hd
  have hda := congrArg (fun L ↦ L a) hd
  have hdb := congrArg (fun L ↦ L b) hd
  have h := hm (fderiv ℝ (coverMap e) p a) (fderiv ℝ (coverMap e) p b)
  change inner ℝ ((fderiv ℝ e (coverMap e p)).comp (fderiv ℝ (coverMap e) p) a)
    ((fderiv ℝ e (coverMap e p)).comp (fderiv ℝ (coverMap e) p) b) = _ at h
  rw [hda, hdb, inner_pole_derivative] at h
  apply mul_left_cancel₀ hc
  rw [← h]
  field_simp

end SteklovLean.ExteriorCylinderCover

/-- info: 'SteklovLean.ExteriorCylinderCover.poleBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderCover.poleBase

/-- info: 'SteklovLean.ExteriorCylinderCover.coverMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderCover.coverMap

/-- info: 'SteklovLean.ExteriorCylinderCover.contDiff_poleBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderCover.contDiff_poleBase

/-- info: 'SteklovLean.ExteriorCylinderCover.norm_poleBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderCover.norm_poleBase

/-- info: 'SteklovLean.ExteriorCylinderCover.exists_poleBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderCover.exists_poleBase

/-- info: 'SteklovLean.ExteriorCylinderCover.coverMap_add_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderCover.coverMap_add_two_pi

/-- info: 'SteklovLean.ExteriorCylinderCover.contDiffOn_coverMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderCover.contDiffOn_coverMap

/-- info: 'SteklovLean.ExteriorCylinderCover.graph_metric_coverMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderCover.graph_metric_coverMap
