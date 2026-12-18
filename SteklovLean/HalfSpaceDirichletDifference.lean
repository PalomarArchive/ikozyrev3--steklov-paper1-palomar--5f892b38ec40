module

public import SteklovLean.HalfSpaceTangentialTranslation

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped ContDiff Topology
namespace SteklovLean.HalfSpaceDirichletDifference
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation

/-- Signed tangential difference on the actual half-plane. -/
def difference (f : CoordinatePlane → ℝ) (a : ℝ) (x : CoordinatePlane) : ℝ :=
  (f (tangentShift a x) - f x) / a

/-- Tangential differences preserve global smoothness for every fixed step,
including the zero step used only as a formal test parameter. -/
theorem difference_contDiff {f : CoordinatePlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : ℝ) : ContDiff ℝ ∞ (difference f a) := by
  have hs : ContDiff ℝ ∞ (f ∘ tangentShift a) :=
    hf.comp (contDiff_id.add contDiff_const)
  exact (hs.sub hf).div_const a

/-- Fixed tangential differences preserve the true half-plane L2 class. -/
theorem memLp {f : CoordinatePlane → ℝ} (hf : MemLp f 2 (volume.restrict upperHalfPlane)) (a : ℝ) :
    MemLp (difference f a) 2 (volume.restrict upperHalfPlane) := by
  change MemLp (fun x ↦ (f (tangentShift a x) - f x) / a) 2 (volume.restrict upperHalfPlane)
  simpa only [difference, div_eq_mul_inv, mul_comm, Pi.sub_apply, Function.comp_apply] using
    (((hf.comp_measurePreserving (tangentShift_upper_measurePreserving a)).sub hf).const_mul a⁻¹)

/-- Tangential differences retain literal homogeneous Dirichlet values. -/
theorem boundary_zero {f : CoordinatePlane → ℝ} (hf : ∀ t, f (boundaryPoint t) = 0) (a t : ℝ) :
    difference f a (boundaryPoint t) = 0 := by
  simp only [difference, tangentShift_boundary, hf, sub_self, zero_div]

/-- Cutoff-weighted backward differences of forward tangential differences
are still compact C1 functions with zero literal boundary. No second regularity is used. -/
theorem test_admissible {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 1 f upperHalfPlane) (hfc : HasCompactSupport f)
    (hf0 : ∀ t, f (boundaryPoint t) = 0)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η) (a : ℝ) :
    let φ := difference (fun x ↦ (η x)^2 * difference f a x) (-a)
    ContDiffOn ℝ 1 φ upperHalfPlane ∧ HasCompactSupport φ ∧
      ∀ t, φ (boundaryPoint t) = 0 := by
  have hreg (g : CoordinatePlane → ℝ) (hg : ContDiffOn ℝ 1 g upperHalfPlane) (s : ℝ) :
      ContDiffOn ℝ 1 (difference g s) upperHalfPlane := by
    have hs : ContDiffOn ℝ 1 (g ∘ tangentShift s) upperHalfPlane :=
      hg.comp ((contDiff_id.add contDiff_const).contDiffOn) (by
        intro x hx
        simpa [tangentShift, upperHalfPlane, boundaryPoint] using hx)
    exact (hs.sub hg).div_const s
  have hcompact (g : CoordinatePlane → ℝ) (hg : HasCompactSupport g) (s : ℝ) :
      HasCompactSupport (difference g s) := by
    have hc := ((hg.comp_homeomorph (Homeomorph.addRight (boundaryPoint s))).sub hg).mul_right
      (f' := fun _ ↦ s⁻¹)
    change HasCompactSupport (fun x ↦ (g (tangentShift s x) - g x) / s)
    change HasCompactSupport (fun x ↦ (g (tangentShift s x) - g x) * s⁻¹) at hc
    simpa only [div_eq_mul_inv] using hc
  refine ⟨hreg _ ((hη.contDiffOn.pow 2).mul (hreg f hf a)) (-a),
    hcompact _ ((hcompact f hfc a).mul_left (f := fun x ↦ (η x)^2)) (-a), ?_⟩
  apply boundary_zero
  intro t
  rw [boundary_zero hf0, mul_zero]

end SteklovLean.HalfSpaceDirichletDifference

/-- info: 'SteklovLean.HalfSpaceDirichletDifference.memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletDifference.memLp

/-- info: 'SteklovLean.HalfSpaceDirichletDifference.difference_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletDifference.difference_contDiff

/-- info: 'SteklovLean.HalfSpaceDirichletDifference.boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletDifference.boundary_zero

/-- info: 'SteklovLean.HalfSpaceDirichletDifference.test_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletDifference.test_admissible
