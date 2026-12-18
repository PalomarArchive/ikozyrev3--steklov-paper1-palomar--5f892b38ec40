module

public import SteklovLean.PlanarLevelSetUniqueContinuation

@[expose] public section

/-! # Continuation across the boundary of a Euclidean coordinate zero ball

The defining sphere is expressed by the sum of coordinate squares, despite
Plane carrying the maximum norm. Its noncritical energy is proved from the
actual positive-definite coefficient and positive sphere radius.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.PlanarZeroBallContinuation
open PlanarFluxReflection (Plane)
open PlanarDivergenceProduct (energy)
open HalfSpaceRellichStress (rderiv)
open PlanarLevelSetPhase (radiusSq)

/-- Differential of the squared Euclidean coordinate radius. -/
theorem hasFDerivAt_radiusSq (o x : Plane) : HasFDerivAt (radiusSq o)
    ((2 * (x.1 - o.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * (x.2 - o.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const o.1).pow 2
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const o.2).pow 2
  convert! h1.add h2 using 1; simp

def spherePhase (o : Plane) (R : ℝ) (x : Plane) : ℝ := R ^ 2 - radiusSq o x

theorem contDiff_spherePhase (o : Plane) (R : ℝ) : ContDiff ℝ ∞ (spherePhase o R) :=
  contDiff_const.sub (PlanarLevelSetPhase.contDiff_radiusSq o)

theorem normal_jet (o x : Plane) (R : ℝ) :
    rderiv (spherePhase o R) 0 x = -2 * (x.1 - o.1) ∧
    rderiv (spherePhase o R) 1 x = -2 * (x.2 - o.2) := by
  have hd : HasFDerivAt (spherePhase o R)
      (-((2 * (x.1 - o.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * (x.2 - o.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
    convert! (hasFDerivAt_radiusSq o x).const_sub (R ^ 2) using 1
  simp [rderiv, hd.fderiv, neg_mul]

/-- Sphere noncriticality follows from positive radius and the sphere equation. -/
theorem energy_pos_on_sphere (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (o p : Plane) {R : ℝ} (hR : 0 < R) (hp : radiusSq o p = R ^ 2)
    (hA : (A p).PosDef) : 0 < energy A (spherePhase o R) (spherePhase o R) p := by
  rw [PlanarWeightedEllipticity.energy_eq_quadratic]
  have hn : (fun i ↦ rderiv (spherePhase o R) i p) ≠ 0 := by
    intro hz
    have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    rw [(normal_jet o p R).1] at h0
    rw [(normal_jet o p R).2] at h1
    change -2 * (p.1 - o.1) = 0 at h0
    change -2 * (p.2 - o.2) = 0 at h1
    have he0 : p.1 - o.1 = 0 := by linarith
    have he1 : p.2 - o.2 = 0 := by linarith
    simp only [radiusSq, he0, he1, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hp
    nlinarith [sq_pos_of_pos hR]
  have h := hA.dotProduct_mulVec_pos hn
  simpa only [PlanarUniformEllipticity.quadratic, dotProduct, Matrix.mulVec,
    Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc] using h

/-- A solution zero in a coordinate Euclidean ball has a zero germ at every
sphere point belonging to its elliptic regularity domain. The ball need not
be supplied with a smooth boundary chart or a ready noncriticality proof. -/
theorem eventually_eq_zero {U : Set Plane} (hU : IsOpen U) {p : Plane} (hp : p ∈ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {w : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hpos : ∀ x ∈ U, (A x).PosDef) (hw : ContDiffOn ℝ 2 w U)
    (heq : ∀ x ∈ U, PlanarZeroExtensionEquation.divergence A w x = 0)
    (o : Plane) {R : ℝ} (hR : 0 < R) (hsphere : radiusSq o p = R ^ 2)
    (hzero : ∀ x ∈ U, radiusSq o x < R ^ 2 → w x = 0) : w =ᶠ[𝓝 p] 0 := by
  apply PlanarLevelSetUniqueContinuation.eventually_eq_zero hU hp hA hpos hw heq
    (spherePhase o R) ((contDiff_spherePhase o R).of_le (by norm_num))
  · simp [spherePhase, hsphere]
  · exact energy_pos_on_sphere A o p hR hsphere (hpos p hp)
  · intro x hx hf
    apply hzero x hx
    change 0 < R ^ 2 - radiusSq o x at hf
    linarith

end SteklovLean.PlanarZeroBallContinuation

/-- info: 'SteklovLean.PlanarZeroBallContinuation.eventually_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarZeroBallContinuation.eventually_eq_zero
