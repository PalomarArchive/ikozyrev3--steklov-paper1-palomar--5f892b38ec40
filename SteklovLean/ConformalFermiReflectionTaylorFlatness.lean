module

public import SteklovLean.ConformalFermiFiniteCollarCn
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-!
# Taylor flatness between finite-order Fermi reflections

Two finite reflections of the same source datum agree on the old half-plane.
Their difference is consequently little-o of every normal power up to the
common differentiability order at each fixed angular coordinate. This is a
pointwise seam estimate, not a uniform bound over the angular variable.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Asymptotics
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiReflectionTaylorFlatness

open SmoothHalfLineReflectionMoments
open ConformalFermiIteratedChain
open ProductHalfPlaneC1Splice
open ConformalFermiFiniteCollarCn

/-- Global Ck functions agreeing on the old half-line have identical Taylor
polynomials at zero and therefore differ by `o(u^k)` across the seam. -/
theorem littleO_of_eqOn_Iic {f g : ℝ → ℝ} (k : ℕ)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (heq : EqOn f g (Iic 0)) :
    (fun u => f u - g u) =o[𝓝 (0 : ℝ)] (fun u => u ^ k) := by
  have hderiv (j : ℕ) (hj : j ≤ k) :
      iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
    have hcongr := iteratedDerivWithin_congr (n := j) heq (show (0 : ℝ) ∈ Iic 0 by simp)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
        (hf.of_le (by exact_mod_cast hj)).contDiffAt (by simp),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
        (hg.of_le (by exact_mod_cast hj)).contDiffAt (by simp)] at hcongr
    exact hcongr
  have hTaylor (u : ℝ) :
      taylorWithinEval f k univ 0 u = taylorWithinEval g k univ 0 u := by
    simp only [taylor_within_apply, iteratedDerivWithin_univ]
    exact Finset.sum_congr rfl (fun j hj => by
      simp only [Finset.mem_range] at hj
      rw [hderiv j (by omega)])
  have hfO := taylor_isLittleO_univ (x₀ := (0 : ℝ)) hf
  have hgO := taylor_isLittleO_univ (x₀ := (0 : ℝ)) hg
  exact (hfO.sub hgO).congr
    (fun u => by rw [hTaylor u]; ring)
    (fun u => by ring)

/-- The normal-fiber version for two jointly Ck product-coordinate fields. -/
theorem jointDifference_littleO {F G : Plane → ℝ} (k : ℕ)
    (hF : ContDiff ℝ k F) (hG : ContDiff ℝ k G)
    (heq : EqOn F G left) (θ : ℝ) :
    (fun u => F (u, θ) - G (u, θ))
      =o[𝓝 (0 : ℝ)] (fun u => u ^ k) := by
  have hline : ContDiff ℝ k (fun u : ℝ => (u, θ)) :=
    (contDiff_id : ContDiff ℝ k (fun u : ℝ => u)).prodMk contDiff_const
  apply littleO_of_eqOn_Iic k (hF.comp hline) (hG.comp hline)
  intro u hu
  exact heq (show (u, θ) ∈ left by simpa [left] using hu)

/-- Every two finite reflection orders are normal-Taylor equivalent through
their common regularity order at each fixed angle. -/
theorem joinedProduct_difference_littleO
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    (n m k : ℕ) (hkn : k ≤ n) (hkm : k ≤ m) (θ : ℝ) :
    (fun u => joinedProduct n φ (u, θ) - joinedProduct m φ (u, θ))
      =o[𝓝 (0 : ℝ)] (fun u => u ^ k) := by
  have hn : ContDiff ℝ k (joinedProduct n φ) :=
    (joinedProduct_contDiff_order n (hφ.of_le (by simp))).of_le
      (by exact_mod_cast hkn)
  have hm : ContDiff ℝ k (joinedProduct m φ) :=
    (joinedProduct_contDiff_order m (hφ.of_le (by simp))).of_le
      (by exact_mod_cast hkm)
  apply jointDifference_littleO k hn hm
  intro p hp
  exact (joinedProduct_old n φ hp.1).trans
    (joinedProduct_old m φ hp.1).symm

/-- Finite-order positive cap coefficients are asymptotically compatible
through every common order in each fixed normal fiber. -/
theorem flatCapCoefficientN_difference_littleO
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (n m k : ℕ) (hkn : k ≤ n) (hkm : k ≤ m) (θ : ℝ) :
    (fun u => flatCapCoefficientN n φ ε c (u, θ) -
      flatCapCoefficientN m φ ε c (u, θ))
      =o[𝓝 (0 : ℝ)] (fun u => u ^ k) := by
  have hn : ContDiff ℝ k (flatCapCoefficientN n φ ε c) :=
    (flatCapCoefficientN_contDiff n hε hφ hpos).of_le
      (by exact_mod_cast hkn)
  have hm : ContDiff ℝ k (flatCapCoefficientN m φ ε c) :=
    (flatCapCoefficientN_contDiff m hε hφ hpos).of_le
      (by exact_mod_cast hkm)
  apply jointDifference_littleO k hn hm
  intro p hp
  have hχ : Real.smoothTransition p.1 = 0 :=
    Real.smoothTransition.zero_of_nonpos hp.1
  simp [flatCapCoefficientN, SmoothFlatCapCoefficient.coefficient,
    hχ, positiveExtensionN, joinedProduct_old n _ hp.1,
    joinedProduct_old m _ hp.1]

end SteklovLean.ConformalFermiReflectionTaylorFlatness

/-- info: 'SteklovLean.ConformalFermiReflectionTaylorFlatness.joinedProduct_difference_littleO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiReflectionTaylorFlatness.joinedProduct_difference_littleO

/-- info: 'SteklovLean.ConformalFermiReflectionTaylorFlatness.flatCapCoefficientN_difference_littleO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiReflectionTaylorFlatness.flatCapCoefficientN_difference_littleO
