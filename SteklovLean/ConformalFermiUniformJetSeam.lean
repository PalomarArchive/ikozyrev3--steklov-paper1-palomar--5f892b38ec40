module

public import SteklovLean.ConformalFermiReflectionTaylorFlatness
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Uniform seam control over a compact angular interval

Continuity of a joint full-jet field implies uniform convergence of its
normal fibers on any compact set of angles. Applied to two finite Fermi
reflections this gives uniform convergence to zero of every common full
Fréchet jet difference at the seam. No rate in the normal variable is claimed.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiUniformJetSeam

open ProductHalfPlaneC1Splice
open SmoothHalfLineReflectionMoments
open ConformalFermiIteratedChain
open ConformalFermiFiniteCollarCn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A jointly continuous field converges uniformly over every compact set
of angular parameters as its normal coordinate approaches zero. -/
theorem continuous_uniform_seam {H : Plane → E} (hH : Continuous H)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformly
      (fun u : ℝ => fun θ : K => H (u, θ.1))
      (fun θ : K => H (0, θ.1)) (𝓝 (0 : ℝ)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hpair : Continuous (fun p : ℝ × K => (p.1, (p.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact Continuous.tendstoUniformly _ (hH.comp hpair) 0

/-- A jointly C1 field has a compact-angular uniform normal Lipschitz
bound on the unit strip. This quantitative estimate is the input for
summable corrections between finite reflection orders. -/
theorem compactAngular_normal_lipschitz {H : Plane → E}
    (hH : ContDiff ℝ 1 H) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ K,
      ‖H (u, θ) - H (0, θ)‖ ≤ C * |u| := by
  let S : Set Plane := Icc (0 : ℝ) 1 ×ˢ K
  have hS : IsCompact S := isCompact_Icc.prod hK
  have hD : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by norm_num)
  obtain ⟨C₀, hC₀⟩ := (hS.image hD).isBounded.exists_norm_le
  let C := max C₀ 0
  have hbound (p : Plane) (hp : p ∈ S) : ‖fderiv ℝ H p‖ ≤ C :=
    (hC₀ _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  refine ⟨C, le_max_right _ _, ?_⟩
  intro u hu θ hθ
  let L : Set Plane := Icc (0 : ℝ) 1 ×ˢ ({θ} : Set ℝ)
  have hconv : Convex ℝ L :=
    (convex_Icc (0 : ℝ) 1).prod (convex_singleton θ)
  have hboundL (p : Plane) (hp : p ∈ L) : ‖fderiv ℝ H p‖ ≤ C := by
    apply hbound p
    exact ⟨hp.1, by simpa only [mem_singleton_iff] using hp.2 ▸ hθ⟩
  have hx : (0, θ) ∈ L := by simp [L]
  have hy : (u, θ) ∈ L := by simp [L, hu]
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hH.differentiable_one p) hboundL hx hy
  simpa [Prod.norm_def, abs_of_nonneg hu.1, max_eq_left hu.1] using h

/-- Two globally Ck functions equal on the old half-plane have full k-th
Fréchet differentials whose difference tends to zero uniformly over any
compact set of seam angles. -/
theorem uniform_iteratedFDeriv_difference_of_eqOn_left
    {f g : Plane → ℝ} (k : ℕ)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (heq : EqOn f g left)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformly
      (fun u : ℝ => fun θ : K =>
        iteratedFDeriv ℝ k f (u, θ.1) - iteratedFDeriv ℝ k g (u, θ.1))
      (fun _ : K => 0) (𝓝 (0 : ℝ)) := by
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hseam (θ : ℝ) :
      iteratedFDeriv ℝ k f (0, θ) = iteratedFDeriv ℝ k g (0, θ) := by
    have hp : (0, θ) ∈ left := by simp [left]
    have h := iteratedFDerivWithin_congr (𝕜 := ℝ) heq hp k
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hUL hf.contDiffAt hp,
      iteratedFDerivWithin_eq_iteratedFDeriv hUL hg.contDiffAt hp] at h
    exact h
  have hH : Continuous (fun p : Plane =>
      iteratedFDeriv ℝ k f p - iteratedFDeriv ℝ k g p) :=
    hf.continuous_iteratedFDeriv'.sub hg.continuous_iteratedFDeriv'
  have h := continuous_uniform_seam hH hK
  simpa only [hseam, sub_self] using h

/-- One extra joint derivative gives a uniform linear modulus for the full
k-th jet difference over every compact angular set. -/
theorem uniform_iteratedFDeriv_linearBound_of_eqOn_left
    {f g : Plane → ℝ} (k : ℕ)
    (hf : ContDiff ℝ (k + 1) f) (hg : ContDiff ℝ (k + 1) g)
    (heq : EqOn f g left)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ K,
      ‖iteratedFDeriv ℝ k f (u, θ) -
        iteratedFDeriv ℝ k g (u, θ)‖ ≤ C * |u| := by
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hseam (θ : ℝ) :
      iteratedFDeriv ℝ k f (0, θ) = iteratedFDeriv ℝ k g (0, θ) := by
    have hp : (0, θ) ∈ left := by simp [left]
    have h := iteratedFDerivWithin_congr (𝕜 := ℝ) heq hp k
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hUL
        (hf.of_le (by exact_mod_cast Nat.le_add_right k 1)).contDiffAt hp,
      iteratedFDerivWithin_eq_iteratedFDeriv hUL
        (hg.of_le (by exact_mod_cast Nat.le_add_right k 1)).contDiffAt hp] at h
    exact h
  have hD₁ : ContDiff ℝ 1 (iteratedFDeriv ℝ k f) :=
    hf.iteratedFDeriv_right (by simp [add_comm])
  have hD₂ : ContDiff ℝ 1 (iteratedFDeriv ℝ k g) :=
    hg.iteratedFDeriv_right (by simp [add_comm])
  obtain ⟨C, hC, hbound⟩ := compactAngular_normal_lipschitz
    (hD₁.sub hD₂) hK
  refine ⟨C, hC, ?_⟩
  intro u hu θ hθ
  simpa [hseam θ] using hbound u hu θ hθ

/-- Every common full-jet difference between two separately chosen finite
reflections tends to zero uniformly over a compact angular set. -/
theorem finiteReflections_uniform_jet_seam
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    (n m k : ℕ) (hkn : k ≤ n) (hkm : k ≤ m)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformly
      (fun u : ℝ => fun θ : K =>
        iteratedFDeriv ℝ k (joinedProduct n φ) (u, θ.1) -
          iteratedFDeriv ℝ k (joinedProduct m φ) (u, θ.1))
      (fun _ : K => 0) (𝓝 (0 : ℝ)) := by
  have hn : ContDiff ℝ k (joinedProduct n φ) :=
    (joinedProduct_contDiff_order n (hφ.of_le (by simp))).of_le
      (by exact_mod_cast hkn)
  have hm : ContDiff ℝ k (joinedProduct m φ) :=
    (joinedProduct_contDiff_order m (hφ.of_le (by simp))).of_le
      (by exact_mod_cast hkm)
  apply uniform_iteratedFDeriv_difference_of_eqOn_left k hn hm ?_ hK
  intro p hp
  exact (joinedProduct_old n φ hp.1).trans
    (joinedProduct_old m φ hp.1).symm

/-- Quantitative compact-angular full-jet compatibility of finite Fermi
reflections. The constant depends on both chosen finite orders and K. -/
theorem finiteReflections_uniform_jet_linearBound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    (n m k : ℕ) (hkn : k + 1 ≤ n) (hkm : k + 1 ≤ m)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ K,
      ‖iteratedFDeriv ℝ k (joinedProduct n φ) (u, θ) -
        iteratedFDeriv ℝ k (joinedProduct m φ) (u, θ)‖ ≤ C * |u| := by
  have hn : ContDiff ℝ (k + 1) (joinedProduct n φ) :=
    (joinedProduct_contDiff_order n (hφ.of_le (by simp))).of_le
      (by exact_mod_cast hkn)
  have hm : ContDiff ℝ (k + 1) (joinedProduct m φ) :=
    (joinedProduct_contDiff_order m (hφ.of_le (by simp))).of_le
      (by exact_mod_cast hkm)
  apply uniform_iteratedFDeriv_linearBound_of_eqOn_left k hn hm ?_ hK
  intro p hp
  exact (joinedProduct_old n φ hp.1).trans
    (joinedProduct_old m φ hp.1).symm

/-- The same compact-angular uniform seam control holds for the positive
flat-cap coefficients of every two finite orders. -/
theorem finiteCapCoefficients_uniform_jet_seam
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (n m k : ℕ) (hkn : k ≤ n) (hkm : k ≤ m)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformly
      (fun u : ℝ => fun θ : K =>
        iteratedFDeriv ℝ k (flatCapCoefficientN n φ ε c) (u, θ.1) -
          iteratedFDeriv ℝ k (flatCapCoefficientN m φ ε c) (u, θ.1))
      (fun _ : K => 0) (𝓝 (0 : ℝ)) := by
  have hn : ContDiff ℝ k (flatCapCoefficientN n φ ε c) :=
    (flatCapCoefficientN_contDiff n hε hφ hpos).of_le
      (by exact_mod_cast hkn)
  have hm : ContDiff ℝ k (flatCapCoefficientN m φ ε c) :=
    (flatCapCoefficientN_contDiff m hε hφ hpos).of_le
      (by exact_mod_cast hkm)
  apply uniform_iteratedFDeriv_difference_of_eqOn_left k hn hm ?_ hK
  intro p hp
  have hχ : Real.smoothTransition p.1 = 0 :=
    Real.smoothTransition.zero_of_nonpos hp.1
  simp [flatCapCoefficientN, SmoothFlatCapCoefficient.coefficient,
    hχ, positiveExtensionN, joinedProduct_old n _ hp.1,
    joinedProduct_old m _ hp.1]

/-- A uniform linear seam bound for every common full jet of the positive
finite-order cap coefficients. -/
theorem finiteCapCoefficients_uniform_jet_linearBound
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (n m k : ℕ) (hkn : k + 1 ≤ n) (hkm : k + 1 ≤ m)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ K,
      ‖iteratedFDeriv ℝ k (flatCapCoefficientN n φ ε c) (u, θ) -
        iteratedFDeriv ℝ k (flatCapCoefficientN m φ ε c) (u, θ)‖ ≤ C * |u| := by
  have hn : ContDiff ℝ (k + 1) (flatCapCoefficientN n φ ε c) :=
    (flatCapCoefficientN_contDiff n hε hφ hpos).of_le
      (by exact_mod_cast hkn)
  have hm : ContDiff ℝ (k + 1) (flatCapCoefficientN m φ ε c) :=
    (flatCapCoefficientN_contDiff m hε hφ hpos).of_le
      (by exact_mod_cast hkm)
  apply uniform_iteratedFDeriv_linearBound_of_eqOn_left k hn hm ?_ hK
  intro p hp
  have hχ : Real.smoothTransition p.1 = 0 :=
    Real.smoothTransition.zero_of_nonpos hp.1
  simp [flatCapCoefficientN, SmoothFlatCapCoefficient.coefficient,
    hχ, positiveExtensionN, joinedProduct_old n _ hp.1,
    joinedProduct_old m _ hp.1]

end SteklovLean.ConformalFermiUniformJetSeam

/-- info: 'SteklovLean.ConformalFermiUniformJetSeam.finiteReflections_uniform_jet_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiUniformJetSeam.finiteReflections_uniform_jet_seam

/-- info: 'SteklovLean.ConformalFermiUniformJetSeam.finiteReflections_uniform_jet_linearBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiUniformJetSeam.finiteReflections_uniform_jet_linearBound

/-- info: 'SteklovLean.ConformalFermiUniformJetSeam.finiteCapCoefficients_uniform_jet_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiUniformJetSeam.finiteCapCoefficients_uniform_jet_seam

/-- info: 'SteklovLean.ConformalFermiUniformJetSeam.finiteCapCoefficients_uniform_jet_linearBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiUniformJetSeam.finiteCapCoefficients_uniform_jet_linearBound
