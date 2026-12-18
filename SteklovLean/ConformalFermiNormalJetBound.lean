module

public import SteklovLean.ConformalFermiFiniteJetDiagonal
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-!
# Normal derivatives as evaluations of full Fermi jets

An angular fiber of a jointly smooth product-coordinate function is the
composition of a translation with the normal-axis linear isometry. Its
ordinary iterated derivative is the full Fréchet jet evaluated on unit
normal vectors. This identifies the derivative controlled in one-variable
Taylor estimates with the full jets already formalized for reflections.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace SteklovLean.ConformalFermiNormalJetBound

open ProductHalfPlaneC1Splice
open SmoothHalfLineReflectionMoments
open ConformalFermiIteratedChain
open ConformalFermiFiniteCollarCn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normalCLM : ℝ →L[ℝ] Plane :=
  (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)

@[simp] theorem normalCLM_apply (u : ℝ) : normalCLM u = (u, 0) := rfl

theorem normalFiber_iteratedDeriv {n : ℕ} {H : Plane → E} (hH : ContDiff ℝ n H)
    (r : ℕ) (hr : r ≤ n) (θ u : ℝ) :
    iteratedDeriv r (fun v : ℝ => H (v, θ)) u =
      iteratedFDeriv ℝ r H (u, θ) (fun _ : Fin r => (1, 0)) := by
  let a : Plane := (0, θ)
  have hshift : ContDiff ℝ n (fun p : Plane => H (p + a)) :=
    hH.comp (contDiff_id.add contDiff_const)
  have hchain := normalCLM.iteratedFDeriv_comp_right (i := r)
    hshift u (by exact_mod_cast hr)
  have htrans := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := H)
    r a (normalCLM u)
  have heq : (fun v : ℝ => H (v, θ)) =
      ((fun p : Plane => H (p + a)) ∘ normalCLM) := by
    funext v
    simp [a, normalCLM]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [heq]
  rw [hchain, htrans]
  simp [a, ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- The normal-fiber r-th derivative is bounded by the operator norm of
the full r-th Fréchet jet at the same product-coordinate point. -/
theorem norm_normalFiber_iteratedDeriv_le
    {n : ℕ} {H : Plane → E} (hH : ContDiff ℝ n H)
    (r : ℕ) (hr : r ≤ n) (θ u : ℝ) :
    ‖iteratedDeriv r (fun v : ℝ => H (v, θ)) u‖ ≤
      ‖iteratedFDeriv ℝ r H (u, θ)‖ := by
  rw [normalFiber_iteratedDeriv hH r hr θ u]
  have h := (iteratedFDeriv ℝ r H (u, θ)).le_opNorm
    (fun _ : Fin r => (1, 0))
  simpa [Prod.norm_def] using h

/-- Every fixed-order normal derivative is uniformly bounded on the unit
normal strip over an arbitrary compact angular set. -/
theorem compactAngular_normalJet_bound
    {n : ℕ} {H : Plane → E} (hH : ContDiff ℝ n H)
    (r : ℕ) (hr : r ≤ n) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ K,
        ‖iteratedDeriv r (fun v : ℝ => H (v, θ)) u‖ ≤ C := by
  have hcont : Continuous (iteratedFDeriv ℝ r H) :=
    hH.continuous_iteratedFDeriv (by exact_mod_cast hr)
  have hS : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C₀, hC₀⟩ := (hS.image hcont).isBounded.exists_norm_le
  let C := max C₀ 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro u hu θ hθ
  calc
    ‖iteratedDeriv r (fun v : ℝ => H (v, θ)) u‖ ≤
        ‖iteratedFDeriv ℝ r H (u, θ)‖ :=
      norm_normalFiber_iteratedDeriv_le hH r hr θ u
    _ ≤ C₀ := hC₀ _ ⟨(u, θ), ⟨hu, hθ⟩, rfl⟩
    _ ≤ C := le_max_left _ _

/-- A jointly C^(q+1) function vanishing on the old half-plane has a
uniform normal Taylor bound of order q+1 over any compact angular set. -/
theorem compactAngular_taylor_bound_of_eqOn_zero
    {H : Plane → E} (q : ℕ)
    (hH : ContDiff ℝ (q + 1) H)
    (hzero : EqOn H (fun _ => 0) left)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ K,
        ‖H (u, θ)‖ ≤ C * u ^ (q + 1) / (Nat.factorial q : ℝ) := by
  obtain ⟨C, hC₀, hC⟩ := compactAngular_normalJet_bound hH
    (q + 1) le_rfl hK
  refine ⟨C, hC₀, ?_⟩
  intro u hu θ hθ
  let F : ℝ → E := fun v => H (v, θ)
  have hline : ContDiff ℝ (q + 1) (fun v : ℝ => (v, θ)) :=
    (contDiff_id : ContDiff ℝ (q + 1) (fun v : ℝ => v)).prodMk contDiff_const
  have hF : ContDiff ℝ (q + 1) F := hH.comp hline
  have hFzero : EqOn F (fun _ => 0) (Iic 0) := by
    intro v hv
    exact hzero (by simpa [left] using hv)
  have hJ (j : ℕ) (hj : j ≤ q) : iteratedDeriv j F 0 = 0 := by
    have hFc : ContDiffAt ℝ j F 0 :=
      (hF.of_le (by exact_mod_cast (show j ≤ q + 1 by omega))).contDiffAt
    have h := iteratedDerivWithin_congr (n := j) hFzero
      (show (0 : ℝ) ∈ Iic 0 by simp)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hFc (by simp)] at h
    simpa using h
  have hTaylor (x : ℝ) : taylorWithinEval F q (Icc 0 1) 0 x = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hjq : j ≤ q := by
      simp only [Finset.mem_range] at hj
      omega
    have hFc : ContDiffAt ℝ j F 0 :=
      (hF.of_le (by exact_mod_cast (show j ≤ q + 1 by omega))).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      hFc (by simp), hJ j hjq]
    simp
  have hB (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (q + 1) F (Icc 0 1) y‖ ≤ C := by
    rw [iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num)) hF.contDiffAt hy]
    exact hC y hy θ hθ
  have hT := taylor_mean_remainder_bound (n := q) (a := (0 : ℝ))
    (b := (1 : ℝ)) (x := u) (by norm_num) hF.contDiffOn hu hB
  simpa [F, hTaylor u] using hT

/-- Matching on the old half-plane gives a higher-power uniform normal
bound for the difference of any selected full Fréchet jet. -/
theorem compactAngular_fullJet_taylor_bound_of_eqOn_left
    {f g : Plane → ℝ} (k q : ℕ)
    (hf : ContDiff ℝ (k + q + 1) f)
    (hg : ContDiff ℝ (k + q + 1) g)
    (heq : EqOn f g left)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ k f (u, θ) -
          iteratedFDeriv ℝ k g (u, θ)‖ ≤
          C * u ^ (q + 1) / (Nat.factorial q : ℝ) := by
  have hD₁ : ContDiff ℝ (q + 1) (iteratedFDeriv ℝ k f) :=
    hf.iteratedFDeriv_right (by
      show (q + 1 : ℕ∞ω) + k ≤ (k + q + 1 : ℕ∞ω)
      simp [add_comm, add_assoc])
  have hD₂ : ContDiff ℝ (q + 1) (iteratedFDeriv ℝ k g) :=
    hg.iteratedFDeriv_right (by
      show (q + 1 : ℕ∞ω) + k ≤ (k + q + 1 : ℕ∞ω)
      simp [add_comm, add_assoc])
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hzero : EqOn
      (fun p : Plane => iteratedFDeriv ℝ k f p - iteratedFDeriv ℝ k g p)
      (fun _ => 0) left := by
    intro p hp
    have h := iteratedFDerivWithin_congr (𝕜 := ℝ) heq hp k
    have hk : (k : ℕ∞ω) ≤ (k + q + 1 : ℕ∞ω) := by
      exact_mod_cast (show k ≤ k + q + 1 by omega)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hUL
        (hf.of_le hk).contDiffAt hp,
      iteratedFDerivWithin_eq_iteratedFDeriv hUL
        (hg.of_le hk).contDiffAt hp] at h
    exact sub_eq_zero.mpr h
  exact compactAngular_taylor_bound_of_eqOn_zero q
    (hD₁.sub hD₂) hzero hK

/-- Any two sufficiently high finite reflection orders agree to an
arbitrarily prescribed normal power, uniformly in angle on compact sets
and in operator norm of the selected full Fréchet jet. -/
theorem finiteReflections_uniform_highPower
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    (n m k q : ℕ) (hkn : k + q + 1 ≤ n) (hkm : k + q + 1 ≤ m)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ k (joinedProduct n φ) (u, θ) -
          iteratedFDeriv ℝ k (joinedProduct m φ) (u, θ)‖ ≤
          C * u ^ (q + 1) / (Nat.factorial q : ℝ) := by
  have hn : ContDiff ℝ (k + q + 1) (joinedProduct n φ) :=
    (joinedProduct_contDiff_order n (hφ.of_le (by simp))).of_le
      (by exact_mod_cast hkn)
  have hm : ContDiff ℝ (k + q + 1) (joinedProduct m φ) :=
    (joinedProduct_contDiff_order m (hφ.of_le (by simp))).of_le
      (by exact_mod_cast hkm)
  apply compactAngular_fullJet_taylor_bound_of_eqOn_left k q hn hm ?_ hK
  intro p hp
  exact (joinedProduct_old n φ hp.1).trans
    (joinedProduct_old m φ hp.1).symm

/-- The positive finite-order flat-cap coefficients satisfy the same
compact-angular higher-power full-jet estimate. -/
theorem finiteCapCoefficients_uniform_highPower
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (n m k q : ℕ) (hkn : k + q + 1 ≤ n) (hkm : k + q + 1 ≤ m)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ k (flatCapCoefficientN n φ ε c) (u, θ) -
          iteratedFDeriv ℝ k (flatCapCoefficientN m φ ε c) (u, θ)‖ ≤
          C * u ^ (q + 1) / (Nat.factorial q : ℝ) := by
  have hn : ContDiff ℝ (k + q + 1) (flatCapCoefficientN n φ ε c) :=
    (flatCapCoefficientN_contDiff n hε hφ hpos).of_le
      (by exact_mod_cast hkn)
  have hm : ContDiff ℝ (k + q + 1) (flatCapCoefficientN m φ ε c) :=
    (flatCapCoefficientN_contDiff m hε hφ hpos).of_le
      (by exact_mod_cast hkm)
  apply compactAngular_fullJet_taylor_bound_of_eqOn_left k q hn hm ?_ hK
  intro p hp
  have hχ : Real.smoothTransition p.1 = 0 :=
    Real.smoothTransition.zero_of_nonpos hp.1
  simp [flatCapCoefficientN, SmoothFlatCapCoefficient.coefficient,
    hχ, positiveExtensionN, joinedProduct_old n _ hp.1,
    joinedProduct_old m _ hp.1]

end SteklovLean.ConformalFermiNormalJetBound

/-- info: 'SteklovLean.ConformalFermiNormalJetBound.normalFiber_iteratedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiNormalJetBound.normalFiber_iteratedDeriv

/-- info: 'SteklovLean.ConformalFermiNormalJetBound.norm_normalFiber_iteratedDeriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiNormalJetBound.norm_normalFiber_iteratedDeriv_le

/-- info: 'SteklovLean.ConformalFermiNormalJetBound.compactAngular_normalJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiNormalJetBound.compactAngular_normalJet_bound

/-- info: 'SteklovLean.ConformalFermiNormalJetBound.compactAngular_taylor_bound_of_eqOn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiNormalJetBound.compactAngular_taylor_bound_of_eqOn_zero

/-- info: 'SteklovLean.ConformalFermiNormalJetBound.compactAngular_fullJet_taylor_bound_of_eqOn_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiNormalJetBound.compactAngular_fullJet_taylor_bound_of_eqOn_left

/-- info: 'SteklovLean.ConformalFermiNormalJetBound.finiteReflections_uniform_highPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiNormalJetBound.finiteReflections_uniform_highPower

/-- info: 'SteklovLean.ConformalFermiNormalJetBound.finiteCapCoefficients_uniform_highPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiNormalJetBound.finiteCapCoefficients_uniform_highPower
