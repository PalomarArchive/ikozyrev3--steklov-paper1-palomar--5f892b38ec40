module

public import SteklovLean.HigherOrderPuncturePrincipalParts

@[expose] public section

/-!
# Uniqueness of arbitrary-order puncture coefficients

A principal part bounded near the puncture has every coefficient zero.  The
proof passes to the cylinder `z = exp (-(t+iθ))`, extracts the top cosine and
sine coefficients by exponential rescaling on two rays, and descends in the
pole order.  The logarithmic base case follows by division by `t`.
-/

noncomputable section
open Filter Topology
open scoped BigOperators
namespace SteklovLean.HigherOrderPunctureCoefficientUniqueness

open HigherOrderPuncturePrincipalParts


private theorem exp_neg_mul_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)

private theorem mul_exp_neg_mul_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t * Real.exp (-a * t)) atTop (𝓝 0) := by
  have hscale : Tendsto (fun t : ℝ => a * t) atTop atTop :=
    tendsto_id.const_mul_atTop' ha
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale
  have ha0 : a ≠ 0 := ha.ne'
  have h' := h.const_mul a⁻¹
  convert h' using 1
  · funext t
    simp only [Function.comp_apply, pow_one]
    field_simp
  · simp

private theorem exp_gap_tendsto_zero {m k : ℕ} (h : m < k) :
    Tendsto (fun t : ℝ => Real.exp ((m : ℝ) * t - (k : ℝ) * t)) atTop (𝓝 0) := by
  have hneg : (m : ℝ) - (k : ℝ) < 0 := sub_neg.mpr (by exact_mod_cast h)
  apply Real.tendsto_exp_atBot.comp
  convert tendsto_id.const_mul_atTop_of_neg hneg using 1
  funext t
  simp only [id_eq]
  ring

theorem normalizedRealCylinderLimit (N : ℕ) (a : Fin (N + 1) → ℝ) (a0 : ℝ) :
    Tendsto (fun t : ℝ =>
      Real.exp (-((N + 1 : ℕ) : ℝ) * t) *
        (a0 * t + ∑ j : Fin (N + 1), a j * Real.exp (((j : ℕ) + 1 : ℝ) * t)))
      atTop (𝓝 (a (Fin.last N))) := by
  have hk : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hlog : Tendsto (fun t : ℝ =>
      Real.exp (-((N + 1 : ℕ) : ℝ) * t) * (a0 * t)) atTop (𝓝 0) := by
    have h := (mul_exp_neg_mul_tendsto_zero hk).const_mul a0
    convert h using 1
    · funext t
      ring
    · simp
  have hmodes : Tendsto (fun t : ℝ =>
      ∑ j : Fin (N + 1),
        Real.exp (-((N + 1 : ℕ) : ℝ) * t) *
          (a j * Real.exp (((j : ℕ) + 1 : ℝ) * t)))
      atTop (𝓝 (a (Fin.last N))) := by
    have hj : ∀ j : Fin (N + 1), Tendsto (fun t : ℝ =>
        Real.exp (-((N + 1 : ℕ) : ℝ) * t) *
          (a j * Real.exp (((j : ℕ) + 1 : ℝ) * t))) atTop
        (𝓝 (if j = Fin.last N then a j else 0)) := by
      intro j
      by_cases hlast : j = Fin.last N
      · subst j
        convert tendsto_const_nhds using 1
        · funext t
          simp only [if_pos rfl]
          calc
            _ = a (Fin.last N) *
                (Real.exp (-((N + 1 : ℕ) : ℝ) * t) *
                  Real.exp ((((Fin.last N : Fin (N + 1)) : ℕ) + 1 : ℝ) * t)) := by ring
            _ = a (Fin.last N) * Real.exp
                (-((N + 1 : ℕ) : ℝ) * t +
                  ((((Fin.last N : Fin (N + 1)) : ℕ) + 1 : ℝ) * t)) := by
                  rw [Real.exp_add]
            _ = a (Fin.last N) := by
              have hz : -((N + 1 : ℕ) : ℝ) * t +
                  ((((Fin.last N : Fin (N + 1)) : ℕ) + 1 : ℝ) * t) = 0 := by
                push_cast
                ring
              rw [hz, Real.exp_zero, mul_one]
      · have hjlt : (j : ℕ) + 1 < N + 1 := by
          have hjle : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.isLt
          have hjne : (j : ℕ) ≠ N := by
            intro hval
            apply hlast
            exact Fin.ext hval
          omega
        have he := exp_gap_tendsto_zero hjlt
        have he' := he.const_mul (a j)
        convert he' using 1
        · funext t
          calc
            _ = a j *
                (Real.exp (-((N + 1 : ℕ) : ℝ) * t) *
                  Real.exp (((j : ℕ) + 1 : ℝ) * t)) := by ring
            _ = a j * Real.exp
                (-((N + 1 : ℕ) : ℝ) * t + (((j : ℕ) + 1 : ℝ) * t)) := by
                  rw [Real.exp_add]
            _ = a j * Real.exp
                (((j : ℕ) + 1 : ℝ) * t - ((N + 1 : ℕ) : ℝ) * t) := by ring
            _ = a j * Real.exp
                (((j.val + 1 : ℕ) : ℝ) * t - (((N + 1 : ℕ)) : ℝ) * t) := by
                  norm_cast
        · simp [hlast]
    have hs := tendsto_finsetSum Finset.univ (fun j _ => hj j)
    simpa using hs
  have h := hlog.add hmodes
  convert h using 1
  · funext t
    rw [mul_add, Finset.mul_sum]
  · simp

theorem normalizedCylinderLimit (N : ℕ) (a b : Fin (N + 1) → ℝ) (a0 θ : ℝ) :
    Tendsto (fun t : ℝ =>
      Real.exp (-((N + 1 : ℕ) : ℝ) * t) *
        (a0 * t + ∑ j : Fin (N + 1),
          (a j * (Real.exp (((j : ℕ) + 1 : ℝ) * t) *
              Real.cos (((j : ℕ) + 1 : ℝ) * θ)) +
            b j * (Real.exp (((j : ℕ) + 1 : ℝ) * t) *
              Real.sin (((j : ℕ) + 1 : ℝ) * θ)))))
      atTop (𝓝 (a (Fin.last N) * Real.cos ((N + 1 : ℕ) * θ) +
        b (Fin.last N) * Real.sin ((N + 1 : ℕ) * θ))) := by
  let d : Fin (N + 1) → ℝ := fun j =>
    a j * Real.cos (((j : ℕ) + 1 : ℝ) * θ) +
      b j * Real.sin (((j : ℕ) + 1 : ℝ) * θ)
  have h := normalizedRealCylinderLimit N d a0
  convert h using 1
  · funext t
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    dsimp [d]
    ring
  · dsimp [d]
    norm_cast

theorem top_combination_zero (N : ℕ) (c : Fin (2 * (N + 1) + 1) → ℝ)
    (M θ : ℝ)
    (hbound : ∀ᶠ t : ℝ in atTop,
      |principalPart (N + 1) c
        (SteklovLean.HuberOssermanBridge.punctureExp
          (SteklovLean.PuncturePrincipalParts.cylinderPoint t θ))| ≤ M) :
    c (realIndex (Fin.last N)) * Real.cos ((N + 1 : ℕ) * θ) +
      c (imaginaryIndex (Fin.last N)) * Real.sin ((N + 1 : ℕ) * θ) = 0 := by
  have hk : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hscale : Tendsto (fun t : ℝ => Real.exp (-((N + 1 : ℕ) : ℝ) * t))
      atTop (𝓝 0) := exp_neg_mul_tendsto_zero hk
  have hzero : Tendsto (fun t : ℝ =>
      principalPart (N + 1) c
        (SteklovLean.HuberOssermanBridge.punctureExp
          (SteklovLean.PuncturePrincipalParts.cylinderPoint t θ)) *
        Real.exp (-((N + 1 : ℕ) : ℝ) * t)) atTop (𝓝 0) :=
    bdd_le_mul_tendsto_zero' M hbound hscale
  have htop := normalizedCylinderLimit N (fun j => c (realIndex j))
    (fun j => c (imaginaryIndex j)) (c 0) θ
  have htop' : Tendsto (fun t : ℝ =>
      Real.exp (-((N + 1 : ℕ) : ℝ) * t) *
        principalPart (N + 1) c
          (SteklovLean.HuberOssermanBridge.punctureExp
            (SteklovLean.PuncturePrincipalParts.cylinderPoint t θ)))
      atTop (𝓝 (c (realIndex (Fin.last N)) * Real.cos ((N + 1 : ℕ) * θ) +
        c (imaginaryIndex (Fin.last N)) * Real.sin ((N + 1 : ℕ) * θ))) := by
    simpa only [principalPart_punctureExp] using htop
  have hzero' : Tendsto (fun t : ℝ =>
      Real.exp (-((N + 1 : ℕ) : ℝ) * t) *
        principalPart (N + 1) c
          (SteklovLean.HuberOssermanBridge.punctureExp
            (SteklovLean.PuncturePrincipalParts.cylinderPoint t θ)))
      atTop (𝓝 0) := by
    convert hzero using 1
    funext t
    ring
  exact tendsto_nhds_unique htop' hzero'

theorem top_pair_zero (N : ℕ) (c : Fin (2 * (N + 1) + 1) → ℝ) (M : ℝ)
    (hbound : ∀ θ : ℝ, ∀ᶠ t : ℝ in atTop,
      |principalPart (N + 1) c
        (SteklovLean.HuberOssermanBridge.punctureExp
          (SteklovLean.PuncturePrincipalParts.cylinderPoint t θ))| ≤ M) :
    c (realIndex (Fin.last N)) = 0 ∧ c (imaginaryIndex (Fin.last N)) = 0 := by
  have hre := top_combination_zero N c M 0 (hbound 0)
  have hre0 : c (realIndex (Fin.last N)) = 0 := by simpa using hre
  let k : ℝ := (N + 1 : ℕ)
  have hk : k ≠ 0 := by positivity
  let θ : ℝ := Real.pi / (2 * k)
  have him := top_combination_zero N c M θ (hbound θ)
  have hangle : ((N + 1 : ℕ) : ℝ) * θ = Real.pi / 2 := by
    dsimp [θ, k]
    field_simp
  rw [hangle, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add] at him
  exact ⟨hre0, him⟩

theorem top_pair_zero_of_punctured_bound (N : ℕ)
    (c : Fin (2 * (N + 1) + 1) → ℝ) {R M : ℝ} (hR : 0 < R)
    (hbounded : ∀ z ∈ Metric.ball (0 : ℂ) R \ {0}, |principalPart (N + 1) c z| ≤ M) :
    c (realIndex (Fin.last N)) = 0 ∧ c (imaginaryIndex (Fin.last N)) = 0 := by
  apply top_pair_zero N c M
  intro θ
  have hev : ∀ᶠ t : ℝ in atTop, Real.exp (-t) < R :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (eventually_lt_nhds hR)
  filter_upwards [hev] with t ht
  apply hbounded
  constructor
  · rw [mem_ball_zero_iff,
      SteklovLean.HuberOssermanHarmonic.norm_punctureExp]
    simpa [SteklovLean.PuncturePrincipalParts.cylinderPoint] using ht
  · exact SteklovLean.HuberOssermanHarmonic.punctureExp_ne_zero _

def dropTop (N : ℕ) (c : Fin (2 * (N + 1) + 1) → ℝ) : Fin (2 * N + 1) → ℝ :=
  fun i => c ⟨i.val, by omega⟩

theorem principalPart_succ_eq_dropTop (N : ℕ)
    (c : Fin (2 * (N + 1) + 1) → ℝ)
    (hre : c (realIndex (Fin.last N)) = 0)
    (him : c (imaginaryIndex (Fin.last N)) = 0) :
    principalPart (N + 1) c = principalPart N (dropTop N c) := by
  funext z
  unfold principalPart
  rw [Fin.sum_univ_castSucc]
  simp only [hre, him, zero_mul, add_zero]
  congr 1

theorem order_zero_coefficients_eq_zero
    (c : Fin 1 → ℝ) {R M : ℝ} (hR : 0 < R)
    (hbounded : ∀ z ∈ Metric.ball (0 : ℂ) R \ {0}, |principalPart 0 c z| ≤ M) :
    c = 0 := by
  have hevR : ∀ᶠ t : ℝ in atTop, Real.exp (-t) < R :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (eventually_lt_nhds hR)
  have habs : ∀ᶠ t : ℝ in atTop, |c 0 * t| ≤ M := by
    filter_upwards [hevR] with t ht
    have hb := hbounded
      (SteklovLean.HuberOssermanBridge.punctureExp
        (SteklovLean.PuncturePrincipalParts.cylinderPoint t 0))
      (by
        constructor
        · rw [mem_ball_zero_iff,
            SteklovLean.HuberOssermanHarmonic.norm_punctureExp]
          simpa [SteklovLean.PuncturePrincipalParts.cylinderPoint] using ht
        · exact SteklovLean.HuberOssermanHarmonic.punctureExp_ne_zero _)
    simpa [principalPart_punctureExp_zero] using hb
  have hlower : ∀ᶠ t : ℝ in atTop, -M ≤ c 0 * t :=
    habs.mono fun _ h => (abs_le.mp h).1
  have hupper : ∀ᶠ t : ℝ in atTop, c 0 * t ≤ M :=
    habs.mono fun _ h => (abs_le.mp h).2
  have hzero : Tendsto (fun t : ℝ => (c 0 * t) / t) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hlower hupper tendsto_id
  have heq : (fun t : ℝ => (c 0 * t) / t) =ᶠ[atTop] fun _ => c 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp
  have hc0 : c 0 = 0 := tendsto_nhds_unique ((tendsto_congr' heq).mpr tendsto_const_nhds) hzero
  funext i
  fin_cases i
  simpa using hc0

theorem coefficients_eq_zero_of_bounded : ∀ (N : ℕ)
    (c : Fin (2 * N + 1) → ℝ) {R M : ℝ}, 0 < R →
    (∀ z ∈ Metric.ball (0 : ℂ) R \ {0}, |principalPart N c z| ≤ M) → c = 0 := by
  intro N
  induction N with
  | zero =>
      intro c R M hR hb
      simpa using order_zero_coefficients_eq_zero c hR hb
  | succ N ih =>
      intro c R M hR hb
      obtain ⟨hre, him⟩ := top_pair_zero_of_punctured_bound N c hR hb
      let d : Fin (2 * N + 1) → ℝ := dropTop N c
      have hprincipal : principalPart (N + 1) c = principalPart N d :=
        principalPart_succ_eq_dropTop N c hre him
      have hbd : ∀ z ∈ Metric.ball (0 : ℂ) R \ {0}, |principalPart N d z| ≤ M := by
        intro z hz
        rw [← hprincipal]
        exact hb z hz
      have hd : d = 0 := ih d hR hbd
      funext i
      by_cases hi : i.val < 2 * N + 1
      · let j : Fin (2 * N + 1) := ⟨i.val, hi⟩
        have hj := congrFun hd j
        change c i = 0
        change c ⟨j.val, by omega⟩ = 0 at hj
        simpa only [j] using hj
      · have hcases : i.val = 2 * N + 1 ∨ i.val = 2 * N + 2 := by omega
        rcases hcases with hreal | himag
        · have hi_eq : i = realIndex (Fin.last N) := by
            apply Fin.ext
            simpa [realIndex] using hreal
          rw [hi_eq]
          exact hre
        · have hi_eq : i = imaginaryIndex (Fin.last N) := by
            apply Fin.ext
            simpa [imaginaryIndex] using himag
          rw [hi_eq]
          exact him

/-- The coefficient vector in the paper's definition of admissibility is
unique.  If subtracting either of two principal parts leaves a bounded
remainder on the same punctured disk, then the two vectors coincide. -/
theorem coefficients_unique_of_bounded_remainders
    (N : ℕ) {u : ℂ → ℝ} (c d : Fin (2 * N + 1) → ℝ)
    {R Mc Md : ℝ} (hR : 0 < R)
    (hc : ∀ z ∈ Metric.ball (0 : ℂ) R \ {0},
      |u z - principalPart N c z| ≤ Mc)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) R \ {0},
      |u z - principalPart N d z| ≤ Md) :
    c = d := by
  apply sub_eq_zero.mp
  apply coefficients_eq_zero_of_bounded N (c - d) hR
  intro z hz
  rw [principalPart_sub]
  calc
    |principalPart N c z - principalPart N d z| =
        |(u z - principalPart N d z) - (u z - principalPart N c z)| := by ring_nf
    _ ≤ |u z - principalPart N d z| + |u z - principalPart N c z| :=
      abs_sub _ _
    _ ≤ Md + Mc := add_le_add (hd z hz) (hc z hz)

end SteklovLean.HigherOrderPunctureCoefficientUniqueness

section AxiomCheck

open SteklovLean.HigherOrderPunctureCoefficientUniqueness

/-- info: 'SteklovLean.HigherOrderPunctureCoefficientUniqueness.normalizedCylinderLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalizedCylinderLimit

/-- info: 'SteklovLean.HigherOrderPunctureCoefficientUniqueness.coefficients_eq_zero_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficients_eq_zero_of_bounded

/-- info: 'SteklovLean.HigherOrderPunctureCoefficientUniqueness.coefficients_unique_of_bounded_remainders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficients_unique_of_bounded_remainders

end AxiomCheck
