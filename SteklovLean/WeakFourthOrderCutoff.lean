module

public import SteklovLean.WeakThirdOrderCutoff
public import SteklovLean.WeakLocalCutoffGlobal
public import SteklovLean.WeakJetSobolevH4

@[expose] public section

/-!
# Compact localization of a local weak fourth-order jet

This file extends `WeakThirdOrderCutoff` by one derivative.  Its explicit
fourth slot is the full ordered Leibniz formula, and therefore remains tied
to the same scalar rather than introducing an unrelated Sobolev function.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace SteklovLean.WeakFourthOrderCutoff

open WeakDeriv WeakThirdOrderCutoff

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

public def d1 (ψ : E → ℝ) (w : Fin 2 → E) (i : Fin 2) (x : E) : ℝ :=
  fderiv ℝ ψ x (w i)

public def d2 (ψ : E → ℝ) (w : Fin 2 → E) (i k : Fin 2) (x : E) : ℝ :=
  fderiv ℝ (d1 ψ w i) x (w k)

public def d3 (ψ : E → ℝ) (w : Fin 2 → E)
    (i k l : Fin 2) (x : E) : ℝ :=
  fderiv ℝ (d2 ψ w i k) x (w l)

public def d4 (ψ : E → ℝ) (w : Fin 2 → E)
    (i k l m : Fin 2) (x : E) : ℝ :=
  fderiv ℝ (d3 ψ w i k l) x (w m)

/-- The full ordered fourth Leibniz reading. -/
def fourth (ψ f : E → ℝ) (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (Q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (w : Fin 2 → E) (j k i m : Fin 2) (x : E) : ℝ :=
  (((ψ x * Q j k i m x + J j k i x * d1 ψ w m x) +
      (d1 ψ w i x * J j k m x + H j k x * d2 ψ w i m x)) +
    ((d1 ψ w k x * J j i m x + H j i x * d2 ψ w k m x) +
      (G j x * d3 ψ w k i m x + d2 ψ w k i x * H j m x))) +
  (((d1 ψ w j x * J k i m x + H k i x * d2 ψ w j m x) +
      (G k x * d3 ψ w j i m x + d2 ψ w j i x * H k m x)) +
    ((d2 ψ w j k x * H i m x + G i x * d3 ψ w j k m x) +
      (f x * d4 ψ w j k i m x + d3 ψ w j k i x * G m x)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Outside the cutoff support the fourth Leibniz reading vanishes. -/
theorem fourth_eq_zero_of_notMem_tsupport
    {ψ f : E → ℝ} (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (Q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (w : Fin 2 → E) {x : E} (hx : x ∉ tsupport ψ)
    (j k i m : Fin 2) :
    fourth ψ f G H J Q w j k i m x = 0 := by
  have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hd1 (a : Fin 2) : d1 ψ w a x = 0 := by
    have hD : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp [d1, hD]
  have hd2 (a b : Fin 2) : d2 ψ w a b x = 0 := by
    have hs : tsupport (d1 ψ w a) ⊆ tsupport ψ := by
      exact EuclideanClosable.tsupport_fderiv_apply_subset (w a)
    have hD : fderiv ℝ (d1 ψ w a) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hs h))
    simp [d2, hD]
  have hd3 (a b c : Fin 2) : d3 ψ w a b c x = 0 := by
    have hs1 : tsupport (d1 ψ w a) ⊆ tsupport ψ :=
      EuclideanClosable.tsupport_fderiv_apply_subset (w a)
    have hs2 : tsupport (d2 ψ w a b) ⊆ tsupport ψ :=
      (EuclideanClosable.tsupport_fderiv_apply_subset (w b)).trans hs1
    have hD : fderiv ℝ (d2 ψ w a b) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hs2 h))
    simp [d3, hD]
  have hd4 (a b c d : Fin 2) : d4 ψ w a b c d x = 0 := by
    have hs1 : tsupport (d1 ψ w a) ⊆ tsupport ψ :=
      EuclideanClosable.tsupport_fderiv_apply_subset (w a)
    have hs2 : tsupport (d2 ψ w a b) ⊆ tsupport ψ :=
      (EuclideanClosable.tsupport_fderiv_apply_subset (w b)).trans hs1
    have hs3 : tsupport (d3 ψ w a b c) ⊆ tsupport ψ :=
      (EuclideanClosable.tsupport_fderiv_apply_subset (w c)).trans hs2
    have hD : fderiv ℝ (d3 ψ w a b c) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hs3 h))
    simp [d4, hD]
  simp [fourth, h0, hd1, hd2, hd3, hd4]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a cutoff plateau the fourth slot is the original fourth reading. -/
theorem fourth_eq_of_eventually_one
    {ψ f : E → ℝ} (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (Q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (w : Fin 2 → E) {x : E}
    (hψ : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) (j k i m : Fin 2) :
    fourth ψ f G H J Q w j k i m x = Q j k i m x := by
  have hd1 (a : Fin 2) : d1 ψ w a =ᶠ[𝓝 x] 0 := by
    filter_upwards [hψ.eventuallyEq_nhds] with y hy
    have hD : fderiv ℝ ψ y = 0 := by simpa using hy.fderiv_eq
    simp [d1, hD]
  have hd2 (a b : Fin 2) : d2 ψ w a b =ᶠ[𝓝 x] 0 := by
    filter_upwards [(hd1 a).eventuallyEq_nhds] with y hy
    have hD : fderiv ℝ (d1 ψ w a) y = 0 := by simpa using hy.fderiv_eq
    simp [d2, hD]
  have hd3 (a b c : Fin 2) : d3 ψ w a b c =ᶠ[𝓝 x] 0 := by
    filter_upwards [(hd2 a b).eventuallyEq_nhds] with y hy
    have hD : fderiv ℝ (d2 ψ w a b) y = 0 := by simpa using hy.fderiv_eq
    simp [d3, hD]
  have hd4 (a b c d : Fin 2) : d4 ψ w a b c d x = 0 := by
    have hD : fderiv ℝ (d3 ψ w a b c) x = 0 := by
      simpa using (hd3 a b c).fderiv_eq (𝕜 := ℝ)
    simp [d4, hD]
  have hd10 (a : Fin 2) : d1 ψ w a x = 0 := (hd1 a).eq_of_nhds
  have hd20 (a b : Fin 2) : d2 ψ w a b x = 0 := (hd2 a b).eq_of_nhds
  have hd30 (a b c : Fin 2) : d3 ψ w a b c x = 0 :=
    (hd3 a b c).eq_of_nhds
  simp [fourth, hψ.eq_of_nhds, hd10, hd20, hd30, hd4]

private theorem mul_right_smooth_global
    {U : Set E} {a da χ : E → ℝ} {v : E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ a da v U)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) :
    MemLp (fun x ↦ a x * χ x) 2 μ ∧
      MemLp (fun x ↦ da x * χ x + a x * fderiv ℝ χ x v) 2 μ ∧
      HasWeakLineDerivAt μ (fun x ↦ a x * χ x)
        (fun x ↦ da x * χ x + a x * fderiv ℝ χ x v) v := by
  obtain ⟨h0, h1, hw⟩ := H.mul_smooth_global hχ hχc hχU
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_comm] using h0
  · simpa only [mul_comm] using h1
  · exact hw.congr
      (.of_forall fun _ ↦ by ring)
      (.of_forall fun _ ↦ by ring)

/-- A local weak fourth jet becomes a compact global weak fourth jet after
multiplication by a smooth cutoff supported in its local domain. -/
theorem exists_global_jet
    {V : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ V)
    {f : E → ℝ} (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (Q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (w : Fin 2 → E)
    (hf : MemLp f 2 μ) (hG : ∀ j, MemLp (G j) 2 μ)
    (hH : ∀ j k, MemLp (H j k) 2 μ)
    (hfirst : ∀ j, HasWeakLineDerivAt μ f (G j) (w j))
    (hsecond : ∀ j k, HasWeakLineDerivAt μ (G j) (H j k) (w k))
    (hthird : ∀ j k i,
      HasWeakLineDerivAtOnLocallyL2 μ (H j k) (J j k i) (w i) V)
    (hfourth : ∀ j k i m,
      HasWeakLineDerivAtOnLocallyL2 μ (J j k i) (Q j k i m) (w m) V) :
    let F := value ψ f
    let P := first ψ f G w
    let S := second ψ f G H w
    let T := third ψ f G H J w
    let R := fourth ψ f G H J Q w
    MemLp F 2 μ ∧
      (∀ j, MemLp (P j) 2 μ ∧ HasWeakLineDerivAt μ F (P j) (w j)) ∧
      (∀ j k, MemLp (S j k) 2 μ ∧
        HasWeakLineDerivAt μ (P j) (S j k) (w k)) ∧
      (∀ j k i, MemLp (T j k i) 2 μ ∧
        HasWeakLineDerivAt μ (S j k) (T j k i) (w i)) ∧
      ∀ j k i m, MemLp (R j k i m) 2 μ ∧
        HasWeakLineDerivAt μ (T j k i) (R j k i m) (w m) := by
  dsimp only
  obtain ⟨hF, hP, hS, hT⟩ := WeakThirdOrderCutoff.exists_global_jet
    ψ hψ hψc hψV G H J w hf hG hH hfirst hsecond hthird
  refine ⟨hF, hP, hS, hT, ?_⟩
  intro j k i m
  have hd1 (a : Fin 2) : ContDiff ℝ ∞ (d1 ψ w a) := by
    change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ ψ x (w a))
    exact (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hd2 (a b : Fin 2) : ContDiff ℝ ∞ (d2 ψ w a b) := by
    change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (d1 ψ w a) x (w b))
    exact ((hd1 a).fderiv_right (by simp)).clm_apply contDiff_const
  have hd3 (a b c : Fin 2) : ContDiff ℝ ∞ (d3 ψ w a b c) := by
    change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (d2 ψ w a b) x (w c))
    exact ((hd2 a b).fderiv_right (by simp)).clm_apply contDiff_const
  have hd1c (a : Fin 2) : HasCompactSupport (d1 ψ w a) := by
    change HasCompactSupport (fun x ↦ fderiv ℝ ψ x (w a))
    exact hψc.fderiv_apply ℝ (w a)
  have hd2c (a b : Fin 2) : HasCompactSupport (d2 ψ w a b) := by
    change HasCompactSupport (fun x ↦ fderiv ℝ (d1 ψ w a) x (w b))
    exact (hd1c a).fderiv_apply ℝ (w b)
  have hd3c (a b c : Fin 2) : HasCompactSupport (d3 ψ w a b c) := by
    change HasCompactSupport (fun x ↦ fderiv ℝ (d2 ψ w a b) x (w c))
    exact (hd2c a b).fderiv_apply ℝ (w c)
  have hd1V (a : Fin 2) : tsupport (d1 ψ w a) ⊆ V :=
    (EuclideanClosable.tsupport_fderiv_apply_subset (w a)).trans hψV
  have hA0 := mul_right_smooth_global (hfourth j k i m)
    hψ hψc hψV
  have hA1 := mul_right_smooth_global (hthird j k m)
    (hd1 i) (hd1c i) (hd1V i)
  have hB0 := mul_right_smooth_global (hthird j i m)
    (hd1 k) (hd1c k) (hd1V k)
  have hB1 := mul_right_smooth_global
    ((hsecond j m).toOnLocallyL2 (hG j) (hH j m))
    (hd2 k i) (hd2c k i) (subset_univ _)
  have hC0 := mul_right_smooth_global (hthird k i m)
    (hd1 j) (hd1c j) (hd1V j)
  have hC1 := mul_right_smooth_global
    ((hsecond k m).toOnLocallyL2 (hG k) (hH k m))
    (hd2 j i) (hd2c j i) (subset_univ _)
  have hD0 := mul_right_smooth_global
    ((hsecond i m).toOnLocallyL2 (hG i) (hH i m))
    (hd2 j k) (hd2c j k) (subset_univ _)
  have hD1 := mul_right_smooth_global
    ((hfirst m).toOnLocallyL2 hf (hG m))
    (hd3 j k i) (hd3c j k i) (subset_univ _)
  let t0 : E → ℝ := fun x ↦ ψ x * J j k i x
  let t1 : E → ℝ := fun x ↦ H j k x * d1 ψ w i x
  let t2 : E → ℝ := fun x ↦ d1 ψ w k x * H j i x
  let t3 : E → ℝ := fun x ↦ G j x * d2 ψ w k i x
  let t4 : E → ℝ := fun x ↦ d1 ψ w j x * H k i x
  let t5 : E → ℝ := fun x ↦ G k x * d2 ψ w j i x
  let t6 : E → ℝ := fun x ↦ d2 ψ w j k x * G i x
  let t7 : E → ℝ := fun x ↦ f x * d3 ψ w j k i x
  let u0 : E → ℝ := fun x ↦
    ψ x * Q j k i m x + J j k i x * d1 ψ w m x
  let u1 : E → ℝ := fun x ↦
    d1 ψ w i x * J j k m x + H j k x * d2 ψ w i m x
  let u2 : E → ℝ := fun x ↦
    d1 ψ w k x * J j i m x + H j i x * d2 ψ w k m x
  let u3 : E → ℝ := fun x ↦
    G j x * d3 ψ w k i m x + d2 ψ w k i x * H j m x
  let u4 : E → ℝ := fun x ↦
    d1 ψ w j x * J k i m x + H k i x * d2 ψ w j m x
  let u5 : E → ℝ := fun x ↦
    G k x * d3 ψ w j i m x + d2 ψ w j i x * H k m x
  let u6 : E → ℝ := fun x ↦
    d2 ψ w j k x * H i m x + G i x * d3 ψ w j k m x
  let u7 : E → ℝ := fun x ↦
    f x * d4 ψ w j k i m x + d3 ψ w j k i x * G m x
  have hp0 : MemLp t0 2 μ ∧ MemLp u0 2 μ ∧
      HasWeakLineDerivAt μ t0 u0 (w m) := by
    refine ⟨(memLp_congr_ae (.of_forall fun x ↦ by simp [t0]; ring)).mp hA0.1,
      (memLp_congr_ae (.of_forall fun x ↦ by simp [u0, d1]; ring)).mp hA0.2.1, ?_⟩
    exact hA0.2.2.congr
      (.of_forall fun x ↦ by simp [t0]; ring)
      (.of_forall fun x ↦ by simp [u0, d1]; ring)
  have hp1 : MemLp t1 2 μ ∧ MemLp u1 2 μ ∧
      HasWeakLineDerivAt μ t1 u1 (w m) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [t1, mul_comm] using hA1.1
    · simpa only [u1, d1, d2, mul_comm] using hA1.2.1
    · exact hA1.2.2.congr (.of_forall fun _ ↦ by simp [t1])
        (.of_forall fun _ ↦ by simp [u1, d1, d2]; ring)
  have hp2 : MemLp t2 2 μ ∧ MemLp u2 2 μ ∧
      HasWeakLineDerivAt μ t2 u2 (w m) := by
    simpa only [t2, u2, d1, d2, mul_comm] using hB0
  have hp3 : MemLp t3 2 μ ∧ MemLp u3 2 μ ∧
      HasWeakLineDerivAt μ t3 u3 (w m) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [t3] using hB1.1
    · exact (memLp_congr_ae (.of_forall fun x ↦ by
        simp [u3, d2, d3]
        ring)).mp hB1.2.1
    · exact hB1.2.2.congr (.of_forall fun _ ↦ rfl)
        (.of_forall fun _ ↦ by simp [u3, d2, d3]; ring)
  have hp4 : MemLp t4 2 μ ∧ MemLp u4 2 μ ∧
      HasWeakLineDerivAt μ t4 u4 (w m) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [t4, mul_comm] using hC0.1
    · simpa only [u4, d1, d2, mul_comm] using hC0.2.1
    · exact hC0.2.2.congr (.of_forall fun _ ↦ by simp [t4, mul_comm])
        (.of_forall fun _ ↦ by simp [u4, d1, d2]; ring)
  have hp5 : MemLp t5 2 μ ∧ MemLp u5 2 μ ∧
      HasWeakLineDerivAt μ t5 u5 (w m) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [t5] using hC1.1
    · exact (memLp_congr_ae (.of_forall fun x ↦ by
        simp [u5, d2, d3]
        ring)).mp hC1.2.1
    · exact hC1.2.2.congr (.of_forall fun _ ↦ rfl)
        (.of_forall fun _ ↦ by simp [u5, d2, d3]; ring)
  have hp6 : MemLp t6 2 μ ∧ MemLp u6 2 μ ∧
      HasWeakLineDerivAt μ t6 u6 (w m) := by
    simpa only [t6, u6, d2, d3, mul_comm] using hD0
  have hp7 : MemLp t7 2 μ ∧ MemLp u7 2 μ ∧
      HasWeakLineDerivAt μ t7 u7 (w m) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [t7] using hD1.1
    · exact (memLp_congr_ae (.of_forall fun x ↦ by
        simp [u7, d3, d4]
        ring)).mp hD1.2.1
    · exact hD1.2.2.congr (.of_forall fun _ ↦ rfl)
        (.of_forall fun _ ↦ by simp [u7, d3, d4]; ring)
  have hadd (A B dA dB : E → ℝ)
      (hA : MemLp A 2 μ ∧ MemLp dA 2 μ ∧ HasWeakLineDerivAt μ A dA (w m))
      (hB : MemLp B 2 μ ∧ MemLp dB 2 μ ∧ HasWeakLineDerivAt μ B dB (w m)) :
      MemLp (A + B) 2 μ ∧ MemLp (dA + dB) 2 μ ∧
        HasWeakLineDerivAt μ (A + B) (dA + dB) (w m) := by
    exact ⟨hA.1.add hB.1, hA.2.1.add hB.2.1,
      ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
        hA.2.2 hB.2.2 hA.1 hB.1 hA.2.1 hB.2.1⟩
  have h01 := hadd t0 t1 u0 u1 hp0 hp1
  have h012 := hadd (t0 + t1) t2 (u0 + u1) u2 h01 hp2
  have h0123 := hadd (t0 + t1 + t2) t3 (u0 + u1 + u2) u3 h012 hp3
  have h01234 := hadd (t0 + t1 + t2 + t3) t4
    (u0 + u1 + u2 + u3) u4 h0123 hp4
  have h012345 := hadd (t0 + t1 + t2 + t3 + t4) t5
    (u0 + u1 + u2 + u3 + u4) u5 h01234 hp5
  have h0123456 := hadd (t0 + t1 + t2 + t3 + t4 + t5) t6
    (u0 + u1 + u2 + u3 + u4 + u5) u6 h012345 hp6
  have hall := hadd (t0 + t1 + t2 + t3 + t4 + t5 + t6) t7
    (u0 + u1 + u2 + u3 + u4 + u5 + u6) u7 h0123456 hp7
  have hd1e (a : Fin 2) : d1 ψ w a = fun x ↦ fderiv ℝ ψ x (w a) := rfl
  have hd2e (a b : Fin 2) : d2 ψ w a b =
      fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (w a)) x (w b) := rfl
  have hd3e (a b c : Fin 2) : d3 ψ w a b c =
      fun x ↦ fderiv ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ψ z (w a)) y (w b)) x (w c) := rfl
  refine ⟨?_, ?_⟩
  · exact (memLp_congr_ae (.of_forall fun x ↦ by
      simp [fourth, u0, u1, u2, u3, u4, u5, u6, u7]
      ring_nf)).mp hall.2.1
  · exact hall.2.2.congr
      (.of_forall fun x ↦ by
        dsimp [t0, t1, t2, t3, t4, t5, t6, t7,
          WeakThirdOrderCutoff.third]
        simp only [hd1e, hd2e, hd3e]
        ring)
      (.of_forall fun x ↦ by
        dsimp [fourth, u0, u1, u2, u3, u4, u5, u6, u7, d1, d2, d3, d4]
        ring)

/-- A local weak fourth jet, localized by a compact smooth cutoff, has a
global `C²` representative.  This is the direct interface consumed by the
second interior elliptic bootstrap. -/
theorem exists_contDiff_two_ae_of_local_weak_jet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {V : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ V)
    {f : E → ℝ} (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (Q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (hf : MemLp f 2 (volume : Measure E))
    (hG : ∀ j, MemLp (G j) 2 volume)
    (hH : ∀ j k, MemLp (H j k) 2 volume)
    (hfirst : ∀ j, HasWeakLineDerivAt volume f (G j) (b j))
    (hsecond : ∀ j k, HasWeakLineDerivAt volume (G j) (H j k) (b k))
    (hthird : ∀ j k i,
      HasWeakLineDerivAtOnLocallyL2 volume (H j k) (J j k i) (b i) V)
    (hfourth : ∀ j k i m,
      HasWeakLineDerivAtOnLocallyL2 volume (J j k i) (Q j k i m) (b m) V) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ value ψ f =ᵐ[volume] u := by
  obtain ⟨hF, hP, hS, hT, hR⟩ := exists_global_jet
    ψ hψ hψc hψV G H J Q b hf hG hH hfirst hsecond hthird hfourth
  apply WeakJetSobolevH4.exists_contDiff_two_ae_of_compact_weak_jet b
    hF (fun i ↦ (hP i).1) (fun i k ↦ (hS i k).1)
      (fun i k l ↦ (hT i k l).1) (fun i k l m ↦ (hR i k l m).1)
      hψc
  · exact .of_forall fun x hx ↦ by
      have hz := jet_eq_zero_of_notMem_tsupport (f := f) G H J b hx
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2,
        fun i k l m ↦ fourth_eq_zero_of_notMem_tsupport G H J Q b hx i k l m⟩
  · exact fun i ↦ (hP i).2
  · exact fun i k ↦ (hS i k).2
  · exact fun i k l ↦ (hT i k l).2
  · exact fun i k l m ↦ (hR i k l m).2

/-- Linear transport version of the local `C²` bridge.  It moves a local
fourth jet from an arbitrary two-dimensional Haar coordinate model to a
Euclidean plane with an orthonormal basis before applying the finite
`H⁴ → C²` theorem. -/
theorem exists_contDiff_two_ae_of_local_weak_jet_linear
    {S F : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [MeasureSpace S] [BorelSpace S]
    [(volume : Measure S).IsAddHaarMeasure]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : S ≃L[ℝ] F) (b : OrthonormalBasis (Fin 2) ℝ F)
    (v : Fin 2 → S) (hv : ∀ i, L (v i) = b i)
    {V : Set S} (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ L '' V)
    {f : S → ℝ} (g : Fin 2 → S → ℝ)
    (h : Fin 2 → Fin 2 → S → ℝ)
    (j : Fin 2 → Fin 2 → Fin 2 → S → ℝ)
    (q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → S → ℝ)
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hh : ∀ i k, MemLp (h i k) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (g i) (v i))
    (hsecond : ∀ i k,
      HasWeakLineDerivAt volume (g i) (h i k) (v k))
    (hthird : ∀ i k l,
      HasWeakLineDerivAtOnLocallyL2 volume (h i k) (j i k l) (v l) V)
    (hfourth : ∀ i k l m,
      HasWeakLineDerivAtOnLocallyL2 volume (j i k l) (q i k l m) (v m) V) :
    ∃ r : F → ℝ, ContDiff ℝ 2 r ∧
      value ψ (f ∘ L.symm) =ᵐ[volume] r := by
  let tf : F → ℝ := f ∘ L.symm
  let tg : Fin 2 → F → ℝ := fun i ↦ g i ∘ L.symm
  let th : Fin 2 → Fin 2 → F → ℝ := fun i k ↦ h i k ∘ L.symm
  let tj : Fin 2 → Fin 2 → Fin 2 → F → ℝ :=
    fun i k l ↦ j i k l ∘ L.symm
  let tq : Fin 2 → Fin 2 → Fin 2 → Fin 2 → F → ℝ :=
    fun i k l m ↦ q i k l m ∘ L.symm
  have transportMemLp {a : S → ℝ} (ha : MemLp a 2 volume) :
      MemLp (a ∘ L.symm) 2 (volume : Measure F) := by
    have hs : MemLp a 2 ((volume : Measure S).restrict Set.univ) := by
      simpa only [Measure.restrict_univ] using ha
    have ht := (AffineRestrictedIntegration.memLp
      (volume : Measure S) (volume : Measure F) L 0 Set.univ a 2).mp hs
    have hA : AffineHaarWeakTransport.affine L 0 = L.toHomeomorph := by
      ext x
      simp only [AffineHaarWeakTransport.affine_apply, add_zero,
        ContinuousLinearEquiv.coe_toHomeomorph]
    rw [hA] at ht
    rw [Set.image_univ, L.toHomeomorph.surjective.range_eq,
      Measure.restrict_univ] at ht
    exact ht
  have htf : MemLp tf 2 volume := transportMemLp hf
  have htg : ∀ i, MemLp (tg i) 2 volume := fun i ↦ transportMemLp (hg i)
  have hth : ∀ i k, MemLp (th i k) 2 volume :=
    fun i k ↦ transportMemLp (hh i k)
  have htfirst (i : Fin 2) :
      HasWeakLineDerivAt volume tf (tg i) (b i) := by
    have H := AffineHaarWeakTransport.weakLine_affine
      (volume : Measure S) (volume : Measure F) L 0
        ((hfirst i).toOn (U := Set.univ))
    rw [hv i] at H
    have hA : AffineHaarWeakTransport.affine L 0 = L.toHomeomorph := by
      ext x
      simp only [AffineHaarWeakTransport.affine_apply, add_zero,
        ContinuousLinearEquiv.coe_toHomeomorph]
    rw [hA] at H
    have himage : L.toHomeomorph '' (Set.univ : Set S) = Set.univ := by
      rw [Set.image_univ, L.toHomeomorph.surjective.range_eq]
    rw [himage] at H
    have hsymm : (L.toHomeomorph.symm : F → S) = L.symm := rfl
    rw [hsymm] at H
    intro φ hφ hφc
    simpa only [tf, tg] using H φ hφ hφc (subset_univ _)
  have htsecond (i k : Fin 2) :
      HasWeakLineDerivAt volume (tg i) (th i k) (b k) := by
    have H := AffineHaarWeakTransport.weakLine_affine
      (volume : Measure S) (volume : Measure F) L 0
        ((hsecond i k).toOn (U := Set.univ))
    rw [hv k] at H
    have hA : AffineHaarWeakTransport.affine L 0 = L.toHomeomorph := by
      ext x
      simp only [AffineHaarWeakTransport.affine_apply, add_zero,
        ContinuousLinearEquiv.coe_toHomeomorph]
    rw [hA] at H
    have himage : L.toHomeomorph '' (Set.univ : Set S) = Set.univ := by
      rw [Set.image_univ, L.toHomeomorph.surjective.range_eq]
    rw [himage] at H
    have hsymm : (L.toHomeomorph.symm : F → S) = L.symm := rfl
    rw [hsymm] at H
    intro φ hφ hφc
    simpa only [tg, th] using H φ hφ hφc (subset_univ _)
  have htthird (i k l : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume (th i k) (tj i k l) (b l)
        (L '' V) := by
    have H := LinearWeakHarmonicTransport.weak_graph
      (volume : Measure S) (volume : Measure F) L (hthird i k l)
    rw [hv l] at H
    simpa only [th, tj] using H
  have htfourth (i k l m : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume (tj i k l) (tq i k l m) (b m)
        (L '' V) := by
    have H := LinearWeakHarmonicTransport.weak_graph
      (volume : Measure S) (volume : Measure F) L (hfourth i k l m)
    rw [hv m] at H
    simpa only [tj, tq] using H
  exact exists_contDiff_two_ae_of_local_weak_jet b ψ hψ hψc hψV
    tg th tj tq htf htg hth htfirst htsecond htthird htfourth

end SteklovLean.WeakFourthOrderCutoff

section AxiomCheck

/-- info: 'SteklovLean.WeakFourthOrderCutoff.fourth_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFourthOrderCutoff.fourth_eq_zero_of_notMem_tsupport

/-- info: 'SteklovLean.WeakFourthOrderCutoff.fourth_eq_of_eventually_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFourthOrderCutoff.fourth_eq_of_eventually_one

/-- info: 'SteklovLean.WeakFourthOrderCutoff.exists_global_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFourthOrderCutoff.exists_global_jet

/-- info: 'SteklovLean.WeakFourthOrderCutoff.exists_contDiff_two_ae_of_local_weak_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFourthOrderCutoff.exists_contDiff_two_ae_of_local_weak_jet

/-- info: 'SteklovLean.WeakFourthOrderCutoff.exists_contDiff_two_ae_of_local_weak_jet_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFourthOrderCutoff.exists_contDiff_two_ae_of_local_weak_jet_linear

end AxiomCheck
