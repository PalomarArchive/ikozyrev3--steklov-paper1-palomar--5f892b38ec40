module

public import SteklovLean.WeakLocalCutoffGlobal

@[expose] public section

/-!
# Compact localization of a local weak third-order jet

The first variable-coefficient bootstrap gives third derivatives only on an
inner patch.  This module applies a further compact cutoff and packages the
ordinary Leibniz formulas into a global `L²` weak jet through order three.
That is the form needed to apply the same interior estimate at the next
order.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace SteklovLean.WeakThirdOrderCutoff

open WeakDeriv

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Zeroth cutoff representative. -/
def value (ψ f : E → ℝ) (x : E) : ℝ := ψ x * f x

/-- First cutoff representative. -/
def first (ψ f : E → ℝ) (G : Fin 2 → E → ℝ)
    (w : Fin 2 → E) (j : Fin 2) (x : E) : ℝ :=
  ψ x * G j x + f x * fderiv ℝ ψ x (w j)

/-- Ordered second cutoff representative. -/
def second (ψ f : E → ℝ) (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ) (w : Fin 2 → E)
    (j k : Fin 2) (x : E) : ℝ :=
  ψ x * H j k x +
    fderiv ℝ ψ x (w k) * G j x +
    fderiv ℝ ψ x (w j) * G k x +
    fderiv ℝ (fun y ↦ fderiv ℝ ψ y (w j)) x (w k) * f x

/-- Ordered third cutoff representative. -/
def third (ψ f : E → ℝ) (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (w : Fin 2 → E) (j k i : Fin 2) (x : E) : ℝ :=
  (ψ x * J j k i x + H j k x * fderiv ℝ ψ x (w i)) +
  (fderiv ℝ ψ x (w k) * H j i x +
    G j x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (w k)) x (w i)) +
  (fderiv ℝ ψ x (w j) * H k i x +
    G k x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (w j)) x (w i)) +
  (fderiv ℝ (fun y ↦ fderiv ℝ ψ y (w j)) x (w k) * G i x +
    f x * fderiv ℝ
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ψ z (w j)) y (w k)) x (w i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a plateau of the cutoff, all four cutoff representatives agree
literally with the original weak jet. -/
theorem jet_eq_of_eventually_one
    {ψ f : E → ℝ} (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (w : Fin 2 → E) {x : E} (hψ : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    value ψ f x = f x ∧
      (∀ j, first ψ f G w j x = G j x) ∧
      (∀ j k, second ψ f G H w j k x = H j k x) ∧
      ∀ j k i, third ψ f G H J w j k i x = J j k i x := by
  have hd (j : Fin 2) :
      (fun y ↦ fderiv ℝ ψ y (w j)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hψ.eventuallyEq_nhds] with y hy
    have he : fderiv ℝ ψ y = 0 := by simpa using hy.fderiv_eq
    simp only [he, zero_apply]
  have hdd (j k : Fin 2) :
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ψ z (w j)) y (w k)) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [(hd j).eventuallyEq_nhds] with y hy
    have he : fderiv ℝ (fun z ↦ fderiv ℝ ψ z (w j)) y = 0 := by
      simpa using hy.fderiv_eq
    simp only [he, zero_apply]
  have hd0 (j : Fin 2) : fderiv ℝ ψ x (w j) = 0 := (hd j).eq_of_nhds
  have hdd0 (j k : Fin 2) :
      fderiv ℝ (fun z ↦ fderiv ℝ ψ z (w j)) x (w k) = 0 :=
    (hdd j k).eq_of_nhds
  have hddd0 (j k i : Fin 2) :
      fderiv ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ψ z (w j)) y (w k)) x (w i) = 0 := by
    have he : fderiv ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ψ z (w j)) y (w k)) x = 0 :=
      by simpa using ((hdd j k).fderiv_eq (𝕜 := ℝ))
    rw [he]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [value, hψ.eq_of_nhds, one_mul]
  · intro j
    simp only [first, hψ.eq_of_nhds, hd0, one_mul, mul_zero, add_zero]
  · intro j k
    simp only [second, hψ.eq_of_nhds, hd0, hdd0, one_mul, zero_mul,
      add_zero]
  · intro j k i
    simp only [third, hψ.eq_of_nhds, hd0, hdd0, hddd0, one_mul, mul_zero,
      zero_mul, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- All cutoff-jet readings vanish outside the topological support of the
cutoff.  This supplies the common compact support needed by the tempered
distribution realization of a weak third jet. -/
theorem jet_eq_zero_of_notMem_tsupport
    {ψ f : E → ℝ} (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (w : Fin 2 → E) {x : E} (hx : x ∉ tsupport ψ) :
    value ψ f x = 0 ∧
      (∀ i, first ψ f G w i x = 0) ∧
      (∀ i k, second ψ f G H w i k x = 0) ∧
      ∀ i k q, third ψ f G H J w i k q x = 0 := by
  have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hd (i : Fin 2) : fderiv ℝ ψ x (w i) = 0 := by
    have hD : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp only [hD, zero_apply]
  have hxd (i : Fin 2) : x ∉ tsupport (fun y ↦ fderiv ℝ ψ y (w i)) :=
    fun h ↦ hx (EuclideanClosable.tsupport_fderiv_apply_subset (w i) h)
  have hdd (i k : Fin 2) :
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y (w i)) x (w k) = 0 := by
    have hD : fderiv ℝ (fun y ↦ fderiv ℝ ψ y (w i)) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (hxd i)
    simp only [hD, zero_apply]
  have hxdd (i k : Fin 2) :
      x ∉ tsupport (fun y ↦
        fderiv ℝ (fun z ↦ fderiv ℝ ψ z (w i)) y (w k)) :=
    fun h ↦ hxd i (EuclideanClosable.tsupport_fderiv_apply_subset (w k) h)
  have hddd (i k q : Fin 2) :
      fderiv ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ψ z (w i)) y (w k)) x
          (w q) = 0 := by
    have hD : fderiv ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ ψ z (w i)) y (w k)) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (hxdd i k)
    simp only [hD, zero_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [value, hψ0, zero_mul]
  · intro i
    simp only [first, hψ0, hd, zero_mul, mul_zero, add_zero]
  · intro i k
    simp only [second, hψ0, hd, hdd, zero_mul, add_zero]
  · intro i k q
    simp only [third, hψ0, hd, hdd, hddd, zero_mul, mul_zero, add_zero]

/-- A local third weak jet becomes a global third weak jet after multiplication
by a compact smooth cutoff supported in its local domain.  The displayed
representatives are the literal first-, second-, and third-order Leibniz
formulas. -/
theorem exists_global_jet
    {V : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ V)
    {f : E → ℝ} (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (w : Fin 2 → E)
    (hf : MemLp f 2 μ) (hG : ∀ j, MemLp (G j) 2 μ)
    (hH : ∀ j k, MemLp (H j k) 2 μ)
    (hfirst : ∀ j, HasWeakLineDerivAt μ f (G j) (w j))
    (hsecond : ∀ j k, HasWeakLineDerivAt μ (G j) (H j k) (w k))
    (hthird : ∀ j k i,
      HasWeakLineDerivAtOnLocallyL2 μ (H j k) (J j k i) (w i) V) :
    MemLp (value ψ f) 2 μ ∧
      (∀ j, MemLp (first ψ f G w j) 2 μ ∧
        HasWeakLineDerivAt μ (value ψ f) (first ψ f G w j) (w j)) ∧
      (∀ j k, MemLp (second ψ f G H w j k) 2 μ ∧
        HasWeakLineDerivAt μ (first ψ f G w j)
          (second ψ f G H w j k) (w k)) ∧
      ∀ j k i, MemLp (third ψ f G H J w j k i) 2 μ ∧
        HasWeakLineDerivAt μ (second ψ f G H w j k)
          (third ψ f G H J w j k i) (w i) := by
  have hF : MemLp (fun x ↦ ψ x * f x) 2 μ :=
    ChartLocalH2.memLp_mul_continuous_compact_of_finite hf hψ.continuous hψc
  refine ⟨hF, ?_, ?_, ?_⟩
  · intro j
    have hdψ : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ ψ x (w j)) := by
      simpa using (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    have hdψc : HasCompactSupport (fun x ↦ fderiv ℝ ψ x (w j)) :=
      hψc.fderiv_apply ℝ (w j)
    have hleft := ChartLocalH2.memLp_mul_continuous_compact_of_finite
      (hG j) hψ.continuous hψc
    have hright' := ChartLocalH2.memLp_mul_continuous_compact_of_finite
      hf hdψ.continuous hdψc
    have hright : MemLp (fun x ↦ f x * fderiv ℝ ψ x (w j)) 2 μ := by
      simpa only [mul_comm] using hright'
    refine ⟨hleft.add hright, ?_⟩
    exact ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
      (hfirst j) hf (hG j) hψ
  · intro j k
    have hdj : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ ψ x (w j)) := by
      simpa using (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    have hdk : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ ψ x (w k)) := by
      simpa using (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    have hdjc : HasCompactSupport (fun x ↦ fderiv ℝ ψ x (w j)) :=
      hψc.fderiv_apply ℝ (w j)
    have hdkc : HasCompactSupport (fun x ↦ fderiv ℝ ψ x (w k)) :=
      hψc.fderiv_apply ℝ (w k)
    have hdjk : ContDiff ℝ ∞
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (w j)) x (w k)) := by
      simpa using (hdj.fderiv_right (by simp)).clm_apply contDiff_const
    have hdjkc : HasCompactSupport
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (w j)) x (w k)) :=
      hdjc.fderiv_apply ℝ (w k)
    have h0 := ChartLocalH2.memLp_mul_continuous_compact_of_finite
      (hH j k) hψ.continuous hψc
    have h1 := ChartLocalH2.memLp_mul_continuous_compact_of_finite
      (hG j) hdk.continuous hdkc
    have h2 := ChartLocalH2.memLp_mul_continuous_compact_of_finite
      (hG k) hdj.continuous hdjc
    have h3 := ChartLocalH2.memLp_mul_continuous_compact_of_finite
      hf hdjk.continuous hdjkc
    have hQ := ((h0.add h1).add h2).add h3
    refine ⟨hQ, ?_⟩
    have hpair := ChartLocalH2.hasWeakSecondLineDerivAt_mul_smooth_of_compact
      (hfirst j) (hsecond j k) (hfirst k) hf (hG j) (hG k) (hH j k) hψ hψc
    exact hpair.2.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun x ↦ by simp only [second]; ring)
  · intro j k i
    let dj : E → ℝ := fun x ↦ fderiv ℝ ψ x (w j)
    let dk : E → ℝ := fun x ↦ fderiv ℝ ψ x (w k)
    let dij : E → ℝ := fun x ↦ fderiv ℝ dj x (w i)
    let dik : E → ℝ := fun x ↦ fderiv ℝ dk x (w i)
    let djk : E → ℝ := fun x ↦ fderiv ℝ dj x (w k)
    let djki : E → ℝ := fun x ↦ fderiv ℝ djk x (w i)
    have hdj : ContDiff ℝ ∞ dj := by
      simpa only [dj] using (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    have hdk : ContDiff ℝ ∞ dk := by
      simpa only [dk] using (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    have hdij : ContDiff ℝ ∞ dij := by
      simpa only [dij] using (hdj.fderiv_right (by simp)).clm_apply contDiff_const
    have hdik : ContDiff ℝ ∞ dik := by
      simpa only [dik] using (hdk.fderiv_right (by simp)).clm_apply contDiff_const
    have hdjk : ContDiff ℝ ∞ djk := by
      simpa only [djk] using (hdj.fderiv_right (by simp)).clm_apply contDiff_const
    have hdjki : ContDiff ℝ ∞ djki := by
      simpa only [djki] using (hdjk.fderiv_right (by simp)).clm_apply contDiff_const
    have hdjc : HasCompactSupport dj := by
      simpa only [dj] using hψc.fderiv_apply ℝ (w j)
    have hdkc : HasCompactSupport dk := by
      simpa only [dk] using hψc.fderiv_apply ℝ (w k)
    have hdijc : HasCompactSupport dij := by
      simpa only [dij] using hdjc.fderiv_apply ℝ (w i)
    have hdikc : HasCompactSupport dik := by
      simpa only [dik] using hdkc.fderiv_apply ℝ (w i)
    have hdjkc : HasCompactSupport djk := by
      simpa only [djk] using hdjc.fderiv_apply ℝ (w k)
    have hdjkic : HasCompactSupport djki := by
      simpa only [djki] using hdjkc.fderiv_apply ℝ (w i)
    obtain ⟨hA, hA', hAw⟩ :=
      (hthird j k i).mul_smooth_global hψ hψc hψV
    have hB : MemLp (fun x ↦ dk x * G j x) 2 μ :=
      ChartLocalH2.memLp_mul_continuous_compact_of_finite
        (hG j) hdk.continuous hdkc
    have hB' : MemLp (fun x ↦ dk x * H j i x + G j x * dik x) 2 μ := by
      have hb0 := ChartLocalH2.memLp_mul_continuous_compact_of_finite
        (hH j i) hdk.continuous hdkc
      have hb1' := ChartLocalH2.memLp_mul_continuous_compact_of_finite
        (hG j) hdik.continuous hdikc
      have hb1 : MemLp (fun x ↦ G j x * dik x) 2 μ := by
        simpa only [mul_comm] using hb1'
      exact hb0.add hb1
    have hBw : HasWeakLineDerivAt μ (fun x ↦ dk x * G j x)
        (fun x ↦ dk x * H j i x + G j x * dik x) (w i) := by
      simpa only [dk, dik] using
        ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
          (hsecond j i) (hG j) (hH j i) hdk
    have hC : MemLp (fun x ↦ dj x * G k x) 2 μ :=
      ChartLocalH2.memLp_mul_continuous_compact_of_finite
        (hG k) hdj.continuous hdjc
    have hC' : MemLp (fun x ↦ dj x * H k i x + G k x * dij x) 2 μ := by
      have hc0 := ChartLocalH2.memLp_mul_continuous_compact_of_finite
        (hH k i) hdj.continuous hdjc
      have hc1' := ChartLocalH2.memLp_mul_continuous_compact_of_finite
        (hG k) hdij.continuous hdijc
      have hc1 : MemLp (fun x ↦ G k x * dij x) 2 μ := by
        simpa only [mul_comm] using hc1'
      exact hc0.add hc1
    have hCw : HasWeakLineDerivAt μ (fun x ↦ dj x * G k x)
        (fun x ↦ dj x * H k i x + G k x * dij x) (w i) := by
      simpa only [dj, dij] using
        ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
          (hsecond k i) (hG k) (hH k i) hdj
    have hD : MemLp (fun x ↦ djk x * f x) 2 μ :=
      ChartLocalH2.memLp_mul_continuous_compact_of_finite
        hf hdjk.continuous hdjkc
    have hD' : MemLp (fun x ↦ djk x * G i x + f x * djki x) 2 μ := by
      have hd0 := ChartLocalH2.memLp_mul_continuous_compact_of_finite
        (hG i) hdjk.continuous hdjkc
      have hd1' := ChartLocalH2.memLp_mul_continuous_compact_of_finite
        hf hdjki.continuous hdjkic
      have hd1 : MemLp (fun x ↦ f x * djki x) 2 μ := by
        simpa only [mul_comm] using hd1'
      exact hd0.add hd1
    have hDw : HasWeakLineDerivAt μ (fun x ↦ djk x * f x)
        (fun x ↦ djk x * G i x + f x * djki x) (w i) := by
      simpa only [djk, djki] using
        ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
          (hfirst i) hf (hG i) hdjk
    have hAB := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
      hAw hBw hA hB hA' hB'
    have hABC := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
      hAB hCw (hA.add hB) hC (hA'.add hB') hC'
    have hABCD := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
      hABC hDw ((hA.add hB).add hC) hD ((hA'.add hB').add hC') hD'
    refine ⟨(((hA'.add hB').add hC').add hD'), ?_⟩
    exact hABCD.congr
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [second, dj, dk, djk])
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [third, dj, dk, dij, dik, djk, djki])

end SteklovLean.WeakThirdOrderCutoff

/-- info: 'SteklovLean.WeakThirdOrderCutoff.jet_eq_of_eventually_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakThirdOrderCutoff.jet_eq_of_eventually_one

/-- info: 'SteklovLean.WeakThirdOrderCutoff.jet_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakThirdOrderCutoff.jet_eq_zero_of_notMem_tsupport

/-- info: 'SteklovLean.WeakThirdOrderCutoff.exists_global_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakThirdOrderCutoff.exists_global_jet
