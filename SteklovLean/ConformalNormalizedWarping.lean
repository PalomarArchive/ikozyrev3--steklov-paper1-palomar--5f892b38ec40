module

public import SteklovLean.ConformalFermiSmoothCapBridge
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Normalize a positive angular metric coefficient from period T to 2*pi,
including the angular Jacobian, and construct its smooth positive warping. -/
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace SteklovLean.ConformalNormalizedWarping
open ProductHalfPlaneC1Splice

def scale (T : ℝ) : ℝ := T / (2 * Real.pi)
def warping (T : ℝ) (A : Plane → ℝ) (q : Plane) : ℝ :=
  scale T * Real.sqrt (A (q.1,scale T*q.2))

theorem scale_pos {T : ℝ} (hT : 0 < T) : 0 < scale T :=
  div_pos hT (by positivity)

theorem scale_period (T s : ℝ) : scale T * (s + 2*Real.pi) = scale T*s + T := by
  unfold scale
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp
  <;> ring

/-- The normalized positive warping squares to the correctly rescaled metric
coefficient, not just the original coefficient composed with the angular map. -/
theorem warping_properties {A : Plane → ℝ} {T r : ℝ} (hT : 0 < T)
    (hA : ContDiffOn ℝ ∞ A (Ioc (-r) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ q ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ), 0 < A q)
    (hper : ∀ t ∈ Ioc (-r) 0, Periodic (fun s => A (t,s)) T) :
    ContDiffOn ℝ ∞ (warping T A) (Ioc (-r) 0 ×ˢ (univ : Set ℝ)) ∧
      (∀ q ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ), 0 < warping T A q) ∧
      (∀ t ∈ Ioc (-r) 0, ∀ s : ℝ,
        warping T A (t,s+2*Real.pi) = warping T A (t,s)) ∧
      ∀ q ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ),
        (warping T A q)^2 = (scale T)^2 * A (q.1,scale T*q.2) := by
  have hm : MapsTo (fun q : Plane => (q.1,scale T*q.2))
      (Ioc (-r) 0 ×ˢ (univ : Set ℝ)) (Ioc (-r) 0 ×ˢ univ) :=
    fun q hq => ⟨hq.1,mem_univ _⟩
  have hK : ContDiff ℝ ∞ (fun q : Plane => (q.1,scale T*q.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hc := hA.comp hK.contDiffOn hm
  refine ⟨contDiffOn_const.mul (hc.sqrt (fun q hq => ne_of_gt (hpos _ (hm hq)))),?_,?_,?_⟩
  · intro q hq
    exact mul_pos (scale_pos hT) (Real.sqrt_pos.2 (hpos _ (hm hq)))
  · intro t ht s
    change scale T * Real.sqrt (A (t,scale T*(s+2*Real.pi))) =
      scale T * Real.sqrt (A (t,scale T*s))
    have hh : A (t,scale T*s+T) = A (t,scale T*s) := hper t ht (scale T*s)
    rw [scale_period,hh]
  · intro q hq
    unfold warping
    rw [mul_pow,Real.sq_sqrt (le_of_lt (hpos _ (hm hq)))]

/-- Feed a genuine positive smooth periodic angular metric coefficient into
the existing cap construction after exact normalization and a smaller closed strip. -/
theorem exists_normalized_cap_coefficient {A : Plane → ℝ} {T r : ℝ}
    (hT : 0 < T) (hr : 0 < r) (a c : ℝ) (hc : 0 < c)
    (hA : ContDiffOn ℝ ∞ A (Ioc (-r) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ q ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ), 0 < A q)
    (hper : ∀ t ∈ Ioc (-r) 0, Periodic (fun s => A (t,s)) T) :
    ∃ ε : ℝ, 0 < ε ∧ 2*ε < r ∧ ∃ χ : Plane → ℝ,
      ContDiff ℝ ∞ χ ∧
      EqOn χ (warping T A) (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) ∧
      (∀ u θ : ℝ, 0 ≤ u → u < 3+c → 0 < χ (u,θ)) ∧
      (∀ θ ρ : ℝ, 0 ≤ ρ → ρ ≤ c → χ (3+c-ρ,θ) = ρ) ∧
      (∀ u θ : ℝ, χ (u,θ+2*Real.pi) = χ (u,θ)) ∧
      ∀ q ∈ Icc (-ε) 0 ×ˢ (univ : Set ℝ),
        (χ q)^2 = (scale T)^2 * A (q.1,scale T*q.2) := by
  obtain ⟨hsm,hp,hperiod,hsq⟩ := warping_properties hT hA hpos hper
  let ε := r/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεr : 2*ε < r := by dsimp [ε]; linarith
  have hsub : Icc (-2*ε) 0 ×ˢ (univ : Set ℝ) ⊆ Ioc (-r) 0 ×ˢ univ := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1],hq.1.2⟩,mem_univ _⟩
  obtain ⟨χ,hχ,he,hχpos,hpolar,hχper⟩ :=
    ConformalFermiSmoothCapBridge.exists_smooth_flat_cap_coefficient hε a c hc
      (hsm.mono hsub) (fun q hq => hp q (hsub hq))
      (fun t ht s => hperiod t (hsub (show (t,s) ∈ Icc (-2*ε) 0 ×ˢ univ from ⟨ht,mem_univ _⟩)).1 s)
  refine ⟨ε,hε,hεr,χ,hχ,he,hχpos,hpolar,hχper,?_⟩
  intro q hq
  rw [he hq]
  apply hsq
  exact ⟨⟨by linarith [hq.1.1],hq.1.2⟩,mem_univ _⟩

end SteklovLean.ConformalNormalizedWarping

/-- info: 'SteklovLean.ConformalNormalizedWarping.warping_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalizedWarping.warping_properties

/-- info: 'SteklovLean.ConformalNormalizedWarping.exists_normalized_cap_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalizedWarping.exists_normalized_cap_coefficient
