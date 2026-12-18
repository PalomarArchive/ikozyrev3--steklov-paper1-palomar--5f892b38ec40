module

public import SteklovLean.FiniteCollarW22Approximation
public import SteklovLean.HalfSpaceWithinGreenMultiplier
public import SteklovLean.FullChartPlateauJetMultiplier

@[expose] public section

/-!
# `L²` boundedness of a full seven-slot jet multiplier

This is the integrated counterpart of the pointwise Leibniz jet algebra.
A scalar multiplier whose value, two first slots, and four ordered second
slots are uniformly bounded acts boundedly on the sum of the seven `L²`
slot norms.  The coarse constant `28 C` is uniform in the varying jet.
-/

noncomputable section

open MeasureTheory Function Filter
open scoped ENNReal BigOperators Topology

namespace SteklovLean.SevenSlotL2Multiplier

open HalfSpaceW22Extension HalfSpaceWithinGreen
open HalfSpaceGreenMultiplier HalfSpaceWithinGreenMultiplier HalfSpaceW22SeamClosure
open FiniteCollarW22Approximation
open FullChartPlateauJetMultiplier

/-- Sum of the seven extended `L²` norms of a scalar two-jet. -/
def sevenSlotELpNorm (f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ν : Measure CoordinatePlane) : ℝ≥0∞ :=
  eLpNorm f 2 ν + ∑ i, eLpNorm (g i) 2 ν +
    ∑ i, ∑ j, eLpNorm (h i j) 2 ν

/-- The value slot is bounded by the complete seven-slot size. -/
theorem value_eLpNorm_le_sevenSlotELpNorm
    (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ν : Measure CoordinatePlane) :
    eLpNorm f 2 ν ≤ sevenSlotELpNorm f g h ν := by
  dsimp only [sevenSlotELpNorm]
  exact le_add_right (le_add_right (le_refl _))

/-- Every first-order slot is bounded by the complete seven-slot size. -/
theorem first_eLpNorm_le_sevenSlotELpNorm
    (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ν : Measure CoordinatePlane) (i : Fin 2) :
    eLpNorm (g i) 2 ν ≤ sevenSlotELpNorm f g h ν := by
  dsimp only [sevenSlotELpNorm]
  exact le_add_right (le_add_left
    (Finset.single_le_sum
      (fun k _ ↦ (bot_le : (0 : ℝ≥0∞) ≤ eLpNorm (g k) 2 ν))
      (Finset.mem_univ i)))

/-- Every second-order slot is bounded by the complete seven-slot size. -/
theorem second_eLpNorm_le_sevenSlotELpNorm
    (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ν : Measure CoordinatePlane) (i j : Fin 2) :
    eLpNorm (h i j) 2 ν ≤ sevenSlotELpNorm f g h ν := by
  dsimp only [sevenSlotELpNorm]
  apply le_add_left
  exact (Finset.single_le_sum
    (fun l _ ↦ (bot_le : (0 : ℝ≥0∞) ≤ eLpNorm (h i l) 2 ν))
    (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (fun k _ ↦ Finset.sum_nonneg fun l _ ↦
          (bot_le : (0 : ℝ≥0∞) ≤ eLpNorm (h k l) 2 ν))
        (Finset.mem_univ i))

/-- If the complete seven-slot error is bounded by `1/(n+1)`, then every
slot converges to zero in the real `L²` norm. -/
theorem tendsto_slots_of_sevenSlotELpNorm_lt_one_div
    (f : ℕ → CoordinatePlane → ℝ)
    (g : ℕ → Fin 2 → CoordinatePlane → ℝ)
    (h : ℕ → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ν : Measure CoordinatePlane)
    (herror : ∀ n, sevenSlotELpNorm (f n) (g n) (h n) ν <
      ENNReal.ofReal (1 / (n + 1 : ℝ))) :
    Tendsto (fun n ↦ (eLpNorm (f n) 2 ν).toReal) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n ↦ (eLpNorm (g n i) 2 ν).toReal) atTop (𝓝 0)) ∧
      ∀ i j, Tendsto (fun n ↦ (eLpNorm (h n i j) 2 ν).toReal) atTop (𝓝 0) := by
  have hrate (n : ℕ) : 0 ≤ (1 / (n + 1 : ℝ)) := by positivity
  have toReal_le {a : ℕ → ℝ≥0∞}
      (ha : ∀ n, a n ≤ sevenSlotELpNorm (f n) (g n) (h n) ν) :
      ∀ n, (a n).toReal ≤ 1 / (n + 1 : ℝ) := by
    intro n
    have hm : a n ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      (ha n).trans (herror n).le
    simpa only [ENNReal.toReal_ofReal (hrate n)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have squeeze {a : ℕ → ℝ≥0∞}
      (ha : ∀ n, a n ≤ sevenSlotELpNorm (f n) (g n) (h n) ν) :
      Tendsto (fun n ↦ (a n).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (toReal_le ha)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨squeeze (fun n ↦ value_eLpNorm_le_sevenSlotELpNorm _ _ _ _),
    fun i ↦ squeeze (fun n ↦ first_eLpNorm_le_sevenSlotELpNorm _ _ _ _ i),
    fun i j ↦ squeeze (fun n ↦ second_eLpNorm_le_sevenSlotELpNorm _ _ _ _ i j)⟩

/-- Convergence of the real `L²` norm of representatives is exactly convergence
of their canonical classes in `Lp`.  This public form lets later geometric
arguments compare a representative-level approximation with the reading of a
completed weak carrier inside one Hausdorff space. -/
theorem tendsto_toLp_iff_eLpNorm_sub_toReal
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f : α → ℝ}
    (hs : ∀ n, MemLp (s n) 2 μ) (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 (hf.toLp f)) ↔
      Tendsto (fun n ↦ (eLpNorm (s n - f) 2 μ).toReal)
        atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]

/-- Seven `MemLp` slots have a finite combined extended norm. -/
theorem sevenSlotELpNorm_ne_top
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ} {ν : Measure CoordinatePlane}
    (hf : MemLp f 2 ν) (hg : ∀ i, MemLp (g i) 2 ν)
    (hh : ∀ i j, MemLp (h i j) 2 ν) :
    sevenSlotELpNorm f g h ν ≠ ⊤ := by
  simp only [sevenSlotELpNorm, Fin.sum_univ_two]
  exact ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2
      ⟨hf.eLpNorm_ne_top, ENNReal.add_ne_top.2 ⟨(hg 0).eLpNorm_ne_top, (hg 1).eLpNorm_ne_top⟩⟩,
      ENNReal.add_ne_top.2
        ⟨ENNReal.add_ne_top.2 ⟨(hh 0 0).eLpNorm_ne_top, (hh 0 1).eLpNorm_ne_top⟩,
          ENNReal.add_ne_top.2 ⟨(hh 1 0).eLpNorm_ne_top, (hh 1 1).eLpNorm_ne_top⟩⟩⟩

/-- Componentwise subtraction satisfies the triangle inequality for the
complete seven-slot extended `L²` size. -/
theorem sevenSlotELpNorm_sub_le
    (f₁ f₂ : CoordinatePlane → ℝ)
    (g₁ g₂ : Fin 2 → CoordinatePlane → ℝ)
    (h₁ h₂ : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ν : Measure CoordinatePlane)
    (hf₁ : AEStronglyMeasurable f₁ ν) (hf₂ : AEStronglyMeasurable f₂ ν)
    (hg₁ : ∀ i, AEStronglyMeasurable (g₁ i) ν)
    (hg₂ : ∀ i, AEStronglyMeasurable (g₂ i) ν)
    (hh₁ : ∀ i j, AEStronglyMeasurable (h₁ i j) ν)
    (hh₂ : ∀ i j, AEStronglyMeasurable (h₂ i j) ν) :
    sevenSlotELpNorm (f₁ - f₂) (fun i ↦ g₁ i - g₂ i)
        (fun i j ↦ h₁ i j - h₂ i j) ν ≤
      sevenSlotELpNorm f₁ g₁ h₁ ν + sevenSlotELpNorm f₂ g₂ h₂ ν := by
  have hv := eLpNorm_sub_le (μ := ν) (f := f₁) (g := f₂) (by norm_num : (1 : ENNReal) ≤ 2)
  have hg (i : Fin 2) :=
    eLpNorm_sub_le (μ := ν) (f := (g₁ i)) (g := (g₂ i)) (by norm_num : (1 : ENNReal) ≤ 2)
  have hh (i j : Fin 2) :=
    eLpNorm_sub_le (μ := ν) (f := (h₁ i j)) (g := (h₂ i j)) (by norm_num : (1 : ENNReal) ≤ 2)
  dsimp only [sevenSlotELpNorm]
  calc
    _ ≤ (eLpNorm f₁ 2 ν + eLpNorm f₂ 2 ν) +
        (∑ i, (eLpNorm (g₁ i) 2 ν + eLpNorm (g₂ i) 2 ν)) +
        ∑ i, ∑ j, (eLpNorm (h₁ i j) 2 ν + eLpNorm (h₂ i j) 2 ν) := by
      gcongr with i j
      · exact hg i
      · exact hh i j
    _ = (eLpNorm f₁ 2 ν + ∑ i, eLpNorm (g₁ i) 2 ν +
          ∑ i, ∑ j, eLpNorm (h₁ i j) 2 ν) +
        (eLpNorm f₂ 2 ν + ∑ i, eLpNorm (g₂ i) 2 ν +
          ∑ i, ∑ j, eLpNorm (h₂ i j) 2 ν) := by
      simp only [Finset.sum_add_distrib]
      ac_rfl

/-- Two seven-slot jets are close when both are close to the same target
jet.  This is the pairwise estimate used to construct a Cauchy family. -/
theorem sevenSlotELpNorm_pair_le_common
    (f₁ f₂ f₀ : CoordinatePlane → ℝ)
    (g₁ g₂ g₀ : Fin 2 → CoordinatePlane → ℝ)
    (h₁ h₂ h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ν : Measure CoordinatePlane)
    (hf₁ : AEStronglyMeasurable (f₁ - f₀) ν)
    (hf₂ : AEStronglyMeasurable (f₂ - f₀) ν)
    (hg₁ : ∀ i, AEStronglyMeasurable (g₁ i - g₀ i) ν)
    (hg₂ : ∀ i, AEStronglyMeasurable (g₂ i - g₀ i) ν)
    (hh₁ : ∀ i j, AEStronglyMeasurable (h₁ i j - h₀ i j) ν)
    (hh₂ : ∀ i j, AEStronglyMeasurable (h₂ i j - h₀ i j) ν) :
    sevenSlotELpNorm (f₁ - f₂) (fun i ↦ g₁ i - g₂ i)
        (fun i j ↦ h₁ i j - h₂ i j) ν ≤
      sevenSlotELpNorm (f₁ - f₀) (fun i ↦ g₁ i - g₀ i)
          (fun i j ↦ h₁ i j - h₀ i j) ν +
        sevenSlotELpNorm (f₂ - f₀) (fun i ↦ g₂ i - g₀ i)
          (fun i j ↦ h₂ i j - h₀ i j) ν := by
  have H := sevenSlotELpNorm_sub_le
    (f₁ - f₀) (f₂ - f₀) (fun i ↦ g₁ i - g₀ i)
      (fun i ↦ g₂ i - g₀ i) (fun i j ↦ h₁ i j - h₀ i j)
      (fun i j ↦ h₂ i j - h₀ i j) ν hf₁ hf₂ hg₁ hg₂ hh₁ hh₂
  have hv : f₁ - f₂ = (f₁ - f₀) - (f₂ - f₀) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  have hg : (fun i ↦ g₁ i - g₂ i) =
      (fun i ↦ (g₁ i - g₀ i) - (g₂ i - g₀ i)) := by
    funext i x
    simp only [Pi.sub_apply]
    ring
  have hh : (fun i j ↦ h₁ i j - h₂ i j) =
      (fun i j ↦ (h₁ i j - h₀ i j) - (h₂ i j - h₀ i j)) := by
    funext i j x
    simp only [Pi.sub_apply]
    ring
  rw [hv, hg, hh]
  exact H

/-- A compactly supported smooth multiplier has one global bound for its
value, two first derivatives, and four ordered second derivatives. -/
theorem exists_global_classicalJet_bound_of_smoothCompact
    {a : CoordinatePlane → ℝ} (ha : ContDiff ℝ 2 a)
    (hac : HasCompactSupport a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x,
      |a x| ≤ C ∧
      (∀ i, |fderiv ℝ a x (coordinateAxis i)| ≤ C) ∧
      ∀ i j, |fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i))
        x (coordinateAxis j)| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_classicalJet_bound hac ha
  refine ⟨C, hC, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport a
  · simpa only [classicalJet] using hbound x hx
  · have he : a =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have he0 : a x = 0 := he.self_of_nhds
    have hed : fderiv ℝ a x = 0 := by
      simpa using (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) he)
    have hefirst (i : Fin 2) :
        (fun y ↦ fderiv ℝ a y (coordinateAxis i)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
      rw [hy, fderiv_zero]
      rfl
    have hesecond (i : Fin 2) :
        fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x = 0 :=
      by simpa using (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hefirst i))
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    refine ⟨by simp [he0, hC0], fun i ↦ ?_, fun i j ↦ ?_⟩
    · simp [hed, hC0]
    · simp [hesecond i, hC0]

/-- Multiplication by a uniformly bounded complete classical two-jet is
bounded on the sum of all seven `L²` slots. -/
theorem sevenSlotELpNorm_mul_le
    (a f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ν : Measure CoordinatePlane) {C : ℝ} (hC : 0 ≤ C)
    (ha0 : ∀ x, |a x| ≤ C)
    (ha1 : ∀ i x, |fderiv ℝ a x (coordinateAxis i)| ≤ C)
    (ha2 : ∀ i j x, |fderiv ℝ
      (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x (coordinateAxis j)| ≤ C)
    (ham0 : AEStronglyMeasurable a ν)
    (ham1 : ∀ i, AEStronglyMeasurable
      (fun x ↦ fderiv ℝ a x (coordinateAxis i)) ν)
    (ham2 : ∀ i j, AEStronglyMeasurable
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i))
        x (coordinateAxis j)) ν)
    (hf : MemLp f 2 ν) (hg : ∀ i, MemLp (g i) 2 ν)
    (hh : ∀ i j, MemLp (h i j) 2 ν) :
    sevenSlotELpNorm (mulValue a f) (mulFirst a f g)
        (mulSecond a f g h) ν ≤
      ENNReal.ofReal (28 * C) * sevenSlotELpNorm f g h ν := by
  let c : ℝ≥0∞ := ENNReal.ofReal C
  let T : ℝ≥0∞ := sevenSlotELpNorm f g h ν
  have hmul {b q : CoordinatePlane → ℝ}
      (hb : ∀ x, |b x| ≤ C) (hm : AEStronglyMeasurable (fun x ↦ b x * q x) ν) :
      eLpNorm (fun x ↦ b x * q x) 2 ν ≤ c * eLpNorm q 2 ν := by
    simpa only [c] using eLpNorm_mul_le_of_abs_le (nu := ν) hC hb (e := q) hm
  have hfT : eLpNorm f 2 ν ≤ T := by
    dsimp only [T, sevenSlotELpNorm]
    exact le_add_right (le_add_right (le_refl _))
  have hgT (i : Fin 2) : eLpNorm (g i) 2 ν ≤ T := by
    dsimp only [T, sevenSlotELpNorm]
    exact le_add_right (le_add_left
      (Finset.single_le_sum
        (fun k _ ↦ (bot_le : (0 : ℝ≥0∞) ≤ eLpNorm (g k) 2 ν))
        (Finset.mem_univ i)))
  have hhT (i j : Fin 2) : eLpNorm (h i j) 2 ν ≤ T := by
    dsimp only [T, sevenSlotELpNorm]
    apply le_add_left
    exact (Finset.single_le_sum
      (fun l _ ↦ (bot_le : (0 : ℝ≥0∞) ≤ eLpNorm (h i l) 2 ν))
      (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (fun k _ ↦ Finset.sum_nonneg fun l _ ↦
            (bot_le : (0 : ℝ≥0∞) ≤ eLpNorm (h k l) 2 ν))
          (Finset.mem_univ i))
  have hv : eLpNorm (mulValue a f) 2 ν ≤ 4 * c * T := by
    have h := hmul ha0 (ham0.mul hf.aestronglyMeasurable)
    calc
      eLpNorm (mulValue a f) 2 ν ≤ c * eLpNorm f 2 ν := h
      _ ≤ c * T := mul_le_mul_right hfT c
      _ ≤ 4 * c * T := by
        apply mul_le_mul_left _ T
        rw [show 4 * c = c + c + c + c by ring]
        exact le_add_right (le_add_right (le_add_right (le_refl c)))
  have hfirst (i : Fin 2) :
      eLpNorm (mulFirst a f g i) 2 ν ≤ 4 * c * T := by
    have h0 := hmul ha0 (ham0.mul (hg i).aestronglyMeasurable)
    have h1 := hmul (ha1 i) ((ham1 i).mul hf.aestronglyMeasurable)
    calc
      eLpNorm (mulFirst a f g i) 2 ν ≤
          eLpNorm (fun x ↦ a x * g i x) 2 ν +
            eLpNorm (fun x ↦ fderiv ℝ a x (coordinateAxis i) * f x) 2 ν := by
        change eLpNorm (fun x ↦ a x * g i x +
          fderiv ℝ a x (coordinateAxis i) * f x) 2 ν ≤ _
        exact eLpNorm_add_le one_le_two
      _ ≤ c * eLpNorm (g i) 2 ν + c * eLpNorm f 2 ν := add_le_add h0 h1
      _ ≤ c * T + c * T := add_le_add (mul_le_mul_right (hgT i) c)
        (mul_le_mul_right hfT c)
      _ ≤ 4 * c * T := by
        rw [show 4 * c * T = c * T + c * T + c * T + c * T by ring]
        exact le_add_right (le_add_right (le_refl (c * T + c * T)))
  have hsecond (i j : Fin 2) :
      eLpNorm (mulSecond a f g h i j) 2 ν ≤ 4 * c * T := by
    let q0 := fun x ↦ a x * h i j x
    let q1 := fun x ↦ fderiv ℝ a x (coordinateAxis j) * g i x
    let q2 := fun x ↦ fderiv ℝ a x (coordinateAxis i) * g j x
    let q3 := fun x ↦ fderiv ℝ
      (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x (coordinateAxis j) * f x
    have h01 := eLpNorm_add_le (μ := ν) (f := q0) (g := q1) one_le_two
    have h012 := eLpNorm_add_le (μ := ν) (f := q0 + q1) (g := q2) one_le_two
    have h0123 := eLpNorm_add_le (μ := ν) (f := q0 + q1 + q2) (g := q3) one_le_two
    have hb0 := hmul ha0 (ham0.mul (hh i j).aestronglyMeasurable)
    have hb1 := hmul (ha1 j) ((ham1 j).mul (hg i).aestronglyMeasurable)
    have hb2 := hmul (ha1 i) ((ham1 i).mul (hg j).aestronglyMeasurable)
    have hb3 := hmul (ha2 i j) ((ham2 i j).mul hf.aestronglyMeasurable)
    calc
      eLpNorm (mulSecond a f g h i j) 2 ν ≤
          eLpNorm q0 2 ν + eLpNorm q1 2 ν + eLpNorm q2 2 ν + eLpNorm q3 2 ν := by
        calc
          _ ≤ eLpNorm (q0 + q1 + q2) 2 ν + eLpNorm q3 2 ν := h0123
          _ ≤ (eLpNorm (q0 + q1) 2 ν + eLpNorm q2 2 ν) +
              eLpNorm q3 2 ν := add_le_add h012 (le_refl _)
          _ ≤ (eLpNorm q0 2 ν + eLpNorm q1 2 ν + eLpNorm q2 2 ν) +
              eLpNorm q3 2 ν :=
            add_le_add (add_le_add h01 (le_refl _)) (le_refl _)
      _ ≤ c * eLpNorm (h i j) 2 ν + c * eLpNorm (g i) 2 ν +
          c * eLpNorm (g j) 2 ν + c * eLpNorm f 2 ν := by
        exact add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hb3
      _ ≤ c * T + c * T + c * T + c * T := by
        exact add_le_add
          (add_le_add (add_le_add (mul_le_mul_right (hhT i j) c)
            (mul_le_mul_right (hgT i) c)) (mul_le_mul_right (hgT j) c))
          (mul_le_mul_right hfT c)
      _ = 4 * c * T := by ring
  simp only [sevenSlotELpNorm, Fin.sum_univ_two]
  calc
    _ ≤ (4 * c * T) + ((4 * c * T) + (4 * c * T)) +
        (((4 * c * T) + (4 * c * T)) + ((4 * c * T) + (4 * c * T))) :=
      add_le_add (add_le_add hv (add_le_add (hfirst 0) (hfirst 1)))
        (add_le_add (add_le_add (hsecond 0 0) (hsecond 0 1))
          (add_le_add (hsecond 1 0) (hsecond 1 1)))
    _ = ENNReal.ofReal (28 * C) * T := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 28)]
      simp only [ENNReal.ofReal_ofNat]
      ring
    _ = ENNReal.ofReal (28 * C) *
        (eLpNorm f 2 ν + (eLpNorm (g 0) 2 ν + eLpNorm (g 1) 2 ν) +
          (eLpNorm (h 0 0) 2 ν + eLpNorm (h 0 1) 2 ν +
            (eLpNorm (h 1 0) 2 ν + eLpNorm (h 1 1) 2 ν))) := by
      dsimp only [T, sevenSlotELpNorm]
      simp only [Fin.sum_univ_two]

end SteklovLean.SevenSlotL2Multiplier

section AxiomCheck

/-- info: 'SteklovLean.SevenSlotL2Multiplier.value_eLpNorm_le_sevenSlotELpNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SevenSlotL2Multiplier.value_eLpNorm_le_sevenSlotELpNorm

/-- info: 'SteklovLean.SevenSlotL2Multiplier.first_eLpNorm_le_sevenSlotELpNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SevenSlotL2Multiplier.first_eLpNorm_le_sevenSlotELpNorm

/-- info: 'SteklovLean.SevenSlotL2Multiplier.second_eLpNorm_le_sevenSlotELpNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SevenSlotL2Multiplier.second_eLpNorm_le_sevenSlotELpNorm

/-- info: 'SteklovLean.SevenSlotL2Multiplier.tendsto_slots_of_sevenSlotELpNorm_lt_one_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SevenSlotL2Multiplier.tendsto_slots_of_sevenSlotELpNorm_lt_one_div

/-- info: 'SteklovLean.SevenSlotL2Multiplier.tendsto_toLp_iff_eLpNorm_sub_toReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SevenSlotL2Multiplier.tendsto_toLp_iff_eLpNorm_sub_toReal

/-- info: 'SteklovLean.SevenSlotL2Multiplier.sevenSlotELpNorm_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SevenSlotL2Multiplier.sevenSlotELpNorm_ne_top

/-- info: 'SteklovLean.SevenSlotL2Multiplier.sevenSlotELpNorm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SevenSlotL2Multiplier.sevenSlotELpNorm_sub_le

/-- info: 'SteklovLean.SevenSlotL2Multiplier.sevenSlotELpNorm_pair_le_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SevenSlotL2Multiplier.sevenSlotELpNorm_pair_le_common

/-- info: 'SteklovLean.SevenSlotL2Multiplier.sevenSlotELpNorm_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SevenSlotL2Multiplier.sevenSlotELpNorm_mul_le

/-- info: 'SteklovLean.SevenSlotL2Multiplier.exists_global_classicalJet_bound_of_smoothCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SevenSlotL2Multiplier.exists_global_classicalJet_bound_of_smoothCompact

end AxiomCheck
