module

public import SteklovLean.LocalOneSidedFlux
public import Mathlib.LinearAlgebra.Basis.Fin

@[expose] public section

noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace SteklovLean.LocalFluxDivergence
open PlanarFluxReflection PlanarFluxReflectionGlue PlanarFluxOneSided

/-- All three reflected points stay in a controlled smaller chart ball. -/
theorem reflect_mem_ball {p z : Plane} (hp : p.1 = 0) {r k : ℝ}
    (hk : 1 ≤ k) (hz : z ∈ ball p r) : reflect k z ∈ ball p (k * r) := by
  change max (dist z.1 p.1) (dist z.2 p.2) < r at hz
  have hz0 : |z.1| < r := by
    have h := (max_lt_iff.mp hz).1
    simpa [Prod.dist_eq, Real.dist_eq, hp] using h
  have hz1 : |z.2 - p.2| < r := by
    exact (max_lt_iff.mp hz).2
  change max (dist (-k * z.1) p.1) (dist z.2 p.2) < k * r
  rw [max_lt_iff]
  constructor
  · simpa [Real.dist_eq, hp, abs_mul, abs_of_nonneg (le_trans (by norm_num) hk)] using
      mul_lt_mul_of_pos_left hz0 (lt_of_lt_of_le (by norm_num) hk)
  · have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hz0
    exact hz1.trans_le (le_mul_of_one_le_left hr.le hk)

/-- Continuity propagates zero divergence from the positive side to its boundary. -/
theorem boundary_zero {W : Plane → Plane} (hW : ContDiff ℝ 1 W)
    {p z : Plane} {r : ℝ} (hz : z ∈ ball p r) (hz0 : z.1 = 0)
    (hd : ∀ y ∈ ball p r, 0 < y.1 → divergence (fderiv ℝ W y) = 0) :
    divergence (fderiv ℝ W z) = 0 := by
  have hc : Continuous (fun y ↦ divergence (fderiv ℝ W y)) := by
    have h := hW.continuous_fderiv (by norm_num)
    exact (h.clm_apply continuous_const).fst.add (h.clm_apply continuous_const).snd
  have hclosed : IsClosed {y | divergence (fderiv ℝ W y) = 0} :=
    isClosed_eq hc continuous_const
  have hs : ball p r ∩ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ⊆
      {y | divergence (fderiv ℝ W y) = 0} := by
    intro y hy
    exact hd y hy.1 hy.2.1
  apply closure_minimal hs hclosed
  apply isOpen_ball.inter_closure
  refine ⟨hz, ?_⟩
  rw [closure_prod_eq, closure_Ioi, closure_univ]
  exact ⟨by simp [hz0], mem_univ _⟩

/-- The explicit cutoff and Piola reflection preserve zero divergence in a
smaller full ball, including the interface. -/
theorem exists_extension {V : Plane → Plane} {p : Plane} {R : ℝ}
    (hp : p.1 = 0) (hR : 0 < R)
    (hV : ContDiffOn ℝ 1 V (positive ∩ ball p R))
    (hd : ∀ z ∈ ball p R, 0 < z.1 → divergence (fderiv ℝ V z) = 0) :
    ∃ W : Plane → Plane, ContDiff ℝ 1 W ∧
      EqOn W V (positive ∩ ball p (R / 12)) ∧
      ∀ z ∈ ball p (R / 12), divergence (fderiv ℝ W z) = 0 := by
  let χ : ContDiffBump p :=
    { rIn := R / 4, rOut := R / 2,
      rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let A : Plane → Plane := fun z ↦ χ z • V z
  let W := glued A
  have hs : tsupport χ ∩ positive ⊆ ball p R := by
    intro z hz
    rw [χ.tsupport_eq] at hz
    exact lt_of_le_of_lt hz.1 (by change R / 2 < R; linarith)
  have hW : ContDiff ℝ 1 W :=
    PlanarFluxOneSided.contDiff_glued
      (LocalOneSidedFlux.contDiffOn_cutoff isOpen_ball χ.contDiff hs hV)
  have hsmall {z : Plane} (hz : z ∈ ball p (R / 12)) : z ∈ ball p (R / 4) :=
    lt_trans hz (by linarith : R / 12 < R / 4)
  have hlarge {z : Plane} (hz : z ∈ ball p (R / 4)) : z ∈ ball p R :=
    lt_trans hz (by linarith : R / 4 < R)
  have hAgerm {z : Plane} (hz : z ∈ ball p (R / 4)) : A =ᶠ[𝓝 z] V := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hz] with y hy
    simp [A, hy]
  have hdiff {z : Plane} (hz : z ∈ ball p (R / 4)) (hz0 : 0 < z.1) :
      DifferentiableAt ℝ A z := by
    have hnb : positive ∩ ball p R ∈ 𝓝 z :=
      inter_mem (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hz0)
        (fun y hy ↦ (show 0 ≤ y.1 from hy.le))) (isOpen_ball.mem_nhds (hlarge hz))
    exact ((hV.contDiffAt hnb).differentiableAt (by norm_num)).congr_of_eventuallyEq (hAgerm hz)
  have hdivA {z : Plane} (hz : z ∈ ball p (R / 4)) (hz0 : 0 < z.1) :
      divergence (fderiv ℝ A z) = 0 := by
    rw [(hAgerm hz).fderiv_eq]
    exact hd z (hlarge hz) hz0
  have hpos : ∀ z ∈ ball p (R / 12), 0 < z.1 → divergence (fderiv ℝ W z) = 0 := by
    intro z hz hz0
    exact (divergence_nonneg hz0.le (hdiff (hsmall hz) hz0)).trans (hdivA (hsmall hz) hz0)
  refine ⟨W, hW, ?_, ?_⟩
  · intro z hz
    have hχ := (χ.eventuallyEq_one_of_mem_ball (hsmall hz.2)).self_of_nhds
    simp [W, glued, A, show 0 ≤ z.1 from hz.1, hχ]
  · intro z hz
    rcases lt_trichotomy z.1 0 with hn | he | hpz
    · have hr (k : ℝ) (hk : 1 ≤ k) (hk3 : k ≤ 3) : reflect k z ∈ ball p (R / 4) := by
        have h := reflect_mem_ball hp hk hz
        exact lt_of_lt_of_le h (by nlinarith : k * (R / 12) ≤ R / 4)
      have hrpos (k : ℝ) (hk : 0 < k) : 0 < (reflect k z).1 := by
        change 0 < -k * z.1
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos hk) hn
      exact divergence_negative hn
        (hdiff (hr 1 (by norm_num) (by norm_num)) (hrpos 1 (by norm_num)))
        (hdiff (hr 2 (by norm_num) (by norm_num)) (hrpos 2 (by norm_num)))
        (hdiff (hr 3 (by norm_num) (by norm_num)) (hrpos 3 (by norm_num)))
        (hdivA (hr 1 (by norm_num) (by norm_num)) (hrpos 1 (by norm_num)))
        (hdivA (hr 2 (by norm_num) (by norm_num)) (hrpos 2 (by norm_num)))
        (hdivA (hr 3 (by norm_num) (by norm_num)) (hrpos 3 (by norm_num)))
    · exact boundary_zero hW hz he hpos
    · exact hpos z hz hpz

/-- A C2 potential of the rotated original flux is constructed up to the
boundary from one-sided C1 regularity and interior zero divergence. -/
theorem exists_primitive {V : Plane → Plane} {p : Plane} {R : ℝ}
    (hp : p.1 = 0) (hR : 0 < R)
    (hV : ContDiffOn ℝ 1 V (positive ∩ ball p R))
    (hd : ∀ z ∈ ball p R, 0 < z.1 → divergence (fderiv ℝ V z) = 0) :
    ∃ v : Plane → ℝ, ContDiffOn ℝ 2 v (ball p (R / 12)) ∧
      ∀ z ∈ positive ∩ ball p (R / 12),
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm (Module.Basis.finTwoProd ℝ)
          (fun i y ↦ if i = 0 then (V y).1 else (V y).2) z) z := by
  obtain ⟨W, hW, heq, hdiv⟩ := exists_extension hp hR hV hd
  let A : Fin 2 → Plane → ℝ := fun i y ↦ if i = 0 then (W y).1 else (W y).2
  have hA : ∀ i, ContDiffOn ℝ 1 (A i) (ball p (R / 12)) := by
    intro i
    fin_cases i
    · exact hW.fst.contDiffOn
    · exact hW.snd.contDiffOn
  have hAd : ∀ z ∈ ball p (R / 12),
      (∑ i, fderiv ℝ (A i) z (Module.Basis.finTwoProd ℝ i)) = 0 := by
    intro z hz
    have hder := (hW.differentiable (by norm_num) z).hasFDerivAt
    have h0 := hder.fst.fderiv
    have h1 := hder.snd.fderiv
    simpa [Fin.sum_univ_two, A, h0, h1, divergence] using hdiv z hz
  obtain ⟨v, hv, hdv⟩ := PlanarFluxPrimitive.exists_contDiffOn_primitive
    (Module.Basis.finTwoProd ℝ) isOpen_ball (convex_ball p (R / 12)) hA hAd
  refine ⟨v, hv, ?_⟩
  intro z hz
  have h := hdv z hz.2
  have hr : PlanarFluxPrimitive.rotatedForm (Module.Basis.finTwoProd ℝ) A z =
      PlanarFluxPrimitive.rotatedForm (Module.Basis.finTwoProd ℝ)
        (fun i y ↦ if i = 0 then (V y).1 else (V y).2) z := by
    simp only [PlanarFluxPrimitive.rotatedForm, A, heq hz]
  rw [hr] at h
  exact h

end SteklovLean.LocalFluxDivergence

/-- info: 'SteklovLean.LocalFluxDivergence.reflect_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalFluxDivergence.reflect_mem_ball

/-- info: 'SteklovLean.LocalFluxDivergence.boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalFluxDivergence.boundary_zero

/-- info: 'SteklovLean.LocalFluxDivergence.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalFluxDivergence.exists_extension

/-- info: 'SteklovLean.LocalFluxDivergence.exists_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalFluxDivergence.exists_primitive
