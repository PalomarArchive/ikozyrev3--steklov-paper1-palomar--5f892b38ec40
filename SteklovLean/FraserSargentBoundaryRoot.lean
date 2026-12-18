module

public import SteklovLean.FraserSargentParametrization
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! # The unique positive Fraser–Sargent free-boundary height

The root is constructed by an intermediate-value argument with an explicit
artanh upper bound. It is not a supplied geometric witness.
-/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.FraserSargentBoundaryRoot
open FraserSargentParametrization

private theorem tanh_strictMono : StrictMono Real.tanh := by
  intro x y hxy
  have h := Real.artanh_lt_artanh_iff
    (show Real.tanh x ∈ Ioo (-1) 1 from ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩)
    (show Real.tanh y ∈ Ioo (-1) 1 from ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩)
  rw [Real.artanh_tanh, Real.artanh_tanh] at h
  exact h.mp hxy

private theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private theorem tanh_continuous : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from
    funext Real.tanh_eq_sinh_div_cosh]
  exact
    Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')

def boundaryEquation (k l t : ℝ) : ℝ := k * Real.tanh (l*t) * Real.tanh (k*t)

/-- Strict increase on the positive half-line proves uniqueness. -/
theorem boundaryEquation_strictMonoOn (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    StrictMonoOn (boundaryEquation k l) (Ioi 0) := by
  intro x hx y hy hxy
  have hlxy := tanh_strictMono (mul_lt_mul_of_pos_left hxy hl)
  have hkxy := tanh_strictMono (mul_lt_mul_of_pos_left hxy hk)
  unfold boundaryEquation
  exact mul_lt_mul (mul_lt_mul_of_pos_left hlxy hk) hkxy.le
    (tanh_pos (mul_pos hk hx)) (mul_pos hk (tanh_pos (mul_pos hl hy))).le

/-- Existence and uniqueness hold for real frequencies `k > l > 0`, hence
in particular for every natural coprime pair in the article. -/
theorem existsUnique_positive_boundary_root (k l : ℝ) (hkl : l < k) (hl : 0 < l) :
    ∃! T : ℝ, 0 < T ∧ k * Real.tanh (l*T) * Real.tanh (k*T) = l := by
  have hk : 0 < k := hl.trans hkl
  let q := Real.sqrt (l/k)
  have hqpos : 0 < q := Real.sqrt_pos.mpr (div_pos hl hk)
  have hqlt : q < 1 := by
    have hsquare : q^2 = l/k := Real.sq_sqrt (div_pos hl hk).le
    have hdiv : l/k < 1 := (div_lt_one hk).mpr hkl
    nlinarith [Real.sqrt_nonneg (l/k)]
  have hqint : q ∈ Ioo (-1) 1 := ⟨by linarith, hqlt⟩
  let U := Real.artanh q / l
  have hU : 0 < U := div_pos (Real.artanh_pos ⟨hqpos, hqlt⟩) hl
  have hlU : l*U = Real.artanh q := by dsimp [U]; field_simp
  have hfirst : Real.tanh (l*U) = q := by rw [hlU]; exact Real.tanh_artanh hqint
  have hsecond : q < Real.tanh (k*U) := by
    rw [← hfirst]
    exact tanh_strictMono (mul_lt_mul_of_pos_right hkl hU)
  have hqsq : k*q^2 = l := by
    dsimp [q]
    rw [Real.sq_sqrt (div_pos hl hk).le]
    field_simp
  have hUpper : l < boundaryEquation k l U := by
    unfold boundaryEquation
    rw [hfirst]
    calc
      l = k*q*q := by nlinarith [hqsq]
      _ < k*q*Real.tanh (k*U) := mul_lt_mul_of_pos_left hsecond (mul_pos hk hqpos)
  have hcont : ContinuousOn (boundaryEquation k l) (Icc 0 U) :=
    ((continuous_const.mul (tanh_continuous.comp (continuous_const.mul continuous_id))).mul
      (tanh_continuous.comp (continuous_const.mul continuous_id))).continuousOn
  have hzero : boundaryEquation k l 0 = 0 := by simp [boundaryEquation]
  obtain ⟨T, hT, heq⟩ := intermediate_value_Icc hU.le hcont
    (show l ∈ Icc (boundaryEquation k l 0) (boundaryEquation k l U) by
      rw [hzero]; exact ⟨hl.le, hUpper.le⟩)
  have hTpos : 0 < T := by
    rcases hT.1.eq_or_lt with h | h
    · subst T
      rw [hzero] at heq
      linarith
    · exact h
  refine ⟨T, ⟨hTpos, heq⟩, ?_⟩
  intro T' hT'
  exact (boundaryEquation_strictMonoOn k l hk hl).injOn hT'.1 hTpos
    (hT'.2.trans heq.symm)

/-- A real normalized boundary with the correct unit conormal is constructed
for every admissible parameter pair; no positive root is an input. -/
theorem exists_normalized_free_boundary_height (k l : ℝ) (hkl : l < k) (hl : 0 < l) :
    ∃ T : ℝ, 0 < T ∧
      (∀ θ : ℝ, ‖position k l (boundaryScale k l T) T θ‖ = 1) ∧
      ∀ θ : ℝ,
        (-(Real.sqrt (metricFactor k l (boundaryScale k l T) T))⁻¹) •
            timeVector k l (boundaryScale k l T) T θ =
          -position k l (boundaryScale k l T) T θ := by
  obtain ⟨T, ⟨hT, hroot⟩, _⟩ := existsUnique_positive_boundary_root k l hkl hl
  exact ⟨T, hT, fun θ ↦ boundary_position_norm_eq_one k l T θ hl.ne',
    fun θ ↦ normalized_conormal_eq_neg_position k l T θ hl hT hroot⟩

/-- The actual ambient radius strictly increases along the positive end. -/
theorem position_norm_lt_of_time_lt (k l s t u θ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (ht : 0 < t) (htu : t < u) :
    ‖position k l s t θ‖ < ‖position k l s u θ‖ := by
  have hu : 0 < u := ht.trans htu
  have hsin : Real.sinh (l*t) < Real.sinh (l*u) :=
    Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left htu hl)
  have hsinpos : 0 < Real.sinh (l*t) := Real.sinh_pos_iff.mpr (mul_pos hl ht)
  have hsin2 : Real.sinh (l*t)^2 < Real.sinh (l*u)^2 := by nlinarith
  have hcos : Real.cosh (k*t) ≤ Real.cosh (k*u) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_pos (mul_pos hk ht), abs_of_pos (mul_pos hk hu)]
    exact (mul_lt_mul_of_pos_left htu hk).le
  have hcos2 : Real.cosh (k*t)^2 ≤ Real.cosh (k*u)^2 := by
    nlinarith [Real.cosh_pos (k*t), Real.cosh_pos (k*u)]
  have hsum := add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left hsin2 (sq_pos_of_ne_zero hk.ne'))
    (mul_le_mul_of_nonneg_left hcos2 (sq_nonneg l))
  have hsq := mul_lt_mul_of_pos_left hsum (sq_pos_of_ne_zero hs)
  have htformula := position_squared_norm k l s t θ
  have huformula := position_squared_norm k l s u θ
  rw [real_inner_self_eq_norm_sq] at htformula huformula
  nlinarith [norm_nonneg (position k l s t θ), norm_nonneg (position k l s u θ)]

/-- The normalized positive half-cylinder really lies outside the unit ball;
only its initial circle meets the sphere. This is an actual position test. -/
theorem exterior_position_and_sphere_iff (k l T t θ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hT : 0 < T) (hTt : T ≤ t) :
    1 ≤ ‖position k l (boundaryScale k l T) t θ‖ ∧
      (‖position k l (boundaryScale k l T) t θ‖ = 1 ↔ t = T) := by
  have hb := boundary_position_norm_eq_one k l T θ hl.ne'
  rcases hTt.eq_or_lt with h | h
  · subst t
    exact ⟨hb.ge, by simp [hb]⟩
  · have hrad := position_norm_lt_of_time_lt k l (boundaryScale k l T) T t θ
      hk hl (boundaryScale_pos k l T hl.ne').ne' hT h
    rw [hb] at hrad
    exact ⟨hrad.le, ⟨fun heq ↦ False.elim (by linarith), fun heq ↦ False.elim (by linarith)⟩⟩

/-- The complete real-cover exterior boundary package is nonvacuous, with
height, sphere location, exterior sign and outward conormal all derived. -/
theorem exists_exterior_free_boundary_height (k l : ℝ) (hkl : l < k) (hl : 0 < l) :
    ∃ T : ℝ, 0 < T ∧ k * Real.tanh (l*T) * Real.tanh (k*T) = l ∧
      (∀ t : ℝ, T ≤ t → ∀ θ : ℝ,
        1 ≤ ‖position k l (boundaryScale k l T) t θ‖ ∧
          (‖position k l (boundaryScale k l T) t θ‖ = 1 ↔ t = T)) ∧
      ∀ θ : ℝ,
        (-(Real.sqrt (metricFactor k l (boundaryScale k l T) T))⁻¹) •
            timeVector k l (boundaryScale k l T) T θ =
          -position k l (boundaryScale k l T) T θ := by
  obtain ⟨T, ⟨hT, hroot⟩, _⟩ := existsUnique_positive_boundary_root k l hkl hl
  exact ⟨T, hT, hroot,
    fun t ht θ ↦ exterior_position_and_sphere_iff k l T t θ (hl.trans hkl) hl hT ht,
    fun θ ↦ normalized_conormal_eq_neg_position k l T θ hl hT hroot⟩

end SteklovLean.FraserSargentBoundaryRoot

/-- info: 'SteklovLean.FraserSargentBoundaryRoot.boundaryEquation_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryRoot.boundaryEquation_strictMonoOn

/-- info: 'SteklovLean.FraserSargentBoundaryRoot.existsUnique_positive_boundary_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryRoot.existsUnique_positive_boundary_root

/-- info: 'SteklovLean.FraserSargentBoundaryRoot.exists_normalized_free_boundary_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryRoot.exists_normalized_free_boundary_height

/-- info: 'SteklovLean.FraserSargentBoundaryRoot.position_norm_lt_of_time_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryRoot.position_norm_lt_of_time_lt

/-- info: 'SteklovLean.FraserSargentBoundaryRoot.exterior_position_and_sphere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryRoot.exterior_position_and_sphere_iff

/-- info: 'SteklovLean.FraserSargentBoundaryRoot.exists_exterior_free_boundary_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryRoot.exists_exterior_free_boundary_height
