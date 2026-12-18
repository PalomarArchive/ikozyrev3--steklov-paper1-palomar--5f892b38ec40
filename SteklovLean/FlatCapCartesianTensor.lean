module

public import SteklovLean.FlatCapCartesianAnisotropy
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

/-!
# The intrinsic cap metric in Cartesian coordinates

The angular anisotropy changes only the tangent direction to the circles
centered at the pole. Since it is exactly one on a whole central ball, the
apparently singular Cartesian formula agrees there with the Euclidean tensor.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.FlatCapCartesianTensor

open FlatCapCartesianAnisotropy FlatCapFullWarping
open PolarCoverGeometry RegularEndGraph FlatCapPolarMetric

abbrev Plane := WithLp 2 (ℝ × ℝ)

def radialNumerator (x v : Plane) : ℝ :=
  x.fst * v.fst + x.snd * v.snd

def angularNumerator (x v : Plane) : ℝ :=
  x.fst * v.snd - x.snd * v.fst

def radiusSq (x : Plane) : ℝ := x.fst ^ 2 + x.snd ^ 2

def euclideanDot (v w : Plane) : ℝ :=
  v.fst * w.fst + v.snd * w.snd

theorem norm_sq_eq_radiusSq (x : Plane) : ‖x‖ ^ 2 = radiusSq x := by
  simpa only [radiusSq, Real.norm_eq_abs, sq_abs] using
    WithLp.prod_norm_sq_eq_of_L2 x

theorem radiusSq_pos {x : Plane} (hx : x ≠ 0) : 0 < radiusSq x := by
  rw [← norm_sq_eq_radiusSq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)

private theorem contDiff_plane_fst :
    ContDiff ℝ ∞ (fun x : Plane => x.fst) := by
  convert (WithLp.fstL 2 ℝ ℝ ℝ).contDiff using 1
  ext x
  exact (WithLp.fstL_apply 2 ℝ ℝ ℝ x).symm

private theorem contDiff_plane_snd :
    ContDiff ℝ ∞ (fun x : Plane => x.snd) := by
  convert (WithLp.sndL 2 ℝ ℝ ℝ).contDiff using 1
  ext x
  exact (WithLp.sndL_apply 2 ℝ ℝ ℝ x).symm

theorem contDiff_radiusSq : ContDiff ℝ ∞ radiusSq := by
  unfold radiusSq
  exact (contDiff_plane_fst.pow 2).add (contDiff_plane_snd.pow 2)

theorem contDiff_angularNumerator (v : Plane) :
    ContDiff ℝ ∞ (fun x : Plane => angularNumerator x v) := by
  unfold angularNumerator
  exact (contDiff_plane_fst.mul contDiff_const).sub
    (contDiff_plane_snd.mul contDiff_const)

/-- The Cartesian bilinear-form value, defined as Euclidean at the pole and
as the exact radial/angular anisotropic form off the pole. -/
def metricValue (φ : ℝ × ℝ → ℝ) (c : ℝ) (x v w : Plane) : ℝ :=
  if x = 0 then euclideanDot v w else
    euclideanDot v w +
      ((cartesianAnisotropy φ c x) ^ 2 - 1) *
        (angularNumerator x v * angularNumerator x w) / radiusSq x

theorem metricValue_eq_euclidean_of_norm_lt
    (φ : ℝ × ℝ → ℝ) (c : ℝ) (x v w : Plane)
    (hx : ‖x‖ < c) : metricValue φ c x v w = euclideanDot v w := by
  by_cases hx0 : x = 0
  · simp [metricValue, hx0]
  · simp [metricValue, hx0,
      cartesianAnisotropy_eq_one_of_norm_lt φ c x hx]

/-- For each pair of Cartesian tangent vectors, the full cap metric value
is a globally smooth function of its base point, including the pole. -/
theorem contDiff_metricValue (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hc : 0 < c) (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ))
    (v w : Plane) : ContDiff ℝ ∞ (fun x => metricValue φ c x v w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have heq : (fun x => metricValue φ c x v w) =ᶠ[𝓝 (0 : Plane)]
        (fun _ => euclideanDot v w) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Plane) hc] with y hy
      apply metricValue_eq_euclidean_of_norm_lt
      simpa [Metric.mem_ball] using hy
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hU : IsOpen {y : Plane | 0 < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    have hk := contDiff_cartesianAnisotropy φ c hc hφ hper
    have hnum : ContDiff ℝ ∞
        (fun y : Plane =>
          ((cartesianAnisotropy φ c y) ^ 2 - 1) *
            (angularNumerator y v * angularNumerator y w)) :=
      ((hk.pow 2).sub contDiff_const).mul
        ((contDiff_angularNumerator v).mul (contDiff_angularNumerator w))
    have hquot : ContDiffAt ℝ ∞
        (fun y : Plane =>
          ((cartesianAnisotropy φ c y) ^ 2 - 1) *
            (angularNumerator y v * angularNumerator y w) / radiusSq y) x :=
      hnum.contDiffAt.div contDiff_radiusSq.contDiffAt
        (ne_of_gt (radiusSq_pos hx))
    have hsum : ContDiffAt ℝ ∞
        (fun y : Plane => euclideanDot v w +
          ((cartesianAnisotropy φ c y) ^ 2 - 1) *
            (angularNumerator y v * angularNumerator y w) / radiusSq y) x :=
      contDiffAt_const.add hquot
    have heq : (fun y => metricValue φ c y v w) =ᶠ[𝓝 x]
        (fun y => euclideanDot v w +
          ((cartesianAnisotropy φ c y) ^ 2 - 1) *
            (angularNumerator y v * angularNumerator y w) / radiusSq y) := by
      filter_upwards [hU.mem_nhds hnorm] with y hy
      have hy0 : y ≠ 0 := norm_pos_iff.mp hy
      simp [metricValue, hy0]
    exact hsum.congr_of_eventuallyEq heq

theorem metricValue_symm (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v w : Plane) :
    metricValue φ c x v w = metricValue φ c x w v := by
  by_cases hx : x = 0
  · simp [metricValue, hx, euclideanDot]
    ring
  · simp only [metricValue, hx, ↓reduceIte]
    unfold euclideanDot
    ring

theorem metricValue_add_left (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v₁ v₂ w : Plane) :
    metricValue φ c x (v₁ + v₂) w =
      metricValue φ c x v₁ w + metricValue φ c x v₂ w := by
  by_cases hx : x = 0
  · simp only [metricValue, hx, ↓reduceIte]
    dsimp [euclideanDot]
    ring
  · simp only [metricValue, hx, ↓reduceIte]
    dsimp [euclideanDot, angularNumerator]
    ring

theorem metricValue_smul_left (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v w : Plane) (a : ℝ) :
    metricValue φ c x (a • v) w = a * metricValue φ c x v w := by
  by_cases hx : x = 0
  · simp only [metricValue, hx, ↓reduceIte]
    dsimp [euclideanDot]
    ring
  · simp only [metricValue, hx, ↓reduceIte]
    dsimp [euclideanDot, angularNumerator]
    ring

theorem metricValue_add_right (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v w₁ w₂ : Plane) :
    metricValue φ c x v (w₁ + w₂) =
      metricValue φ c x v w₁ + metricValue φ c x v w₂ := by
  rw [metricValue_symm, metricValue_add_left,
    metricValue_symm φ c x w₁ v, metricValue_symm φ c x w₂ v]

theorem metricValue_smul_right (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v w : Plane) (a : ℝ) :
    metricValue φ c x v (a • w) = a * metricValue φ c x v w := by
  rw [metricValue_symm, metricValue_smul_left,
    metricValue_symm φ c x w v]

/-- For a fixed first tangent vector, the Cartesian metric is a continuous
linear functional of the second vector. -/
public def metricSecondLinear (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun := fun w => metricValue φ c x v w
  map_add' := fun w₁ w₂ => metricValue_add_right φ c x v w₁ w₂
  map_smul' := by
    intro a w
    simpa only [RingHom.id_apply, smul_eq_mul] using
      metricValue_smul_right φ c x v w a

public def metricSecondCLM (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v : Plane) : Plane →L[ℝ] ℝ :=
  ⟨metricSecondLinear φ c x v,
    (metricSecondLinear φ c x v).continuous_of_finiteDimensional⟩

public def metricFirstLinear (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x : Plane) : Plane →ₗ[ℝ] (Plane →L[ℝ] ℝ) where
  toFun := metricSecondCLM φ c x
  map_add' := by
    intro v₁ v₂
    ext w
    exact metricValue_add_left φ c x v₁ v₂ w
  map_smul' := by
    intro a v
    ext w
    change metricValue φ c x (a • v) w = a * metricValue φ c x v w
    exact metricValue_smul_left φ c x v w a

/-- The constructed pointwise cap metric is a genuine continuous bilinear
form on the Euclidean tangent plane. -/
def metricInner (φ : ℝ × ℝ → ℝ) (c : ℝ) (x : Plane) :
    Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  ⟨metricFirstLinear φ c x,
    (metricFirstLinear φ c x).continuous_of_finiteDimensional⟩

@[simp] theorem metricInner_apply (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v w : Plane) : metricInner φ c x v w = metricValue φ c x v w := rfl

/-- The bilinear-form-valued Cartesian metric is itself a `C∞` section in
the trivial Euclidean tangent bundle. -/
theorem contDiff_metricInner (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hc : 0 < c) (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ)) :
    ContDiff ℝ ∞ (metricInner φ c) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simpa only [metricInner_apply] using
    contDiff_metricValue φ c hc hφ hper v w

theorem metricInner_symm (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x v w : Plane) :
    metricInner φ c x v w = metricInner φ c x w v := by
  simpa only [metricInner_apply] using metricValue_symm φ c x v w

theorem euclideanDot_self (v : Plane) : euclideanDot v v = radiusSq v := by
  simp [euclideanDot, radiusSq, pow_two]

/-- The elementary two-dimensional Lagrange identity. -/
theorem radial_angular_identity (x v : Plane) :
    radialNumerator x v ^ 2 + angularNumerator x v ^ 2 =
      radiusSq x * radiusSq v := by
  unfold radialNumerator angularNumerator radiusSq
  ring

/-- Angular determinant of an actual polar coordinate tangent vector. -/
theorem angularNumerator_polar_fderiv (ρ θ a b : ℝ) :
    angularNumerator (polarMap (ρ, θ))
      (fderiv ℝ polarMap (ρ, θ) (a, b)) = ρ ^ 2 * b := by
  rw [fderiv_polarMap_apply]
  change (ρ * Real.cos θ) * (a * Real.sin θ + b * (ρ * Real.cos θ)) -
    (ρ * Real.sin θ) * (a * Real.cos θ + b * (-ρ * Real.sin θ)) = ρ ^ 2 * b
  calc
    _ = ρ ^ 2 * b * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = ρ ^ 2 * b := by rw [Real.sin_sq_add_cos_sq]; ring

theorem radiusSq_polarMap (ρ θ : ℝ) :
    radiusSq (polarMap (ρ, θ)) = ρ ^ 2 := by
  change (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem anisotropy_polarMap {φ : ℝ × ℝ → ℝ} (c ρ θ : ℝ)
    (hρ : 0 < ρ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ)) :
    cartesianAnisotropy φ c (polarMap (ρ, θ)) =
      radialCoefficient φ c (ρ, θ) / ρ := by
  have hn : ‖polarMap (ρ, θ)‖ = ρ := norm_polarBase ρ θ hρ
  have hx : polarMap (ρ, θ) ≠ 0 :=
    norm_pos_iff.mp (by rw [hn]; exact hρ)
  simp only [cartesianAnisotropy, hx, ↓reduceIte]
  exact polarDescend_polarMap hρ (ratioCover_periodic φ c hper ρ)

/-- In the actual polar chart, the Cartesian tensor has precisely the
constructed cap coefficient as its angular metric component. -/
theorem metricInner_polar_pullback {φ : ℝ × ℝ → ℝ} (c ρ θ a b : ℝ)
    (hρ : 0 < ρ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ)) :
    metricInner φ c (polarMap (ρ, θ))
      (fderiv ℝ polarMap (ρ, θ) (a, b))
      (fderiv ℝ polarMap (ρ, θ) (a, b)) =
        a ^ 2 + (radialCoefficient φ c (ρ, θ) * b) ^ 2 := by
  have hn : ‖polarMap (ρ, θ)‖ = ρ := norm_polarBase ρ θ hρ
  have hx : polarMap (ρ, θ) ≠ 0 :=
    norm_pos_iff.mp (by rw [hn]; exact hρ)
  simp only [metricInner_apply, metricValue, hx, ↓reduceIte]
  rw [euclideanDot_self,
    ← norm_sq_eq_radiusSq, polarMap_pullback_metric,
    angularNumerator_polar_fderiv, radiusSq_polarMap,
    anisotropy_polarMap c ρ θ hρ hper]
  have hne : ρ ≠ 0 := ne_of_gt hρ
  field_simp
  ring

/-- Exact radial/angular expression for the constructed Cartesian form. -/
theorem metricValue_self_eq (φ : ℝ × ℝ → ℝ) (c : ℝ)
    {x : Plane} (hx : x ≠ 0) (v : Plane) :
    metricValue φ c x v v =
      (radialNumerator x v ^ 2 +
        (cartesianAnisotropy φ c x) ^ 2 * angularNumerator x v ^ 2) /
          radiusSq x := by
  have hr : radiusSq x ≠ 0 := (radiusSq_pos hx).ne'
  have hid := radial_angular_identity x v
  simp only [metricValue, hx, ↓reduceIte, euclideanDot_self]
  field_simp
  nlinarith

/-- The Cartesian metric is strictly positive on every nonzero tangent
vector throughout the open cap. -/
theorem metricValue_pos_on_cap {φ : ℝ × ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hφ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u, θ))
    {x : Plane} (hxR : ‖x‖ < outerRadius c)
    {v : Plane} (hv : v ≠ 0) :
    0 < metricValue φ c x v v := by
  by_cases hx : x = 0
  · simp only [metricValue, hx, ↓reduceIte, euclideanDot_self]
    exact radiusSq_pos hv
  · rw [metricValue_self_eq φ c hx]
    have hr : 0 < radiusSq x := radiusSq_pos hx
    have hk : 0 < cartesianAnisotropy φ c x :=
      cartesianAnisotropy_pos_on_cap hc hφ hxR
    have hsum : 0 < radialNumerator x v ^ 2 +
        angularNumerator x v ^ 2 := by
      rw [radial_angular_identity]
      exact mul_pos hr (radiusSq_pos hv)
    apply div_pos _ hr
    by_cases hrad : radialNumerator x v = 0
    · have hang : angularNumerator x v ≠ 0 := by
        intro ha
        simp [hrad, ha] at hsum
      have hp : 0 < (cartesianAnisotropy φ c x) ^ 2 *
          angularNumerator x v ^ 2 :=
        mul_pos (sq_pos_of_ne_zero hk.ne') (sq_pos_of_ne_zero hang)
      nlinarith
    · have hp : 0 < radialNumerator x v ^ 2 := sq_pos_of_ne_zero hrad
      have hn : 0 ≤ (cartesianAnisotropy φ c x) ^ 2 *
          angularNumerator x v ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith

theorem metricInner_pos_on_cap {φ : ℝ × ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hφ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u, θ))
    {x : Plane} (hxR : ‖x‖ < outerRadius c)
    {v : Plane} (hv : v ≠ 0) :
    0 < metricInner φ c x v v := by
  rw [metricInner_apply]
  exact metricValue_pos_on_cap hc hφ hxR hv

end SteklovLean.FlatCapCartesianTensor

/-- info: 'SteklovLean.FlatCapCartesianTensor.contDiff_metricInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapCartesianTensor.contDiff_metricInner

/-- info: 'SteklovLean.FlatCapCartesianTensor.metricInner_pos_on_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapCartesianTensor.metricInner_pos_on_cap

/-- info: 'SteklovLean.FlatCapCartesianTensor.metricInner_polar_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapCartesianTensor.metricInner_polar_pullback
