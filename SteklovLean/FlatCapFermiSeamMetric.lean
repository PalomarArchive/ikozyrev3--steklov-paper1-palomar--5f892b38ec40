module

public import SteklovLean.FlatCapCartesianTensor

@[expose] public section

/-!
# Exact metric agreement in the outer Fermi coordinates

This works with a globally smooth representative of the Fermi coefficient.
Constructing that representative from the original one-sided coefficient and
gluing the chart to the original surface are separate geometric obligations.
-/

noncomputable section
set_option autoImplicit false

namespace SteklovLean.FlatCapFermiSeamMetric

open FlatCapCartesianTensor FlatCapFullWarping PolarCoverGeometry

/-- The Cartesian cap chart written in the old collar normal coordinate. -/
def fermiToCartesian (c : ℝ) (p : ℝ × ℝ) : Plane :=
  polarMap (outerRadius c - p.1, p.2)

private theorem fderiv_fermiReparam_apply (c u θ a b : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => (outerRadius c - p.1, p.2)) (u, θ) (a, b) =
      (-a, b) := by
  have h := ((hasFDerivAt_const (outerRadius c) (u, θ)).sub
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, θ)))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, θ)))
  change HasFDerivAt
      (fun p : ℝ × ℝ => (outerRadius c - p.1, p.2)) _ _ at h
  rw [h.fderiv]
  ext <;> simp

theorem fderiv_fermiToCartesian_apply (c u θ a b : ℝ) :
    fderiv ℝ (fermiToCartesian c) (u, θ) (a, b) =
      fderiv ℝ polarMap (outerRadius c - u, θ) (-a, b) := by
  have hd : DifferentiableAt ℝ
      (fun p : ℝ × ℝ => (outerRadius c - p.1, p.2)) (u, θ) := by
    fun_prop
  change fderiv ℝ (polarMap ∘
      (fun p : ℝ × ℝ => (outerRadius c - p.1, p.2))) (u, θ) (a, b) = _
  have hchain : fderiv ℝ (polarMap ∘
      (fun p : ℝ × ℝ => (outerRadius c - p.1, p.2))) (u, θ) =
      (fderiv ℝ polarMap (outerRadius c - u, θ)).comp
        (fderiv ℝ (fun p : ℝ × ℝ => (outerRadius c - p.1, p.2)) (u, θ)) :=
    fderiv_comp (u, θ)
      (FlatCapPolarMetric.polarMap_hasFDerivAt _).differentiableAt hd
  rw [hchain]
  simp [fderiv_fermiReparam_apply]

/-- The constructed tensor pulls back to the exact old Fermi quadratic
form on the entire old side, not just at the boundary circle. -/
theorem metricInner_old_fermi_side {φ : ℝ × ℝ → ℝ}
    (c u θ a b : ℝ) (hc : 0 < c) (hu : u ≤ 0)
    (hper : ∀ s t, φ (s, t + 2 * Real.pi) = φ (s, t)) :
    metricInner φ c (fermiToCartesian c (u, θ))
      (fderiv ℝ (fermiToCartesian c) (u, θ) (a, b))
      (fderiv ℝ (fermiToCartesian c) (u, θ) (a, b)) =
        a ^ 2 + (φ (u, θ) * b) ^ 2 := by
  have hρ : 0 < outerRadius c - u := by
    unfold outerRadius
    linarith
  have hcoeff : radialCoefficient φ c (outerRadius c - u, θ) = φ (u, θ) := by
    have heq : outerRadius c - (outerRadius c - u) = u := by ring
    simpa only [radialCoefficient, heq] using
      SmoothFlatCapCoefficient.old_side φ c u θ hu
  rw [fderiv_fermiToCartesian_apply]
  change metricInner φ c (polarMap (outerRadius c - u, θ))
      (fderiv ℝ polarMap (outerRadius c - u, θ) (-a, b))
      (fderiv ℝ polarMap (outerRadius c - u, θ) (-a, b)) = _
  rw [metricInner_polar_pullback c (outerRadius c - u) θ (-a) b hρ hper,
    hcoeff]
  ring

/-- Full bilinear equality of the cap and old Fermi metrics on the old
collar side, including the cross terms. -/
theorem metricInner_old_fermi_side_bilinear {φ : ℝ × ℝ → ℝ}
    (c u θ : ℝ) (v w : ℝ × ℝ) (hc : 0 < c) (hu : u ≤ 0)
    (hper : ∀ s t, φ (s, t + 2 * Real.pi) = φ (s, t)) :
    metricInner φ c (fermiToCartesian c (u, θ))
      (fderiv ℝ (fermiToCartesian c) (u, θ) v)
      (fderiv ℝ (fermiToCartesian c) (u, θ) w) =
        v.1 * w.1 + φ (u, θ) ^ 2 * v.2 * w.2 := by
  let G := fderiv ℝ (fermiToCartesian c) (u, θ)
  let x := fermiToCartesian c (u, θ)
  have hd (z : ℝ × ℝ) : metricInner φ c x (G z) (G z) =
      z.1 ^ 2 + (φ (u, θ) * z.2) ^ 2 :=
    metricInner_old_fermi_side c u θ z.1 z.2 hc hu hper
  have hp : 2 * metricInner φ c x (G v) (G w) =
      metricInner φ c x (G (v + w)) (G (v + w)) -
        metricInner φ c x (G v) (G v) -
        metricInner φ c x (G w) (G w) := by
    rw [map_add]
    simp only [map_add, add_apply]
    rw [metricInner_symm φ c x (G w) (G v)]
    ring
  rw [hd (v + w), hd v, hd w] at hp
  simp only [Prod.fst_add, Prod.snd_add] at hp
  change metricInner φ c x (G v) (G w) = _
  nlinarith [hp]

end SteklovLean.FlatCapFermiSeamMetric

/-- info: 'SteklovLean.FlatCapFermiSeamMetric.fderiv_fermiToCartesian_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapFermiSeamMetric.fderiv_fermiToCartesian_apply

/-- info: 'SteklovLean.FlatCapFermiSeamMetric.metricInner_old_fermi_side_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapFermiSeamMetric.metricInner_old_fermi_side_bilinear
