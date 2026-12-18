module

public import SteklovLean.RiemannianCoordinateMetricTensor

@[expose] public section

/-! A coordinate metric and its first derivative determine its torsion-free
metric connection. This applies to different smooth metric continuations. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace SteklovLean.CoordinateMetricConnectionUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Koszul reconstruction in continuous bilinear coordinates. -/
theorem koszul (G : E →L[ℝ] E →L[ℝ] ℝ)
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hsG : ∀ v w, G v w = G w v) (hsΓ : ∀ v w, Γ v w = Γ w v)
    (hc : ∀ u v w, D u v w = G (Γ u v) w + G v (Γ u w)) (u v w : E) :
    2 * G (Γ u v) w = D u v w + D v u w - D w u v := by
  have h1 := hc u v w
  have h2 := hc v u w
  have h3 := hc w u v
  rw [hsΓ v u, hsG u (Γ v w)] at h2
  rw [hsΓ w u, hsΓ w v, hsG u (Γ v w)] at h3
  rw [hsG v (Γ u w)] at h1
  linarith

/-- No connection equality is assumed: it follows from the common metric jet. -/
theorem eq_of_metric_derivative (G : E →L[ℝ] E →L[ℝ] ℝ)
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (Γ Δ : E →L[ℝ] E →L[ℝ] E)
    (hsG : ∀ v w, G v w = G w v)
    (hpos : ∀ v : E, v ≠ 0 → 0 < G v v)
    (hsΓ : ∀ v w, Γ v w = Γ w v) (hsΔ : ∀ v w, Δ v w = Δ w v)
    (hΓ : ∀ u v w, D u v w = G (Γ u v) w + G v (Γ u w))
    (hΔ : ∀ u v w, D u v w = G (Δ u v) w + G v (Δ u w)) : Γ = Δ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hz : G (Γ u v - Δ u v) (Γ u v - Δ u v) = 0 := by
    rw [map_sub G, ContinuousLinearMap.sub_apply]
    have h1 := koszul G D Γ hsG hsΓ hΓ u v (Γ u v - Δ u v)
    have h2 := koszul G D Δ hsG hsΔ hΔ u v (Γ u v - Δ u v)
    linarith
  by_contra hn
  have hp := hpos (Γ u v - Δ u v) (sub_ne_zero.mpr hn)
  linarith

/-- Equality of metric germs identifies the two Frechet derivatives and hence
any symmetric metric connections derived from them. -/
theorem eq_of_metric_germ {G H : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (heq : G =ᶠ[𝓝 x] H) (Γ Δ : E →L[ℝ] E →L[ℝ] E)
    (hsG : ∀ v w, G x v w = G x w v)
    (hpos : ∀ v : E, v ≠ 0 → 0 < G x v v)
    (hsΓ : ∀ v w, Γ v w = Γ w v) (hsΔ : ∀ v w, Δ v w = Δ w v)
    (hΓ : ∀ u v w, fderiv ℝ G x u v w = G x (Γ u v) w + G x v (Γ u w))
    (hΔ : ∀ u v w, fderiv ℝ H x u v w = H x (Δ u v) w + H x v (Δ u w)) :
    Γ = Δ := by
  apply eq_of_metric_derivative (G x) (fderiv ℝ G x) Γ Δ hsG hpos hsΓ hsΔ hΓ
  intro u v w
  rw [heq.fderiv_eq, hΔ, ← heq.eq_of_nhds]

/-- Agreement on a set with unique differential suffices, including a closed
half-space at a boundary point; two-sided metric agreement is unnecessary. -/
theorem eq_of_metric_eqOn {G H : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} {S : Set E}
    (heq : EqOn G H S) (hx : x ∈ S) (hu : UniqueDiffWithinAt ℝ S x)
    (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x)
    (Γ Δ : E →L[ℝ] E →L[ℝ] E)
    (hsG : ∀ v w, G x v w = G x w v)
    (hpos : ∀ v : E, v ≠ 0 → 0 < G x v v)
    (hsΓ : ∀ v w, Γ v w = Γ w v) (hsΔ : ∀ v w, Δ v w = Δ w v)
    (hΓ : ∀ u v w, fderiv ℝ G x u v w = G x (Γ u v) w + G x v (Γ u w))
    (hΔ : ∀ u v w, fderiv ℝ H x u v w = H x (Δ u v) w + H x v (Δ u w)) :
    Γ = Δ := by
  have hd : fderiv ℝ G x = fderiv ℝ H x := by
    rw [← hG.fderivWithin hu, ← hH.fderivWithin hu]
    exact fderivWithin_congr' heq hx
  apply eq_of_metric_derivative (G x) (fderiv ℝ G x) Γ Δ hsG hpos hsΓ hsΔ hΓ
  intro u v w
  rw [hd, hΔ, ← heq hx]

end SteklovLean.CoordinateMetricConnectionUniqueness

/-- info: 'SteklovLean.CoordinateMetricConnectionUniqueness.koszul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateMetricConnectionUniqueness.koszul

/-- info: 'SteklovLean.CoordinateMetricConnectionUniqueness.eq_of_metric_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateMetricConnectionUniqueness.eq_of_metric_derivative

/-- info: 'SteklovLean.CoordinateMetricConnectionUniqueness.eq_of_metric_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateMetricConnectionUniqueness.eq_of_metric_germ

/-- info: 'SteklovLean.CoordinateMetricConnectionUniqueness.eq_of_metric_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateMetricConnectionUniqueness.eq_of_metric_eqOn
