module

public import SteklovLean.CoordinateMetricConnectionUniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-! Metric and connection transport under a fixed linear coordinate map.
The metric first-jet relation is derived by a within-domain chain rule. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace SteklovLean.AffineMetricConnectionTransport
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) := inferInstance

/-- Agreement of a pulled-back metric on a unique-differential domain gives
the exact first-jet relation, including one-sided boundary domains. -/
theorem metric_derivative_pullback
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {K : F → F →L[ℝ] F →L[ℝ] ℝ}
    {R : F → E} {L : F →L[ℝ] E} {S : Set F} {T : Set E} {x : F}
    {DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    {DK : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ}
    (hx : x ∈ S) (hu : UniqueDiffWithinAt ℝ S x)
    (hG : HasFDerivWithinAt G DG T (R x)) (hK : HasFDerivWithinAt K DK S x)
    (hR : HasFDerivWithinAt R L S x) (hmap : MapsTo R S T)
    (hmetric : ∀ y ∈ S, ∀ v w, K y v w = G (R y) (L v) (L w)) (u v w : F) :
    DK u v w = DG (L u) (L v) (L w) := by
  have hc : HasFDerivWithinAt (G ∘ R) (DG.comp L) S x := hG.comp x hR hmap
  have hgv := hc.clm_apply (hasFDerivWithinAt_const (L v) x S)
  have hg := hgv.clm_apply (hasFDerivWithinAt_const (L w) x S)
  have hk := (hK.clm_apply (hasFDerivWithinAt_const v x S)).clm_apply
    (hasFDerivWithinAt_const w x S)
  have hg' := hg.congr' (fun y hy => hmetric y hy v w) hx
  have he := hu.eq hk hg'
  have hh := congrArg (fun A : F →L[ℝ] ℝ => A u) he
  simpa using hh

/-- A surjective fixed coordinate map transports the connection determined
by the metric and its first jet. No transformed connection is assumed. -/
theorem connection_transport
    (L : F →L[ℝ] E) (hL : Function.Surjective L)
    (G : E →L[ℝ] E →L[ℝ] ℝ) (K : F →L[ℝ] F →L[ℝ] ℝ)
    (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (DK : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E) (Δ : F →L[ℝ] F →L[ℝ] F)
    (hsG : ∀ v w, G v w = G w v) (hpos : ∀ v : E, v ≠ 0 → 0 < G v v)
    (hsΓ : ∀ v w, Γ v w = Γ w v) (hsΔ : ∀ v w, Δ v w = Δ w v)
    (hΓ : ∀ u v w, DG u v w = G (Γ u v) w + G v (Γ u w))
    (hΔ : ∀ u v w, DK u v w = K (Δ u v) w + K v (Δ u w))
    (hmetric : ∀ v w, K v w = G (L v) (L w))
    (hderiv : ∀ u v w, DK u v w = DG (L u) (L v) (L w)) (u v : F) :
    L (Δ u v) = Γ (L u) (L v) := by
  have hsK : ∀ v w, K v w = K w v := fun v w => by rw [hmetric, hmetric, hsG]
  have he : ∀ w : E, G (L (Δ u v)) w = G (Γ (L u) (L v)) w := by
    intro w
    obtain ⟨w', rfl⟩ := hL w
    have h1 := CoordinateMetricConnectionUniqueness.koszul K DK Δ hsK hsΔ hΔ u v w'
    have h2 := CoordinateMetricConnectionUniqueness.koszul G DG Γ hsG hsΓ hΓ (L u) (L v) (L w')
    rw [hmetric, hderiv, hderiv, hderiv] at h1
    linarith
  by_contra hn
  have hp := hpos (L (Δ u v) - Γ (L u) (L v)) (sub_ne_zero.mpr hn)
  have hz : G (L (Δ u v) - Γ (L u) (L v)) (L (Δ u v) - Γ (L u) (L v)) = 0 := by
    rw [map_sub G, ContinuousLinearMap.sub_apply, he, sub_self]
  linarith

end SteklovLean.AffineMetricConnectionTransport

/-- info: 'SteklovLean.AffineMetricConnectionTransport.metric_derivative_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineMetricConnectionTransport.metric_derivative_pullback

/-- info: 'SteklovLean.AffineMetricConnectionTransport.connection_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineMetricConnectionTransport.connection_transport
