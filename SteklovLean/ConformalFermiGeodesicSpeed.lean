module

public import SteklovLean.ConformalFermiMetricCoefficient
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Conservation of metric speed for a coordinate geodesic

Differentiate the actual metric evaluated on the curve velocity twice.
Metric compatibility cancels the two acceleration terms from the geodesic
equation. This does not assert existence of the geodesic or manufacture a
connection: its coordinate connection and compatibility identity are inputs.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology

namespace SteklovLean.ConformalFermiGeodesicSpeed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def speedSq (G : E → E →L[ℝ] E →L[ℝ] ℝ) (γ V : ℝ → E) (t : ℝ) : ℝ :=
  G (γ t) (V t) (V t)

/-- The coordinate geodesic equation and differentiated metric identity
imply vanishing derivative of the actual squared metric speed. -/
theorem speedSq_hasDerivAt_zero
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {γ V : ℝ → E} {t : ℝ}
    {D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (Γ : E →L[ℝ] E →L[ℝ] E)
    (hG : HasFDerivAt G D (γ t))
    (hγ : HasDerivAt γ (V t) t)
    (hV : HasDerivAt V (-(Γ (V t) (V t))) t)
    (hmetric : ∀ a b c : E,
      D a b c = G (γ t) (Γ a b) c + G (γ t) b (Γ a c)) :
    HasDerivAt (speedSq G γ V) 0 t := by
  unfold speedSq
  have hcurve : HasDerivAt (fun u => G (γ u)) (D (V t)) t := by
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
      (F := E) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (l := G) (l' := D) (f := γ) (f' := V t) t hG hγ
  have hfirst : HasDerivAt (fun u => G (γ u) (V u))
      (D (V t) (V t) + G (γ t) (-(Γ (V t) (V t)))) t :=
    hcurve.clm_apply hV
  have h : HasDerivAt (fun u => G (γ u) (V u) (V u))
      ((D (V t) (V t) + G (γ t) (-(Γ (V t) (V t)))) (V t) +
        G (γ t) (V t) (-(Γ (V t) (V t)))) t := hfirst.clm_apply hV
  have hcancel :
      (D (V t) (V t) + G (γ t) (-(Γ (V t) (V t)))) (V t) +
        G (γ t) (V t) (-(Γ (V t) (V t))) = 0 := by
    simp only [add_apply, map_neg, neg_apply, hmetric]
    ring
  simpa only [hcancel] using h

/-- A geodesic with a metric-compatible connection keeps its initial
squared speed throughout any connected open time interval. -/
theorem speedSq_eq_initial
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {γ V : ℝ → E}
    {S : Set ℝ} (hS : IsOpen S) (hconnected : IsPreconnected S)
    (D : ℝ → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : ℝ → E →L[ℝ] E →L[ℝ] E)
    (hG : ∀ t ∈ S, HasFDerivAt G (D t) (γ t))
    (hγ : ∀ t ∈ S, HasDerivAt γ (V t) t)
    (hV : ∀ t ∈ S, HasDerivAt V (-(Γ t (V t) (V t))) t)
    (hmetric : ∀ t ∈ S, ∀ a b c : E,
      D t a b c = G (γ t) (Γ t a b) c + G (γ t) b (Γ t a c))
    {t t₀ : ℝ} (ht : t ∈ S) (ht₀ : t₀ ∈ S) :
    speedSq G γ V t = speedSq G γ V t₀ := by
  have hzero : ∀ u ∈ S, HasDerivAt (speedSq G γ V) 0 u := by
    intro u hu
    exact speedSq_hasDerivAt_zero (Γ u) (hG u hu) (hγ u hu) (hV u hu)
      (hmetric u hu)
  exact hS.is_const_of_deriv_eq_zero hconnected
    (fun u hu => (hzero u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hzero u hu).deriv) ht ht₀

/-- Pairing a geodesic velocity with a varying field leaves precisely
the covariant derivative of that field. This is the derivative identity
needed for the later Gauss orthogonality argument. -/
theorem variation_pairing_hasDerivAt
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {γ V W : ℝ → E} {t : ℝ}
    {D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {B : E}
    (Γ : E →L[ℝ] E →L[ℝ] E)
    (hG : HasFDerivAt G D (γ t))
    (hγ : HasDerivAt γ (V t) t)
    (hV : HasDerivAt V (-(Γ (V t) (V t))) t)
    (hW : HasDerivAt W B t)
    (hmetric : ∀ a b c : E,
      D a b c = G (γ t) (Γ a b) c + G (γ t) b (Γ a c)) :
    HasDerivAt (fun u => G (γ u) (V u) (W u))
      (G (γ t) (V t) (B + Γ (V t) (W t))) t := by
  have hcurve : HasDerivAt (fun u => G (γ u)) (D (V t)) t := by
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
      (F := E) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (l := G) (l' := D) (f := γ) (f' := V t) t hG hγ
  have hfirst : HasDerivAt (fun u => G (γ u) (V u))
      (D (V t) (V t) + G (γ t) (-(Γ (V t) (V t)))) t :=
    hcurve.clm_apply hV
  have h := hfirst.clm_apply hW
  have hcancel :
      (D (V t) (V t) + G (γ t) (-(Γ (V t) (V t)))) (W t) +
        G (γ t) (V t) B = G (γ t) (V t) (B + Γ (V t) (W t)) := by
    simp only [add_apply, map_neg, neg_apply, hmetric, map_add]
    ring
  simpa only [hcancel] using h

/-- Angular differentiation of the energy in a torsion-free compatible
connection. The field B is the angular derivative of the velocity. -/
theorem angular_energy_hasDerivAt
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {γ V : ℝ → E} {θ : ℝ}
    {D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {W B : E}
    (Γ : E →L[ℝ] E →L[ℝ] E)
    (hG : HasFDerivAt G D (γ θ))
    (hγ : HasDerivAt γ W θ) (hV : HasDerivAt V B θ)
    (hmetric : ∀ a b c : E,
      D a b c = G (γ θ) (Γ a b) c + G (γ θ) b (Γ a c))
    (hsym : ∀ a b : E, G (γ θ) a b = G (γ θ) b a)
    (htorsion : ∀ a b : E, Γ a b = Γ b a) :
    HasDerivAt (speedSq G γ V)
      (2 * G (γ θ) (V θ) (B + Γ (V θ) W)) θ := by
  unfold speedSq
  have hc : HasDerivAt (fun η => G (γ η)) (D W) θ := by
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
      (F := E) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (l := G) (l' := D) (f := γ) (f' := W) θ hG hγ
  have h := (hc.clm_apply hV).clm_apply hV
  have he : (D W (V θ) + G (γ θ) B) (V θ) + G (γ θ) (V θ) B =
      2 * G (γ θ) (V θ) (B + Γ (V θ) W) := by
    simp only [add_apply, hmetric, map_add]
    rw [htorsion W (V θ), hsym (Γ (V θ) W) (V θ), hsym B (V θ)]
    ring
  simpa only [he] using h

/-- If the speed is locally constant across a variation, its covariant
mixed derivative pairs to zero with the velocity. -/
theorem variation_covariant_pairing_zero
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {γ V : ℝ → E} {θ : ℝ}
    {D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {W B : E}
    (Γ : E →L[ℝ] E →L[ℝ] E)
    (hG : HasFDerivAt G D (γ θ))
    (hγ : HasDerivAt γ W θ) (hV : HasDerivAt V B θ)
    (hmetric : ∀ a b c : E,
      D a b c = G (γ θ) (Γ a b) c + G (γ θ) b (Γ a c))
    (hsym : ∀ a b : E, G (γ θ) a b = G (γ θ) b a)
    (htorsion : ∀ a b : E, Γ a b = Γ b a)
    {c : ℝ} (hconst : speedSq G γ V =ᶠ[𝓝 θ] fun _ => c) :
    G (γ θ) (V θ) (B + Γ (V θ) W) = 0 := by
  have hd := angular_energy_hasDerivAt Γ hG hγ hV hmetric hsym htorsion
  have hz := (hasDerivAt_const θ c).congr_of_eventuallyEq hconst
  have he := hd.unique hz
  linarith

/-- Gauss orthogonality for a supplied unit-speed geodesic variation.
The mixed field B is required to be both mixed partial derivatives;
existence and smooth dependence of the geodesic family are not asserted. -/
theorem gauss_orthogonality
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {γ V W B : ℝ → ℝ → E}
    {S J : Set ℝ} (hS : IsOpen S) (hconn : IsPreconnected S) (hJ : IsOpen J)
    (D : ℝ → ℝ → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : ℝ → ℝ → E →L[ℝ] E →L[ℝ] E)
    (hG : ∀ t ∈ S, ∀ θ ∈ J, HasFDerivAt G (D t θ) (γ t θ))
    (hγt : ∀ t ∈ S, ∀ θ ∈ J, HasDerivAt (fun u => γ u θ) (V t θ) t)
    (hVt : ∀ t ∈ S, ∀ θ ∈ J,
      HasDerivAt (fun u => V u θ) (-(Γ t θ (V t θ) (V t θ))) t)
    (hWt : ∀ t ∈ S, ∀ θ ∈ J, HasDerivAt (fun u => W u θ) (B t θ) t)
    (hγθ : ∀ t ∈ S, ∀ θ ∈ J, HasDerivAt (γ t) (W t θ) θ)
    (hVθ : ∀ t ∈ S, ∀ θ ∈ J, HasDerivAt (V t) (B t θ) θ)
    (hmetric : ∀ t ∈ S, ∀ θ ∈ J, ∀ a b c : E,
      D t θ a b c = G (γ t θ) (Γ t θ a b) c + G (γ t θ) b (Γ t θ a c))
    (hsym : ∀ t ∈ S, ∀ θ ∈ J, ∀ a b : E, G (γ t θ) a b = G (γ t θ) b a)
    (htorsion : ∀ t ∈ S, ∀ θ ∈ J, ∀ a b : E, Γ t θ a b = Γ t θ b a)
    {t₀ t θ : ℝ} (ht₀ : t₀ ∈ S) (ht : t ∈ S) (hθ : θ ∈ J)
    (hunit : ∀ η ∈ J, G (γ t₀ η) (V t₀ η) (V t₀ η) = 1)
    (horth : G (γ t₀ θ) (V t₀ θ) (W t₀ θ) = 0) :
    G (γ t θ) (V t θ) (W t θ) = 0 := by
  have hu : ∀ u ∈ S, ∀ η ∈ J, speedSq G (γ u) (V u) η = 1 := by
    intro u hu η hη
    have he := speedSq_eq_initial hS hconn (fun v => D v η) (fun v => Γ v η)
      (fun v hv => hG v hv η hη) (fun v hv => hγt v hv η hη)
      (fun v hv => hVt v hv η hη) (fun v hv => hmetric v hv η hη) hu ht₀
    exact he.trans (hunit η hη)
  have hz : ∀ u ∈ S,
      HasDerivAt (fun v => G (γ v θ) (V v θ) (W v θ)) 0 u := by
    intro u hsu
    have hc : speedSq G (γ u) (V u) =ᶠ[𝓝 θ] fun _ => (1 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨J, hJ.mem_nhds hθ, fun η hη => hu u hsu η hη⟩
    have he := variation_covariant_pairing_zero (Γ u θ) (hG u hsu θ hθ)
      (hγθ u hsu θ hθ) (hVθ u hsu θ hθ) (hmetric u hsu θ hθ)
      (hsym u hsu θ hθ) (htorsion u hsu θ hθ) hc
    have hd := variation_pairing_hasDerivAt (γ := fun v => γ v θ)
      (V := fun v => V v θ) (W := fun v => W v θ) (t := u) (Γ u θ) (hG u hsu θ hθ)
      (hγt u hsu θ hθ) (hVt u hsu θ hθ) (hWt u hsu θ hθ) (hmetric u hsu θ hθ)
    simpa only [he] using hd
  have he := hS.is_const_of_deriv_eq_zero hconn
    (fun u hu => (hz u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hz u hu).deriv) ht ht₀
  exact he.trans horth

end SteklovLean.ConformalFermiGeodesicSpeed

/-- info: 'SteklovLean.ConformalFermiGeodesicSpeed.speedSq_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiGeodesicSpeed.speedSq_hasDerivAt_zero

/-- info: 'SteklovLean.ConformalFermiGeodesicSpeed.speedSq_eq_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiGeodesicSpeed.speedSq_eq_initial

/-- info: 'SteklovLean.ConformalFermiGeodesicSpeed.variation_pairing_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiGeodesicSpeed.variation_pairing_hasDerivAt

/-- info: 'SteklovLean.ConformalFermiGeodesicSpeed.angular_energy_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiGeodesicSpeed.angular_energy_hasDerivAt

/-- info: 'SteklovLean.ConformalFermiGeodesicSpeed.variation_covariant_pairing_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiGeodesicSpeed.variation_covariant_pairing_zero

/-- info: 'SteklovLean.ConformalFermiGeodesicSpeed.gauss_orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiGeodesicSpeed.gauss_orthogonality
