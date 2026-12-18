module

public import SteklovLean.ConformalFermiFiniteCollarC3
public import SteklovLean.ConformalFermiIteratedChain

@[expose] public section

/-!
# Arbitrary finite joint order for the positive finite-collar cap coefficient

For each fixed order `n` this constructs a positive periodic coefficient of
joint class `C^n` from the actual finite old collar. The reflection operator
depends on `n`; these theorems do not assert one smooth continuation.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace SteklovLean.ConformalFermiFiniteCollarCn

open ConformalFermiArbitraryJointC1
open SmoothHalfLineReflectionMoments
open ConformalFermiFiniteCollarExtension
open ConformalFermiFiniteCollarC3
open ConformalFermiIteratedChain
open ProductHalfPlaneC1Splice

def positiveExtensionN (n : ℕ) (φ : Plane → ℝ) (ε : ℝ) (p : Plane) : ℝ :=
  Real.exp (joinedProduct n
    (fun q => Real.log (oldHalfPlaneInput φ ε q)) p)

theorem positiveExtensionN_contDiff (n : ℕ)
    {φ : Plane → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p) :
    ContDiff ℝ n (positiveExtensionN n φ ε) := by
  have hψ : ContDiffOn ℝ ∞ (oldHalfPlaneInput φ ε) left :=
    oldHalfPlaneInput_smoothOn hε hφ
  have hψpos : ∀ p ∈ left, 0 < oldHalfPlaneInput φ ε p :=
    oldHalfPlaneInput_pos hε hpos
  have hlog : ContDiffOn ℝ n
      (fun p => Real.log (oldHalfPlaneInput φ ε p)) left :=
    (hψ.log (fun p hp => (hψpos p hp).ne')).of_le (by simp)
  exact Real.contDiff_exp.comp (joinedProduct_contDiff_order n hlog)

theorem positiveExtensionN_pos (n : ℕ) (φ : Plane → ℝ) (ε : ℝ) (p : Plane) :
    0 < positiveExtensionN n φ ε p := Real.exp_pos _

theorem positiveExtensionN_eq_old (n : ℕ)
    {φ : Plane → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    {p : Plane} (hp : p ∈ Icc (-ε) 0 ×ˢ (univ : Set ℝ)) :
    positiveExtensionN n φ ε p = φ p := by
  rw [positiveExtensionN, joinedProduct_old n _ hp.1.2]
  have hψ : oldHalfPlaneInput φ ε p = φ p :=
    oldHalfPlaneInput_eq φ ε p.1 p.2 hε hp.1.1
  rw [hψ, Real.exp_log (hpos p ⟨⟨by linarith [hp.1.1], hp.1.2⟩,
    mem_univ _⟩)]

theorem positiveExtensionN_periodic (n : ℕ)
    {φ : Plane → ℝ} {ε T : ℝ}
    (hε : 0 < ε)
    (hper : ∀ v ∈ Icc (-2 * ε) 0, ∀ η, φ (v, η + T) = φ (v, η))
    (u θ : ℝ) :
    positiveExtensionN n φ ε (u, θ + T) =
      positiveExtensionN n φ ε (u, θ) := by
  unfold positiveExtensionN
  congr 1
  apply joinedProduct_periodic_of_old
  intro v hv η
  exact congrArg Real.log
    (hper (normalRetract ε v) (normalRetract_mem ε v hε hv) η)

/-- For every prescribed finite regularity order there is a positive,
periodic joint extension agreeing with the original smaller collar. -/
theorem exists_positive_periodic_extensionN (n : ℕ)
    {φ : Plane → ℝ} {ε T : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (hper : ∀ v ∈ Icc (-2 * ε) 0, ∀ η, φ (v, η + T) = φ (v, η)) :
    ∃ Φ : Plane → ℝ,
      ContDiff ℝ n Φ ∧ (∀ p, 0 < Φ p) ∧
      EqOn Φ φ (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) ∧
      (∀ u θ, Φ (u, θ + T) = Φ (u, θ)) := by
  refine ⟨positiveExtensionN n φ ε,
    positiveExtensionN_contDiff n hε hφ hpos,
    positiveExtensionN_pos n φ ε, ?_, ?_⟩
  · intro p hp
    exact positiveExtensionN_eq_old n hε hpos hp
  · exact positiveExtensionN_periodic n hε hper

def flatCapCoefficientN (n : ℕ) (φ : Plane → ℝ) (ε c : ℝ) (p : Plane) : ℝ :=
  SmoothFlatCapCoefficient.coefficient (positiveExtensionN n φ ε) c p

theorem flatCapCoefficientN_contDiff (n : ℕ)
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p) :
    ContDiff ℝ n (flatCapCoefficientN n φ ε c) :=
  SmoothFlatCapCoefficient.contDiff_nat n _ _
    (positiveExtensionN_contDiff n hε hφ hpos)

theorem flatCapCoefficientN_old (n : ℕ)
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    {p : Plane} (hp : p ∈ Icc (-ε) 0 ×ˢ (univ : Set ℝ)) :
    flatCapCoefficientN n φ ε c p = φ p := by
  rw [flatCapCoefficientN,
    SmoothFlatCapCoefficient.old_side _ c p.1 p.2 hp.1.2]
  exact positiveExtensionN_eq_old n hε hpos hp

theorem flatCapCoefficientN_pos (n : ℕ)
    (φ : Plane → ℝ) (ε c u θ : ℝ)
    (hc : 0 < c) (hu₀ : 0 ≤ u) (hu₁ : u < 3 + c) :
    0 < flatCapCoefficientN n φ ε c (u, θ) :=
  SmoothFlatCapCoefficient.positive hc hu₀ hu₁
    (fun v _ => positiveExtensionN_pos n φ ε (v, θ))

theorem flatCapCoefficientN_periodic (n : ℕ)
    {φ : Plane → ℝ} {ε T : ℝ} (c : ℝ)
    (hε : 0 < ε)
    (hper : ∀ v ∈ Icc (-2 * ε) 0, ∀ η, φ (v, η + T) = φ (v, η))
    (u θ : ℝ) :
    flatCapCoefficientN n φ ε c (u, θ + T) =
      flatCapCoefficientN n φ ε c (u, θ) :=
  SmoothFlatCapCoefficient.periodic _ c T u θ
    (positiveExtensionN_periodic n hε hper u θ)

theorem flatCapCoefficientN_polar_exact (n : ℕ)
    (φ : Plane → ℝ) (ε c θ ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ c) :
    flatCapCoefficientN n φ ε c (3 + c - ρ, θ) = ρ :=
  SmoothFlatCapCoefficient.polar_exact _ c θ ρ hρ

end SteklovLean.ConformalFermiFiniteCollarCn

/-- info: 'SteklovLean.ConformalFermiFiniteCollarCn.flatCapCoefficientN_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteCollarCn.flatCapCoefficientN_contDiff

/-- info: 'SteklovLean.ConformalFermiFiniteCollarCn.exists_positive_periodic_extensionN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteCollarCn.exists_positive_periodic_extensionN
