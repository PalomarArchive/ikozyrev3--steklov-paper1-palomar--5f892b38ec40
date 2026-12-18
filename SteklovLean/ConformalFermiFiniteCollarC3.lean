module

public import SteklovLean.ConformalFermiThirdChain
public import SteklovLean.ConformalFermiFiniteCollarExtension
public import SteklovLean.SmoothFlatCapCoefficient

@[expose] public section

/-!
# Positive joint C3 extension from a finite Fermi collar

The smooth normal retraction reduces the actual finite old collar to the old
half-plane. Reflecting its logarithmic coefficient with the order-three
Lagrange operator gives a positive joint C3 extension and preserves the
period supplied only on the original finite collar.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff BigOperators

namespace SteklovLean.ConformalFermiFiniteCollarC3

open SmoothHalfLineReflectionMoments
open ConformalFermiArbitraryJointC1
open ConformalFermiThirdChain
open ConformalFermiFiniteCollarExtension
open ProductHalfPlaneC1Splice


theorem joinedProduct_periodic_of_old (n : ℕ) (ψ : Plane → ℝ)
    (T u θ : ℝ)
    (hper : ∀ v ≤ 0, ∀ η, ψ (v, η + T) = ψ (v, η)) :
    joinedProduct n ψ (u, θ + T) = joinedProduct n ψ (u, θ) := by
  by_cases hu : u ≤ 0
  · rw [joinedProduct_old n ψ hu, joinedProduct_old n ψ hu]
    exact hper u hu θ
  · have hu0 : 0 ≤ u := (le_of_lt (lt_of_not_ge hu))
    rw [joinedProduct_new n ψ hu0, joinedProduct_new n ψ hu0]
    simp only [reflectedProduct]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hper (node n i * u) (sample_nonpos n i hu0) θ]

/-- Apply the order-three reflection to the logarithm of the retracted
finite-collar coefficient. -/
def positiveExtension (φ : Plane → ℝ) (ε : ℝ) (p : Plane) : ℝ :=
  Real.exp (joinedProduct 3
    (fun q => Real.log (oldHalfPlaneInput φ ε q)) p)

theorem positiveExtension_contDiff
    {φ : Plane → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p) :
    ContDiff ℝ 3 (positiveExtension φ ε) := by
  have hψ : ContDiffOn ℝ ∞ (oldHalfPlaneInput φ ε) left := by
    exact oldHalfPlaneInput_smoothOn hε hφ
  have hψpos : ∀ p ∈ left, 0 < oldHalfPlaneInput φ ε p :=
    oldHalfPlaneInput_pos hε hpos
  have hlog : ContDiffOn ℝ 3
      (fun p => Real.log (oldHalfPlaneInput φ ε p)) left :=
    (hψ.log (fun p hp => (hψpos p hp).ne')).of_le (by norm_num)
  exact Real.contDiff_exp.comp (joinedProduct_contDiff_three 3 (by omega) hlog)

theorem positiveExtension_pos (φ : Plane → ℝ) (ε : ℝ) (p : Plane) :
    0 < positiveExtension φ ε p := Real.exp_pos _

theorem positiveExtension_eq_old
    {φ : Plane → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    {p : Plane} (hp : p ∈ Icc (-ε) 0 ×ˢ (univ : Set ℝ)) :
    positiveExtension φ ε p = φ p := by
  rw [positiveExtension, joinedProduct_old 3 _ hp.1.2]
  have hψ : oldHalfPlaneInput φ ε p = φ p :=
    oldHalfPlaneInput_eq φ ε p.1 p.2 hε hp.1.1
  rw [hψ, Real.exp_log (hpos p ⟨⟨by linarith [hp.1.1], hp.1.2⟩,
    mem_univ _⟩)]

theorem positiveExtension_periodic
    {φ : Plane → ℝ} {ε T : ℝ}
    (hε : 0 < ε)
    (hper : ∀ v ∈ Icc (-2 * ε) 0, ∀ η, φ (v, η + T) = φ (v, η))
    (u θ : ℝ) :
    positiveExtension φ ε (u, θ + T) = positiveExtension φ ε (u, θ) := by
  unfold positiveExtension
  congr 1
  apply joinedProduct_periodic_of_old
  intro v hv η
  exact congrArg Real.log
    (hper (normalRetract ε v) (normalRetract_mem ε v hε hv) η)

/-- A smooth positive periodic coefficient on the genuine finite old Fermi
collar has a positive joint C3 ambient continuation. -/
theorem exists_positive_periodic_extension
    {φ : Plane → ℝ} {ε T : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (hper : ∀ v ∈ Icc (-2 * ε) 0, ∀ η, φ (v, η + T) = φ (v, η)) :
    ∃ Φ : Plane → ℝ,
      ContDiff ℝ 3 Φ ∧ (∀ p, 0 < Φ p) ∧
      EqOn Φ φ (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) ∧
      (∀ u θ, Φ (u, θ + T) = Φ (u, θ)) := by
  refine ⟨positiveExtension φ ε,
    positiveExtension_contDiff hε hφ hpos,
    positiveExtension_pos φ ε, ?_, ?_⟩
  · intro p hp
    exact positiveExtension_eq_old hε hpos hp
  · intro u θ
    exact positiveExtension_periodic hε hper u θ

/-- The cap profile built from the actual finite-collar C3 continuation. -/
def flatCapCoefficient (φ : Plane → ℝ) (ε c : ℝ) (p : Plane) : ℝ :=
  SmoothFlatCapCoefficient.coefficient (positiveExtension φ ε) c p

theorem flatCapCoefficient_contDiff
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p) :
    ContDiff ℝ 3 (flatCapCoefficient φ ε c) :=
  SmoothFlatCapCoefficient.contDiff_three _ _
    (positiveExtension_contDiff hε hφ hpos)

theorem flatCapCoefficient_old
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    {p : Plane} (hp : p ∈ Icc (-ε) 0 ×ˢ (univ : Set ℝ)) :
    flatCapCoefficient φ ε c p = φ p := by
  rw [flatCapCoefficient,
    SmoothFlatCapCoefficient.old_side _ c p.1 p.2 hp.1.2]
  exact positiveExtension_eq_old hε hpos hp

theorem flatCapCoefficient_pos
    (φ : Plane → ℝ) (ε c u θ : ℝ)
    (hc : 0 < c) (hu₀ : 0 ≤ u) (hu₁ : u < 3 + c) :
    0 < flatCapCoefficient φ ε c (u, θ) := by
  exact SmoothFlatCapCoefficient.positive hc hu₀ hu₁
    (fun v hv => positiveExtension_pos φ ε (v, θ))

theorem flatCapCoefficient_periodic
    {φ : Plane → ℝ} {ε T : ℝ} (c : ℝ)
    (hε : 0 < ε)
    (hper : ∀ v ∈ Icc (-2 * ε) 0, ∀ η, φ (v, η + T) = φ (v, η))
    (u θ : ℝ) :
    flatCapCoefficient φ ε c (u, θ + T) =
      flatCapCoefficient φ ε c (u, θ) :=
  SmoothFlatCapCoefficient.periodic _ c T u θ
    (positiveExtension_periodic hε hper u θ)

theorem flatCapCoefficient_polar_exact
    (φ : Plane → ℝ) (ε c θ ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ c) :
    flatCapCoefficient φ ε c (3 + c - ρ, θ) = ρ :=
  SmoothFlatCapCoefficient.polar_exact _ c θ ρ hρ

end SteklovLean.ConformalFermiFiniteCollarC3

/-- info: 'SteklovLean.ConformalFermiFiniteCollarC3.exists_positive_periodic_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteCollarC3.exists_positive_periodic_extension

/-- info: 'SteklovLean.ConformalFermiFiniteCollarC3.flatCapCoefficient_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteCollarC3.flatCapCoefficient_contDiff
