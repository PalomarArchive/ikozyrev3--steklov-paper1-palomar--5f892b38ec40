module

public import SteklovLean.HalfSpaceC1SymmetricMatrixExtension

@[expose] public section

/-!
# A joint C1 extension of one-sided Fermi coefficients

The old coefficient lives on the nonpositive normal half-plane. The inherited
one-sided scalar extension theorem is stated for the opposite orientation.
Conjugating it by normal reflection gives a genuine jointly C1 extension on
the whole normal-tangential plane, agreeing with every old-side value.
This does not provide the C∞ extension required by the smooth cap.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace SteklovLean.ConformalFermiC1Extension

open PlanarFluxReflection PlanarFluxOneSided
open HalfSpaceC1SymmetricMatrixExtension

private theorem flip_flip (p : Plane) : reflect 1 (reflect 1 p) = p := by
  ext <;> simp [reflect]

private theorem flip_mapsTo_positive :
    MapsTo (reflect 1) positive (Iic (0 : ℝ) ×ˢ univ) := by
  intro p hp
  have hp' : 0 ≤ p.1 := hp
  simpa [reflect] using (neg_nonpos.mpr hp')

/-- Conjugate the inherited positive-side scalar extension by the normal
coordinate flip. -/
def coefficientExtension (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  scalarExtension (fun q => φ (reflect 1 q)) (reflect 1 p)

theorem coefficientExtension_contDiff {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Iic (0 : ℝ) ×ˢ univ)) :
    ContDiff ℝ 1 (coefficientExtension φ) := by
  have hflip : ContDiffOn ℝ 1
      (fun q : Plane => φ (reflect 1 q)) positive := by
    simpa only [Function.comp_def] using
      hφ.comp (reflect 1).contDiff.contDiffOn flip_mapsTo_positive
  have hscalar : ContDiff ℝ 1
      (scalarExtension (fun q : Plane => φ (reflect 1 q))) :=
    contDiff_scalarExtension hflip
  exact hscalar.comp (reflect 1).contDiff

theorem coefficientExtension_eq_old (φ : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p.1 ≤ 0) :
    coefficientExtension φ p = φ p := by
  have hpos : reflect 1 p ∈ positive := by
    simpa [positive, reflect] using (neg_nonneg.mpr hp)
  simp only [coefficientExtension, scalarExtension_eq hpos, flip_flip]

/-- The explicit planar reflection changes only the normal variable, so
angular periodicity survives the extension. -/
theorem coefficientExtension_periodic (φ : ℝ × ℝ → ℝ) (T u θ : ℝ)
    (hper : ∀ v η, φ (v, η + T) = φ (v, η)) :
    coefficientExtension φ (u, θ + T) = coefficientExtension φ (u, θ) := by
  by_cases hu : u ≤ 0
  · rw [coefficientExtension_eq_old φ hu,
      coefficientExtension_eq_old φ hu, hper]
  · simp only [coefficientExtension, scalarExtension, PlanarFluxReflectionGlue.glued,
      PlanarFluxReflection.extension, PlanarFluxReflection.reflected,
      PlanarFluxReflection.reflect, PlanarFluxReflection.piola]
    simp [hu, hper]

/-- Arbitrary jointly C1 data on the original closed Fermi half-collar
have a jointly C1 ambient extension that equals them on that entire side. -/
theorem exists_coefficientExtension {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Iic (0 : ℝ) ×ˢ univ)) :
    ∃ Φ : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 Φ ∧ EqOn Φ φ (Iic (0 : ℝ) ×ˢ univ) := by
  refine ⟨coefficientExtension φ, coefficientExtension_contDiff hφ, ?_⟩
  intro p hp
  exact coefficientExtension_eq_old φ hp.1

/-- Applying the scalar extension to the logarithm keeps a metric warping
coefficient strictly positive even away from the original collar. -/
def positiveCoefficientExtension (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (coefficientExtension (fun q => Real.log (φ q)) p)

theorem positiveCoefficientExtension_contDiff {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Iic (0 : ℝ) ×ˢ univ))
    (hpos : ∀ p ∈ Iic (0 : ℝ) ×ˢ (univ : Set ℝ), 0 < φ p) :
    ContDiff ℝ 1 (positiveCoefficientExtension φ) := by
  exact Real.contDiff_exp.comp
    (coefficientExtension_contDiff (hφ.log (fun p hp => (hpos p hp).ne')))

theorem positiveCoefficientExtension_pos (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    0 < positiveCoefficientExtension φ p := Real.exp_pos _

theorem positiveCoefficientExtension_eq_old (φ : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p.1 ≤ 0) (hpos : 0 < φ p) :
    positiveCoefficientExtension φ p = φ p := by
  rw [positiveCoefficientExtension, coefficientExtension_eq_old _ hp,
    Real.exp_log hpos]

theorem positiveCoefficientExtension_periodic (φ : ℝ × ℝ → ℝ) (T u θ : ℝ)
    (hper : ∀ v η, φ (v, η + T) = φ (v, η)) :
    positiveCoefficientExtension φ (u, θ + T) =
      positiveCoefficientExtension φ (u, θ) := by
  unfold positiveCoefficientExtension
  rw [coefficientExtension_periodic (fun q => Real.log (φ q)) T u θ
    (fun v η => by rw [hper])]

/-- A positive jointly C1 coefficient on the old closed Fermi half-plane
has a positive jointly C1 ambient extension with exact old-side agreement. -/
theorem exists_positiveCoefficientExtension {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Iic (0 : ℝ) ×ˢ univ))
    (hpos : ∀ p ∈ Iic (0 : ℝ) ×ˢ (univ : Set ℝ), 0 < φ p) :
    ∃ Φ : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 Φ ∧ (∀ p, 0 < Φ p) ∧
      EqOn Φ φ (Iic (0 : ℝ) ×ˢ univ) := by
  refine ⟨positiveCoefficientExtension φ,
    positiveCoefficientExtension_contDiff hφ hpos,
    positiveCoefficientExtension_pos φ, ?_⟩
  intro p hp
  exact positiveCoefficientExtension_eq_old φ hp.1 (hpos p hp)

end SteklovLean.ConformalFermiC1Extension

/-- info: 'SteklovLean.ConformalFermiC1Extension.exists_coefficientExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiC1Extension.exists_coefficientExtension

/-- info: 'SteklovLean.ConformalFermiC1Extension.exists_positiveCoefficientExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiC1Extension.exists_positiveCoefficientExtension

/-- info: 'SteklovLean.ConformalFermiC1Extension.positiveCoefficientExtension_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiC1Extension.positiveCoefficientExtension_periodic
