module

public import SteklovLean.ConformalFermiC1Extension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# A positive C1 extension from a finite Fermi collar

The geometric collar is finite. A smooth normal retraction first turns data
on `[-2ε,0] × ℝ` into data on the whole old half-plane, without changing
anything on the smaller collar `[-ε,0] × ℝ`. The positive planar extension
then gives a global positive C1 coefficient, preserving angular periods.
This is a finite-regularity interface; smooth cap attachment needs C∞.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace SteklovLean.ConformalFermiFiniteCollarExtension

open ConformalFermiC1Extension

/-- Smoothly retract the far negative normal tail into the finite old collar. -/
def normalRetract (ε u : ℝ) : ℝ :=
  u + Real.smoothTransition ((-u - ε) / ε) * (-ε - u)

theorem normalRetract_contDiff (ε : ℝ) :
    ContDiff ℝ 1 (normalRetract ε) := by
  unfold normalRetract
  exact contDiff_id.add
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.neg.sub contDiff_const).div_const ε)).mul
      (contDiff_const.sub contDiff_id))

theorem normalRetract_smooth (ε : ℝ) :
    ContDiff ℝ ∞ (normalRetract ε) := by
  unfold normalRetract
  exact contDiff_id.add
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.neg.sub contDiff_const).div_const ε)).mul
      (contDiff_const.sub contDiff_id))

theorem normalRetract_eq (ε u : ℝ) (hu : -ε ≤ u) (hε : 0 < ε) :
    normalRetract ε u = u := by
  have harg : (-u - ε) / ε ≤ 0 :=
    div_nonpos_iff.mpr (Or.inr ⟨by linarith, hε.le⟩)
  simp [normalRetract, Real.smoothTransition.zero_of_nonpos harg]

theorem normalRetract_mem (ε u : ℝ) (hε : 0 < ε) (hu : u ≤ 0) :
    normalRetract ε u ∈ Icc (-2 * ε) 0 := by
  by_cases hnear : -ε ≤ u
  · rw [normalRetract_eq ε u hnear hε]
    constructor <;> linarith
  by_cases hfar : u ≤ -2 * ε
  · have harg : 1 ≤ (-u - ε) / ε := (le_div_iff₀ hε).2 (by linarith)
    simp [normalRetract, Real.smoothTransition.one_of_one_le harg]
    constructor <;> linarith
  · have hlow : -2 * ε ≤ u := le_of_not_ge hfar
    have hδ : 0 ≤ -ε - u := by linarith
    have hα0 : 0 ≤ Real.smoothTransition ((-u - ε) / ε) :=
      Real.smoothTransition.nonneg _
    have hα1 : Real.smoothTransition ((-u - ε) / ε) ≤ 1 :=
      Real.smoothTransition.le_one _
    constructor
    · unfold normalRetract
      nlinarith [mul_nonneg hα0 hδ]
    · unfold normalRetract
      nlinarith [mul_nonneg (sub_nonneg.mpr hα1) hδ]

/-- Pull the given finite-collar coefficient back along the normal retraction. -/
def oldHalfPlaneInput (φ : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  φ (normalRetract ε p.1, p.2)

theorem oldHalfPlaneInput_contDiffOn {φ : ℝ × ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ 1 (oldHalfPlaneInput φ ε)
      (Iic (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have hmap : MapsTo (fun p : ℝ × ℝ => (normalRetract ε p.1, p.2))
      (Iic (0 : ℝ) ×ˢ (univ : Set ℝ))
      (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)) := by
    intro p hp
    exact ⟨normalRetract_mem ε p.1 hε hp.1, mem_univ _⟩
  have hsmooth : ContDiff ℝ 1
      (fun p : ℝ × ℝ => (normalRetract ε p.1, p.2)) :=
    ((normalRetract_contDiff ε).comp contDiff_fst).prodMk contDiff_snd
  change ContDiffOn ℝ 1 (fun p : ℝ × ℝ => φ (normalRetract ε p.1, p.2))
    (Iic (0 : ℝ) ×ˢ (univ : Set ℝ))
  exact hφ.comp hsmooth.contDiffOn hmap

/-- The finite-to-half-plane domain reduction itself preserves all orders;
only the subsequent across-seam extension is still limited to C1. -/
theorem oldHalfPlaneInput_smoothOn {φ : ℝ × ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (oldHalfPlaneInput φ ε)
      (Iic (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have hmap : MapsTo (fun p : ℝ × ℝ => (normalRetract ε p.1, p.2))
      (Iic (0 : ℝ) ×ˢ (univ : Set ℝ))
      (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)) := by
    intro p hp
    exact ⟨normalRetract_mem ε p.1 hε hp.1, mem_univ _⟩
  have hsmooth : ContDiff ℝ ∞
      (fun p : ℝ × ℝ => (normalRetract ε p.1, p.2)) :=
    ((normalRetract_smooth ε).comp contDiff_fst).prodMk contDiff_snd
  change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ (normalRetract ε p.1, p.2))
    (Iic (0 : ℝ) ×ˢ (univ : Set ℝ))
  exact hφ.comp hsmooth.contDiffOn hmap

theorem oldHalfPlaneInput_eq (φ : ℝ × ℝ → ℝ) (ε u θ : ℝ)
    (hε : 0 < ε) (hu : -ε ≤ u) :
    oldHalfPlaneInput φ ε (u, θ) = φ (u, θ) := by
  simp [oldHalfPlaneInput, normalRetract_eq ε u hu hε]

theorem oldHalfPlaneInput_pos {φ : ℝ × ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (p : ℝ × ℝ) (hp : p ∈ Iic (0 : ℝ) ×ˢ (univ : Set ℝ)) :
    0 < oldHalfPlaneInput φ ε p :=
  hpos _ ⟨normalRetract_mem ε p.1 hε hp.1, mem_univ _⟩

theorem oldHalfPlaneInput_periodic (φ : ℝ × ℝ → ℝ) (ε T u θ : ℝ)
    (hper : ∀ v η, φ (v, η + T) = φ (v, η)) :
    oldHalfPlaneInput φ ε (u, θ + T) =
      oldHalfPlaneInput φ ε (u, θ) := by
  exact hper (normalRetract ε u) θ

/-- A positive finite Fermi collar supplies a positive joint C1 ambient
coefficient, with exact agreement on a narrower genuine old-side collar. -/
theorem exists_positive_finiteCollarExtension {φ : ℝ × ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p) :
    ∃ Φ : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 Φ ∧ (∀ p, 0 < Φ p) ∧
      EqOn Φ φ (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) := by
  let ψ := oldHalfPlaneInput φ ε
  refine ⟨positiveCoefficientExtension ψ,
    positiveCoefficientExtension_contDiff (oldHalfPlaneInput_contDiffOn hε hφ)
      (oldHalfPlaneInput_pos hε hpos),
    positiveCoefficientExtension_pos ψ, ?_⟩
  intro p hp
  have hψ : ψ p = φ p := by
    simpa only [ψ] using oldHalfPlaneInput_eq φ ε p.1 p.2 hε hp.1.1
  rw [positiveCoefficientExtension_eq_old ψ hp.1.2
    (oldHalfPlaneInput_pos hε hpos p ⟨hp.1.2, mem_univ _⟩), hψ]

/-- The finite-collar extension retains a supplied angular period. -/
theorem exists_positive_periodic_finiteCollarExtension
    {φ : ℝ × ℝ → ℝ} {ε T : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (hper : ∀ u θ, φ (u, θ + T) = φ (u, θ)) :
    ∃ Φ : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 Φ ∧ (∀ p, 0 < Φ p) ∧
      EqOn Φ φ (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) ∧
      (∀ u θ, Φ (u, θ + T) = Φ (u, θ)) := by
  -- Use the canonical witness to retain its explicit reflection symmetry.
  refine ⟨positiveCoefficientExtension (oldHalfPlaneInput φ ε),
    positiveCoefficientExtension_contDiff (oldHalfPlaneInput_contDiffOn hε hφ)
      (oldHalfPlaneInput_pos hε hpos),
    positiveCoefficientExtension_pos _, ?_, ?_⟩
  · intro p hp
    rw [positiveCoefficientExtension_eq_old _ hp.1.2
      (oldHalfPlaneInput_pos hε hpos p ⟨hp.1.2, mem_univ _⟩)]
    exact oldHalfPlaneInput_eq φ ε p.1 p.2 hε hp.1.1
  · intro u θ
    exact positiveCoefficientExtension_periodic _ T u θ
      (fun v η => oldHalfPlaneInput_periodic φ ε T v η hper)

/-- Make the angular-period law global without changing the coefficient on
the finite old collar. No regularity is required outside that collar. -/
def periodicRepresentative (φ : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ∈ Icc (-2 * ε) 0 then φ p else 0

theorem periodicRepresentative_eq (φ : ℝ × ℝ → ℝ) (ε : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)) :
    periodicRepresentative φ ε p = φ p := by
  change (if p.1 ∈ Icc (-2 * ε) 0 then φ p else 0) = φ p
  split_ifs with h
  · rfl
  · exact (h hp.1).elim

theorem periodicRepresentative_periodic (φ : ℝ × ℝ → ℝ) (ε T u θ : ℝ)
    (hper : ∀ v ∈ Icc (-2 * ε) 0, ∀ η, φ (v, η + T) = φ (v, η)) :
    periodicRepresentative φ ε (u, θ + T) =
      periodicRepresentative φ ε (u, θ) := by
  change (if u ∈ Icc (-2 * ε) 0 then φ (u, θ + T) else 0) =
    if u ∈ Icc (-2 * ε) 0 then φ (u, θ) else 0
  split_ifs with h
  · exact hper u h θ
  · rfl

/-- Periodicity only on the actual finite collar suffices. In particular,
no angular law is imposed on arbitrary values of the ambient input outside
the geometric domain. -/
theorem exists_positive_periodic_finiteCollarExtension_of_local_period
    {φ : ℝ × ℝ → ℝ} {ε T : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (hper : ∀ u ∈ Icc (-2 * ε) 0, ∀ θ, φ (u, θ + T) = φ (u, θ)) :
    ∃ Φ : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 Φ ∧ (∀ p, 0 < Φ p) ∧
      EqOn Φ φ (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) ∧
      (∀ u θ, Φ (u, θ + T) = Φ (u, θ)) := by
  let ψ := periodicRepresentative φ ε
  have hψsmooth : ContDiffOn ℝ 1 ψ
      (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)) :=
    hφ.congr (fun p hp => periodicRepresentative_eq φ ε hp)
  have hψpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < ψ p := by
    intro p hp
    change 0 < periodicRepresentative φ ε p
    rw [periodicRepresentative_eq φ ε hp]
    exact hpos p hp
  have hψper : ∀ u θ, ψ (u, θ + T) = ψ (u, θ) :=
    fun u θ => periodicRepresentative_periodic φ ε T u θ hper
  obtain ⟨Φ, hΦ, hΦpos, hΦeq, hΦper⟩ :=
    exists_positive_periodic_finiteCollarExtension hε hψsmooth hψpos hψper
  refine ⟨Φ, hΦ, hΦpos, ?_, hΦper⟩
  intro p hp
  calc
    Φ p = ψ p := hΦeq hp
    _ = φ p := periodicRepresentative_eq φ ε
      ⟨⟨by linarith [hp.1.1], hp.1.2⟩, mem_univ _⟩

end SteklovLean.ConformalFermiFiniteCollarExtension

/-- info: 'SteklovLean.ConformalFermiFiniteCollarExtension.exists_positive_finiteCollarExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteCollarExtension.exists_positive_finiteCollarExtension

/-- info: 'SteklovLean.ConformalFermiFiniteCollarExtension.exists_positive_periodic_finiteCollarExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteCollarExtension.exists_positive_periodic_finiteCollarExtension

/-- info: 'SteklovLean.ConformalFermiFiniteCollarExtension.exists_positive_periodic_finiteCollarExtension_of_local_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteCollarExtension.exists_positive_periodic_finiteCollarExtension_of_local_period

/-- info: 'SteklovLean.ConformalFermiFiniteCollarExtension.oldHalfPlaneInput_smoothOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteCollarExtension.oldHalfPlaneInput_smoothOn
