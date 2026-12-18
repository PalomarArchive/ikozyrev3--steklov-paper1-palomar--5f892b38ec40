module

public import SteklovLean.PMapSpectral

@[expose] public section

/-! The real spectrum of a partial operator is defined by absence of a
bounded everywhere-defined two-sided inverse, with its original domain.
For the existing compact-resolvent SteklovOperator this spectrum consists
exactly of its eigenvalues. No spectral definition is made via eigenvalues. -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped LinearPMap

namespace SteklovLean.PMapRealSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A genuine bounded inverse of S - σ on its original domain. -/
structure ResolventAt (S : H →ₗ.[ℝ] H) (σ : ℝ) where
  R : H →L[ℝ] H
  mem : ∀ x, R x ∈ S.domain
  right : ∀ x, S ⟨R x, mem x⟩ - σ • R x = x
  left : ∀ x : S.domain, R (S x - σ • (x : H)) = (x : H)

/-- The resolvent set uses a bounded everywhere-defined two-sided inverse. -/
def resolventSet (S : H →ₗ.[ℝ] H) : Set ℝ := {σ | Nonempty (ResolventAt S σ)}

/-- The real spectrum is the complement of the actual resolvent set. -/
def spectrum (S : H →ₗ.[ℝ] H) : Set ℝ := (resolventSet S)ᶜ

variable (D : PMapSpectral.SteklovOperator H)

/-- The original known shift is an actual resolvent point. -/
def at_neg_shift : ResolventAt D.S (-D.lam) where
  R := D.R
  mem := D.R_mem
  right x := by simpa only [neg_smul, sub_neg_eq_add] using D.R_right x
  left x := by simpa only [neg_smul, sub_neg_eq_add] using D.R_left x

/-- No actual eigenvalue admits a two-sided bounded inverse. -/
theorem not_resolvent_of_isEigenvalue {σ : ℝ} (hσ : D.IsEigenvalue σ) :
    σ ∉ resolventSet D.S := by
  rintro ⟨Q⟩
  obtain ⟨x, hx, he⟩ := hσ
  have h := Q.left x
  rw [he, sub_self, map_zero] at h
  exact hx h.symm

/-- At every other real parameter, Fredholm's alternative constructs an
actual inverse of S - σ. Both inverse identities use the original domain. -/
theorem exists_resolvent_of_not_isEigenvalue {σ : ℝ} (hσ : ¬ D.IsEigenvalue σ) :
    Nonempty (ResolventAt D.S σ) := by
  by_cases ha : σ + D.lam = 0
  · have h : σ = -D.lam := by linarith
    subst σ
    exact ⟨at_neg_shift D⟩
  let a := σ + D.lam
  have ha' : a ≠ 0 := ha
  have hno : ¬ Module.End.HasEigenvalue ((a • D.R : H →L[ℝ] H) : Module.End ℝ H) 1 := by
    intro he
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hx' : a • D.R x = x := by
      have hx' := Module.End.mem_eigenspace_iff.mp hx.1
      change a • D.R x = (1 : ℝ) • x at hx'
      simpa only [one_smul] using hx'
    have heR : D.R x = a⁻¹ • x := by
      conv_rhs => rw [← hx', smul_smul, inv_mul_cancel₀ ha', one_smul]
    apply hσ
    apply (D.isEigenvalue_iff ha).mpr
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr heR, hx.2⟩
  have hres := (IsCompactOperator.hasEigenvalue_or_mem_resolventSet
    (D.R_compact.smul a) (one_ne_zero : (1 : ℝ) ≠ 0)).resolve_left hno
  let C : H →L[ℝ] H := 1 - a • D.R
  have hunit : IsUnit C := by
    simpa only [_root_.spectrum.mem_resolventSet_iff, map_one] using hres
  have hbij : Bijective C := ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  let U : H ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective C
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨{ R := D.R.comp U.symm.toContinuousLinearMap
            mem := fun x ↦ D.R_mem (U.symm x)
            right := ?_
            left := ?_ }⟩
  · intro x
    change D.S ⟨D.R (U.symm x), _⟩ - σ • D.R (U.symm x) = x
    have hx : U.symm x - (σ + D.lam) • D.R (U.symm x) = x := U.apply_symm_apply x
    rw [eq_sub_of_add_eq (D.R_right (U.symm x))]
    rw [add_smul] at hx
    convert hx using 1; abel
  · intro x
    change D.R (U.symm (D.S x - σ • (x : H))) = (x : H)
    have hu : U (D.S x + D.lam • (x : H)) = D.S x - σ • (x : H) := by
      change (D.S x + D.lam • (x : H)) - a • D.R (D.S x + D.lam • (x : H)) = _
      rw [D.R_left]
      dsimp [a]
      rw [add_smul]
      abel
    rw [← hu, U.symm_apply_apply]
    exact D.R_left x

/-- The genuine real spectrum of this unbounded operator is pure point. -/
theorem mem_spectrum_iff (σ : ℝ) : σ ∈ spectrum D.S ↔ D.IsEigenvalue σ := by
  constructor
  · intro h
    by_contra he
    exact h (exists_resolvent_of_not_isEigenvalue D he)
  · exact not_resolvent_of_isEigenvalue D

/-- On every bounded interval the entire real spectrum is finite. -/
theorem finite_spectrum (R : ℝ) : {σ : ℝ | σ ∈ spectrum D.S ∧ |σ| ≤ R}.Finite := by
  simpa only [mem_spectrum_iff] using D.finite_isEigenvalue R

/-- The lower form bound controls the whole real spectrum. -/
theorem spectrum_bddBelow {C : ℝ} (hC : D.FormBddBelow C) {σ : ℝ}
    (hσ : σ ∈ spectrum D.S) : -C ≤ σ :=
  D.le_of_isEigenvalue hC ((mem_spectrum_iff D σ).mp hσ)

end SteklovLean.PMapRealSpectrum

/-- info: 'SteklovLean.PMapRealSpectrum.ResolventAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapRealSpectrum.ResolventAt

/-- info: 'SteklovLean.PMapRealSpectrum.resolventSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapRealSpectrum.resolventSet

/-- info: 'SteklovLean.PMapRealSpectrum.spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapRealSpectrum.spectrum

/-- info: 'SteklovLean.PMapRealSpectrum.at_neg_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapRealSpectrum.at_neg_shift

/-- info: 'SteklovLean.PMapRealSpectrum.not_resolvent_of_isEigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapRealSpectrum.not_resolvent_of_isEigenvalue

/-- info: 'SteklovLean.PMapRealSpectrum.exists_resolvent_of_not_isEigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapRealSpectrum.exists_resolvent_of_not_isEigenvalue

/-- info: 'SteklovLean.PMapRealSpectrum.mem_spectrum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapRealSpectrum.mem_spectrum_iff

/-- info: 'SteklovLean.PMapRealSpectrum.finite_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapRealSpectrum.finite_spectrum

/-- info: 'SteklovLean.PMapRealSpectrum.spectrum_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapRealSpectrum.spectrum_bddBelow
