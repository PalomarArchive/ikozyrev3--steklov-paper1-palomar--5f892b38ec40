module

public import SteklovLean.ConformalKreinClassification
public import SteklovLean.BoundedCompactResolvent
public import SteklovLean.BoundedPerturbationCore
public import SteklovLean.PMapRealSpectrum
public import SteklovLean.PMapEigenvalueEnumeration

@[expose] public section

/-!
# The spectral realization of a conformal Krein parameter

This connects the finite-rank correction to the existing spectral API.
The reference operator is assumed to have compact resolvent and a nonnegative
form; all perturbed resolvents are constructed. Identifying the reference
operator with the intrinsic geometric DtN and its domain with physical H¹
remains a separate geometric obligation.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.ConformalSpectralRealization

open ConformalKreinClassification PMapSpectral

variable {E H : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The exact norm estimate in the paper, with the Gram operator `Ψ† Ψ`. -/
theorem perturbation_norm_le (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) :
    ‖perturbation Ψ M‖ ≤ ‖M.toContinuousLinearMap‖ * ‖Ψ.adjoint.comp Ψ‖ := by
  calc
    ‖perturbation Ψ M‖ ≤ ‖Ψ‖ * ‖M.toContinuousLinearMap.comp Ψ.adjoint‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Ψ‖ * (‖M.toContinuousLinearMap‖ * ‖Ψ.adjoint‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖M.toContinuousLinearMap‖ * ‖Ψ.adjoint.comp Ψ‖ := by
      rw [ContinuousLinearMap.norm_adjoint_comp_self, LinearIsometryEquiv.norm_map]
      ring

/-- The resolvent is produced by `BoundedCompactResolvent.perturb`. -/
def realization (D : SteklovOperator H) (h0 : D.FormBddBelow 0)
    (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) (hM : M.IsSymmetric) : SteklovOperator H :=
  BoundedCompactResolvent.perturb D (perturbation Ψ M) (perturbation_isSelfAdjoint Ψ M hM) h0

@[simp] theorem realization_domain (D : SteklovOperator H) (h0 : D.FormBddBelow 0)
    (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) (hM : M.IsSymmetric) :
    (realization D h0 Ψ M hM).S.domain = D.S.domain := rfl

/-- The new unbounded operator is exactly the one classified on the original core. -/
theorem realization_apply (D : SteklovOperator H) (h0 : D.FormBddBelow 0)
    (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) (hM : M.IsSymmetric) (x : D.S.domain) :
    (realization D h0 Ψ M hM).S x = D.S x + Ψ (M (Ψ.adjoint (x : H))) :=
  add_comm _ _

theorem realization_formBddBelow (D : SteklovOperator H) (h0 : D.FormBddBelow 0)
    (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) (hM : M.IsSymmetric) :
    (realization D h0 Ψ M hM).FormBddBelow
      (‖M.toContinuousLinearMap‖ * ‖Ψ.adjoint.comp Ψ‖) := by
  intro x
  have hb := BoundedCompactResolvent.perturb_formBddBelow D (perturbation Ψ M)
    (perturbation_isSelfAdjoint Ψ M hM) h0 x
  apply le_trans ?_ hb
  have hn := mul_le_mul_of_nonneg_right (perturbation_norm_le Ψ M) (sq_nonneg ‖(x : H)‖)
  nlinarith

/-- The same core gives the closure of the perturbed realization. -/
theorem realization_hasCore (D : SteklovOperator H) (h0 : D.FormBddBelow 0)
    (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) (hM : M.IsSymmetric)
    (P : Submodule ℝ H) (hP : D.S.HasCore P) : (realization D h0 Ψ M hM).S.HasCore P :=
  BoundedPerturbationCore.hasCore_vadd D.S D.isClosed (perturbation Ψ M) P hP

/-- The claimed lower bound holds for the actual resolvent-defined spectrum. -/
theorem spectrum_lower_bound (D : SteklovOperator H) (h0 : D.FormBddBelow 0)
    (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) (hM : M.IsSymmetric) {σ : ℝ}
    (hσ : σ ∈ PMapRealSpectrum.spectrum (realization D h0 Ψ M hM).S) :
    -(‖M.toContinuousLinearMap‖ * ‖Ψ.adjoint.comp Ψ‖) ≤ σ :=
  PMapRealSpectrum.spectrum_bddBelow _ (realization_formBddBelow D h0 Ψ M hM) hσ

/-- Reuse the weighted spectral theorem on the constructed operator: the complete
ordered basis, exact multiplicities, and the actual resolvent-defined spectrum. -/
theorem exists_spectral_decomposition (D : SteklovOperator H) (h0 : D.FormBddBelow 0)
    (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) (hM : M.IsSymmetric)
    (hH : ¬ FiniteDimensional ℝ H) :
    ∃ σ : ℕ → ℝ, ∃ e : HilbertBasis ℕ ℝ H,
      Monotone σ ∧ Filter.Tendsto σ Filter.atTop Filter.atTop ∧
      (∀ n, ∃ hn : e n ∈ D.S.domain,
        (realization D h0 Ψ M hM).S ⟨e n, hn⟩ = σ n • e n) ∧
      Set.range σ = PMapRealSpectrum.spectrum (realization D h0 Ψ M hM).S ∧
      (∀ s : ℝ, Nat.card {n : ℕ // σ n = s} =
        Module.finrank ℝ ((realization D h0 Ψ M hM).eigenspace s)) := by
  let D' := realization D h0 Ψ M hM
  have hb := realization_formBddBelow D h0 Ψ M hM
  refine ⟨PMapEigenvalueEnumeration.values D' hb hH,
    PMapEigenvalueEnumeration.orderedBasis D' hb hH,
    PMapEigenvalueEnumeration.values_monotone D' hb hH,
    PMapEigenvalueEnumeration.values_tendsto_atTop D' hb hH,
    PMapEigenvalueEnumeration.orderedBasis_eigenfunction D' hb hH, ?_,
    PMapEigenvalueEnumeration.multiplicity_all D' hb hH⟩
  rw [PMapEigenvalueEnumeration.range_values]
  ext s
  exact (PMapRealSpectrum.mem_spectrum_iff D' s).symm

end SteklovLean.ConformalSpectralRealization

/-- info: 'SteklovLean.ConformalSpectralRealization.realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSpectralRealization.realization

/-- info: 'SteklovLean.ConformalSpectralRealization.spectrum_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSpectralRealization.spectrum_lower_bound

/-- info: 'SteklovLean.ConformalSpectralRealization.exists_spectral_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSpectralRealization.exists_spectral_decomposition

/-- info: 'SteklovLean.ConformalSpectralRealization.realization_hasCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSpectralRealization.realization_hasCore
