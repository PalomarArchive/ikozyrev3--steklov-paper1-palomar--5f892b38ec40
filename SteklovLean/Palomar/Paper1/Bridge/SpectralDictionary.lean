module

public import SteklovLean.Palomar.Paper1.Bridge.Definitions
public import SteklovLean.PMapEigenvalueEnumeration
public import SteklovLean.PMapRealSpectrum

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped LinearPMap Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem resolvent_nonempty_iff (A : H →ₗ.[ℝ] H) (t : ℝ) :
    Nonempty (Resolvent A t) ↔ Nonempty (PMapRealSpectrum.ResolventAt A t) := by
  constructor
  · rintro ⟨R⟩; exact ⟨⟨R.inverse, R.mem, R.right, R.left⟩⟩
  · rintro ⟨R⟩; exact ⟨⟨R.R, R.mem, R.right, R.left⟩⟩

theorem realSpectrum_eq (A : H →ₗ.[ℝ] H) : realSpectrum A = PMapRealSpectrum.spectrum A := by
  ext t
  exact not_congr (resolvent_nonempty_iff A t)

def domainEigenspaceEquiv (D : PMapSpectral.SteklovOperator H) (t : ℝ) :
    eigenspace D.S t ≃ₗ[ℝ] D.eigenspace t where
  toFun x := ⟨x.val.val, x.val.property, by
    have hx := x.property
    change D.S x.val - t • (x.val : H) = 0 at hx
    exact sub_eq_zero.mp hx⟩
  invFun x := ⟨⟨x.val, x.property.choose⟩, by
    change D.S ⟨x.val, x.property.choose⟩ - t • x.val = 0
    exact sub_eq_zero.mpr x.property.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spectral_of_steklov (D : PMapSpectral.SteklovOperator H) {C : ℝ}
    (hC : D.FormBddBelow C) (hH : ¬ FiniteDimensional ℝ H) : Spectral D.S := by
  let R : Resolvent D.S (-D.lam) :=
    ⟨D.R, D.R_mem, by intro x; simpa using D.R_right x,
      by intro x; simpa using D.R_left x⟩
  refine ⟨D.isSelfAdjoint, ⟨-D.lam, R, D.R_compact⟩, ?_⟩
  let σ := PMapEigenvalueEnumeration.values D hC hH
  let b := PMapEigenvalueEnumeration.orderedBasis D hC hH
  refine ⟨σ, b, PMapEigenvalueEnumeration.values_monotone D hC hH,
    PMapEigenvalueEnumeration.values_tendsto_atTop D hC hH, ?_, ?_, ?_, ?_⟩
  · refine ⟨-C, ?_⟩
    rintro t ⟨n, rfl⟩
    exact D.le_of_isEigenvalue hC (PMapEigenvalueEnumeration.values_isEigenvalue D hC hH n)
  · rw [realSpectrum_eq, PMapEigenvalueEnumeration.range_values]
    ext t
    exact (PMapRealSpectrum.mem_spectrum_iff D t).symm
  · intro n
    refine ⟨b.orthonormal.ne_zero n, ?_⟩
    exact PMapEigenvalueEnumeration.orderedBasis_eigenfunction D hC hH n
  · intro t
    refine ⟨?_, (PMapEigenvalueEnumeration.multiplicity_all D hC hH t).trans
      (domainEigenspaceEquiv D t).finrank_eq.symm⟩
    by_cases ht : D.IsEigenvalue t
    · exact Finite.of_equiv (Fin (Module.finrank ℝ (D.eigenspace t)))
        (PMapEigenvalueEnumeration.multiplicityEquiv D hC hH ⟨t, ht⟩).symm
    · letI : IsEmpty {n : ℕ // σ n = t} := ⟨fun n ↦ ht
        (n.property ▸ PMapEigenvalueEnumeration.values_isEigenvalue D hC hH n)⟩
      infer_instance

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.spectral_of_steklov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.spectral_of_steklov
