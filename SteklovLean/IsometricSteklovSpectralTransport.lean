module

public import SteklovLean.IsometricOperatorGraphTransport
public import SteklovLean.PMapRealSpectrum

@[expose] public section

/-! # Exact spectra and multiplicities under closed physical graph transport -/
noncomputable section
set_option autoImplicit false
open Set Function
open scoped LinearPMap
namespace SteklovLean.IsometricSteklovSpectralTransport
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  (U : H ≃ₗᵢ[ℝ] G) (S : PMapSpectral.SteklovOperator H) (T : PMapSpectral.SteklovOperator G)
  (hg : (T.S.graph : Set (G × G)) =
    (U.toContinuousLinearEquiv.prodCongr U.toContinuousLinearEquiv) '' (S.S.graph : Set (H × H)))

include U hg

/-- Every labelled eigenspace, including the zero eigenspace, transports. -/
theorem eigenspace_mem_iff (σ : ℝ) (x : H) :
    U x ∈ T.eigenspace σ ↔ x ∈ S.eigenspace σ := by
  constructor
  · rintro ⟨hx,hTx⟩
    have hs := (IsometricOperatorGraphTransport.domain_iff U S.S T.S hg x).mp hx
    refine ⟨hs,U.injective ?_⟩
    exact (IsometricOperatorGraphTransport.action U S.S T.S hg ⟨x,hs⟩).symm.trans
      (hTx.trans (U.map_smul σ x).symm)
  · rintro ⟨hx,hSx⟩
    refine ⟨(IsometricOperatorGraphTransport.domain_iff U S.S T.S hg x).mpr hx,?_⟩
    exact (IsometricOperatorGraphTransport.action U S.S T.S hg ⟨x,hx⟩).trans
      ((congrArg U hSx).trans (U.map_smul σ x))

/-- A genuine onto isometry between entire literal eigenspaces. -/
def eigenspaceEquiv (σ : ℝ) : S.eigenspace σ ≃ₗᵢ[ℝ] T.eigenspace σ where
  toFun x := ⟨U x.1,(eigenspace_mem_iff U S T hg σ x.1).mpr x.2⟩
  invFun y := ⟨U.symm y.1,(eigenspace_mem_iff U S T hg σ (U.symm y.1)).mp
    (by simpa only [U.apply_symm_apply] using y.2)⟩
  left_inv x := Subtype.ext (U.symm_apply_apply x.1)
  right_inv y := Subtype.ext (U.apply_symm_apply y.1)
  map_add' _ _ := by apply Subtype.ext; exact U.map_add _ _
  map_smul' _ _ := by apply Subtype.ext; exact U.map_smul _ _
  norm_map' x := U.norm_map x.1

/-- Exact dimensions give native multiplicities without relying on a chosen basis. -/
theorem multiplicity_eq (σ : ℝ) :
    Module.finrank ℝ (T.eigenspace σ) = Module.finrank ℝ (S.eigenspace σ) :=
  (eigenspaceEquiv U S T hg σ).symm.toLinearEquiv.finrank_eq

/-- Actual eigenvalue existence is invariant, with domain membership transported. -/
theorem isEigenvalue_iff (σ : ℝ) : T.IsEigenvalue σ ↔ S.IsEigenvalue σ := by
  constructor
  · rintro ⟨y,hy0,hTy⟩
    have he : U.symm (y : G) ∈ S.eigenspace σ :=
      (eigenspace_mem_iff U S T hg σ _).mp
        (by simpa only [U.apply_symm_apply] using
          (show (y : G) ∈ T.eigenspace σ from ⟨y.2,hTy⟩))
    obtain ⟨hx,hSx⟩ := he
    refine ⟨⟨U.symm (y : G),hx⟩,?_,hSx⟩
    intro hz
    exact hy0 (U.symm.injective (hz.trans (map_zero U.symm).symm))
  · rintro ⟨x,hx0,hSx⟩
    have he := (eigenspace_mem_iff U S T hg σ (x : H)).mpr ⟨x.2,hSx⟩
    obtain ⟨hy,hTy⟩ := he
    refine ⟨⟨U (x : H),hy⟩,?_,hTy⟩
    intro hz
    exact hx0 (U.injective (hz.trans (map_zero U).symm))

/-- This is the actual unbounded real spectrum defined by bounded inverses,
using the compact-resolvent theorem that excludes continuous spectrum. -/
theorem spectrum_eq : PMapRealSpectrum.spectrum T.S = PMapRealSpectrum.spectrum S.S := by
  ext σ
  rw [PMapRealSpectrum.mem_spectrum_iff, PMapRealSpectrum.mem_spectrum_iff,
    isEigenvalue_iff U S T hg]

end SteklovLean.IsometricSteklovSpectralTransport

/-- info: 'SteklovLean.IsometricSteklovSpectralTransport.eigenspace_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricSteklovSpectralTransport.eigenspace_mem_iff

/-- info: 'SteklovLean.IsometricSteklovSpectralTransport.eigenspaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricSteklovSpectralTransport.eigenspaceEquiv

/-- info: 'SteklovLean.IsometricSteklovSpectralTransport.multiplicity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricSteklovSpectralTransport.multiplicity_eq

/-- info: 'SteklovLean.IsometricSteklovSpectralTransport.isEigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricSteklovSpectralTransport.isEigenvalue_iff

/-- info: 'SteklovLean.IsometricSteklovSpectralTransport.spectrum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricSteklovSpectralTransport.spectrum_eq
