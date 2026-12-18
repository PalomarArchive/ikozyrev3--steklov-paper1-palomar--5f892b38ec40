module

public import SteklovLean.Palomar.Paper1.Bridge.KernelGraph

@[expose] public section

/-! B4.13: literal unique decomposition and the exact symplectic Lagrangian condition. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean

theorem public_omega_eq (x y : DataSpace) :
    Palomar.Paper1.omega x y = ConformalLagrangianDictionary.omega x y := rfl

theorem isotropic_rank_iff_lagrangian (L : Submodule ℝ DataSpace) :
    ((∀ x ∈ L, ∀ y ∈ L, Palomar.Paper1.omega x y = 0) ∧ Module.finrank ℝ L = 3) ↔
      IsLagrangian ConformalLagrangianDictionary.omega L := by
  have hω := ConformalLagrangianDictionary.omega_isSymplectic (E := Coeff)
  have hdim : Module.finrank ℝ DataSpace = 6 := by simp [DataSpace, Coeff]
  constructor
  · rintro ⟨hi, hr⟩
    have hle : L ≤ LinearMap.BilinForm.orthogonal ConformalLagrangianDictionary.omega L :=
      fun y hy x hx ↦ hi x hx y hy
    have hd := LinearMap.BilinForm.finrank_orthogonal
      (B := ConformalLagrangianDictionary.omega) hω.nondeg L
    change Module.finrank ℝ (LinearMap.BilinForm.orthogonal
      (ConformalLagrangianDictionary.omega (E := Coeff)) L) =
        Module.finrank ℝ DataSpace - Module.finrank ℝ L at hd
    rw [hdim, hr] at hd
    have hrank : Module.finrank ℝ (LinearMap.BilinForm.orthogonal
        ConformalLagrangianDictionary.omega L) ≤ Module.finrank ℝ L := by omega
    exact (Submodule.eq_of_le_of_finrank_le hle hrank).symm
  · intro h
    refine ⟨fun x hx y hy ↦ h.isIsotropic hy x hx, ?_⟩
    have hd := h.two_mul_finrank hω
    change 2 * Module.finrank ℝ L = Module.finrank ℝ DataSpace at hd
    rw [hdim] at hd
    omega

theorem isCompl_iff_unique_decomposition (K L : Submodule ℝ DataSpace) :
    IsCompl K L ↔ ∀ q : DataSpace, ∃! xy : DataSpace × DataSpace,
      xy.1 ∈ K ∧ xy.2 ∈ L ∧ q = xy.1 + xy.2 := by
  constructor
  · intro h q
    obtain ⟨x, y, hxy, huniq⟩ := Submodule.existsUnique_add_of_isCompl h q
    refine ⟨(x, y), ⟨x.property, y.property, hxy.symm⟩, ?_⟩
    rintro xy ⟨hx, hy, he⟩
    obtain ⟨he1, he2⟩ := huniq ⟨xy.1, hx⟩ ⟨xy.2, hy⟩ he.symm
    exact Prod.ext (congrArg Subtype.val he1) (congrArg Subtype.val he2)
  · intro h
    refine ⟨Submodule.disjoint_def.mpr ?_, ?_⟩
    · intro z hzK hzL
      have hp : (z, -z) = ((0 : DataSpace), (0 : DataSpace)) := (h 0).unique
        ⟨hzK, L.neg_mem hzL, by simp⟩ ⟨K.zero_mem, L.zero_mem, by simp⟩
      exact congrArg Prod.fst hp
    · apply codisjoint_iff.mpr
      apply top_unique
      intro q _
      obtain ⟨xy, ⟨hx, hy, he⟩, _⟩ := h q
      exact Submodule.mem_sup.mpr ⟨xy.1, hx, xy.2, hy, he.symm⟩

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

theorem normalization_iff_lagrangian_complement (Q : Coeff →ₗ[ℝ] Coeff)
    (hQ : kernelData S P = Q.graph) (L : Submodule ℝ DataSpace) :
    Normalization S P L ↔ IsCompl Q.graph L ∧ IsLagrangian ConformalLagrangianDictionary.omega L := by
  unfold Normalization
  rw [hQ]
  rw [isCompl_iff_unique_decomposition, ← isotropic_rank_iff_lagrangian]
  tauto

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.normalization_iff_lagrangian_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.normalization_iff_lagrangian_complement
