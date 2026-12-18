module
public import SteklovLean.Palomar.Paper1.BridgeV2.KernelGraph
@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean
variable {L : ℕ} (order : Fin L → ℕ)

theorem public_omega_eq (x y : V2.Data order) :
    V2.omega order x y = ConformalLagrangianDictionary.omega x y := rfl

theorem isotropic_rank_iff_lagrangian (L : Submodule ℝ (V2.Data order)) :
    ((∀ x ∈ L, ∀ y ∈ L, V2.omega order x y = 0) ∧ Module.finrank ℝ L = V2.modeCount order) ↔
      IsLagrangian ConformalLagrangianDictionary.omega L := by
  have hω := ConformalLagrangianDictionary.omega_isSymplectic (E := V2.Coefficients order)
  have hdim : Module.finrank ℝ (V2.Data order) = 2 * V2.modeCount order := by
    simp [V2.Data, V2.Coefficients, V2.Modes, V2.modeCount, Fintype.card_sigma, two_mul]
  constructor
  · rintro ⟨hi, hr⟩
    have hle : L ≤ LinearMap.BilinForm.orthogonal ConformalLagrangianDictionary.omega L :=
      fun y hy x hx ↦ hi x hx y hy
    have hd := LinearMap.BilinForm.finrank_orthogonal
      (B := ConformalLagrangianDictionary.omega) hω.nondeg L
    change Module.finrank ℝ (LinearMap.BilinForm.orthogonal
      (ConformalLagrangianDictionary.omega (E := V2.Coefficients order)) L) =
        Module.finrank ℝ (V2.Data order) - Module.finrank ℝ L at hd
    rw [hdim, hr] at hd
    have hrank : Module.finrank ℝ (LinearMap.BilinForm.orthogonal
        ConformalLagrangianDictionary.omega L) ≤ Module.finrank ℝ L := by omega
    exact (Submodule.eq_of_le_of_finrank_le hle hrank).symm
  · intro h
    refine ⟨fun x hx y hy ↦ h.isIsotropic hy x hx, ?_⟩
    have hd := h.two_mul_finrank hω
    change 2 * Module.finrank ℝ L = Module.finrank ℝ (V2.Data order) at hd
    rw [hdim] at hd
    omega

theorem isCompl_iff_unique_decomposition (K L : Submodule ℝ (V2.Data order)) :
    IsCompl K L ↔ ∀ q : V2.Data order, ∃! xy : V2.Data order × V2.Data order,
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
      have hp : (z, -z) = ((0 : V2.Data order), (0 : V2.Data order)) := (h 0).unique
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
  (G : V2.Geometry (M := M) L)

theorem normalization_iff_lagrangian_complement (Q : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order)
    (hQ : V2.kernelData G order = Q.graph) (L : Submodule ℝ (V2.Data order)) :
    V2.Normalization G order L ↔ IsCompl Q.graph L ∧ IsLagrangian ConformalLagrangianDictionary.omega L := by
  unfold V2.Normalization
  rw [hQ]
  rw [isCompl_iff_unique_decomposition order, ← isotropic_rank_iff_lagrangian order]
  tauto

end Palomar.Paper1.BridgeV2

