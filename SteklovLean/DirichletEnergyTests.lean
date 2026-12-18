module

public import SteklovLean.OriginalCompactEnergy
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.DirichletEnergyTests
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- The actual scalar test submodule for homogeneous Dirichlet energy.
This is an algebraic carrier only; no inherited function-space topology is
claimed to be the energy topology. -/
def tests : Submodule ℝ (M → ℝ) where
  carrier := {f | ContMDiff I 𝓘(ℝ, ℝ) 2 f ∧ HasCompactSupport f ∧
    ∀ x ∈ (I).boundary M, f x = 0}
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hs,hz⟩ ⟨hg,ht,hw⟩
    exact ⟨hf.add hg,hs.add ht,fun x hx ↦ by simp [hz x hx,hw x hx]⟩
  smul_mem' := by
    rintro c f ⟨hf,hs,hz⟩
    exact ⟨(contMDiff_const.mul hf),hs.smul_left,fun x hx ↦ by simp [hz x hx]⟩

@[simp] theorem mem_tests {f : M → ℝ} :
    f ∈ tests I ↔ ContMDiff I 𝓘(ℝ, ℝ) 2 f ∧ HasCompactSupport f ∧
      ∀ x ∈ (I).boundary M, f x = 0 := Iff.rfl

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

/-- An L2 load on a compact set pairs linearly with the original tests.
Integrability of each product is proved from the two actual local L2 classes. -/
def load (K : Set M) (hK : IsCompact K) (ρ : M → ℝ) (hρ : MemLp ρ 2 (μ.restrict K)) :
    (tests (M := M) I) →ₗ[ℝ] ℝ where
  toFun f := ∫ x in K, ρ x * f.val x ∂μ
  map_add' f g := by
    have hmem (u : tests (M := M) I) : MemLp u.val 2 (μ.restrict K) :=
      (memLp_two_iff_integrable_sq_norm u.property.1.continuous.aestronglyMeasurable).2
        ((u.property.1.continuous.norm.pow 2).continuousOn.integrableOn_compact hK)
    change (∫ x in K, ρ x * (f.val x + g.val x) ∂μ) = _
    simp_rw [mul_add]
    exact integral_add (hρ.integrable_mul (hmem f)) (hρ.integrable_mul (hmem g))
  map_smul' c f := by
    change (∫ x in K, ρ x * (c * f.val x) ∂μ) = c * _
    simp_rw [mul_left_comm (ρ _) c]
    exact integral_const_mul c _

@[simp] theorem load_apply (K : Set M) (hK : IsCompact K) (ρ : M → ℝ)
    (hρ : MemLp ρ 2 (μ.restrict K)) (f : tests (M := M) I) :
    load I μ K hK ρ hρ f = ∫ x in K, ρ x * f.val x ∂μ := rfl

end SteklovLean.DirichletEnergyTests

/-- info: 'SteklovLean.DirichletEnergyTests.tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyTests.tests

/-- info: 'SteklovLean.DirichletEnergyTests.mem_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyTests.mem_tests

/-- info: 'SteklovLean.DirichletEnergyTests.load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyTests.load

/-- info: 'SteklovLean.DirichletEnergyTests.load_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyTests.load_apply
