module

public import SteklovLean.PlanarFluxPrimitive

@[expose] public section

noncomputable section
open Set
open scoped ContDiff Topology
namespace SteklovLean.PlanarFluxReflection
abbrev Plane := ℝ × ℝ

def reflect (k : ℝ) : Plane →L[ℝ] Plane :=
  ((-k) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
def piola (k : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((-k) • ContinuousLinearMap.snd ℝ ℝ ℝ)
def reflected (k : ℝ) (V : Plane → Plane) : Plane → Plane := piola k ∘ V ∘ reflect k

def extension (V : Plane → Plane) : Plane → Plane :=
  fun z ↦ (6 : ℝ) • reflected 1 V z - (8 : ℝ) • reflected 2 V z + (3 : ℝ) • reflected 3 V z

def transformed (k : ℝ) (D : Plane →L[ℝ] Plane) : Plane →L[ℝ] Plane :=
  (piola k).comp (D.comp (reflect k))

def divergence (D : Plane →L[ℝ] Plane) : ℝ := (D (1, 0)).1 + (D (0, 1)).2

/-- Piola reflection preserves the divergence equation, including its scale. -/
theorem divergence_transformed (k : ℝ) (D : Plane →L[ℝ] Plane) :
    divergence (transformed k D) = -k * divergence D := by
  have h0 : reflect k (1, 0) = (-k) • (1, 0) := by simp [reflect]
  have h1 : reflect k (0, 1) = (0, 1) := by simp [reflect]
  change (piola k (D (reflect k (1, 0)))).1 + (piola k (D (reflect k (0, 1)))).2 = _
  rw [h0, h1, map_smul]
  simp [piola, divergence]
  ring

/-- The three reflected fluxes match the original value on the interface. -/
theorem extension_eq_on_boundary (V : Plane → Plane) (z : Plane) (hz : z.1 = 0) :
    extension V z = V z := by
  have hr (k : ℝ) : reflect k z = z := by ext <;> simp [reflect, hz]
  ext <;> simp [extension, reflected, Function.comp_def, hr, piola] <;> ring

/-- The three reflection weights match the full first differential, with
both normal and tangential derivatives, at a common boundary jet. -/
theorem transformed_combination (D : Plane →L[ℝ] Plane) :
    (6 : ℝ) • transformed 1 D - (8 : ℝ) • transformed 2 D + (3 : ℝ) • transformed 3 D = D := by
  have h (k : ℝ) (z : Plane) : D (reflect k z) = (-k) • D (z.1, 0) + D (0, z.2) := by
    rw [← map_smul, ← map_add]
    congr 1
    ext <;> simp [reflect]
  apply ContinuousLinearMap.ext
  intro z
  have hd : D z = D (z.1, 0) + D (0, z.2) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  simp only [add_apply, sub_apply,
    smul_apply, transformed, ContinuousLinearMap.comp_apply, h]
  rw [hd]
  apply Prod.ext <;> simp [piola] <;> ring

/-- Ordinary differentiation of a reflected flux uses the true Piola matrix. -/
theorem hasFDerivAt_reflected (k : ℝ) {V : Plane → Plane} {z : Plane}
    {D : Plane →L[ℝ] Plane} (hV : HasFDerivAt V D (reflect k z)) :
    HasFDerivAt (reflected k V) (transformed k D) z :=
  (piola k).hasFDerivAt.comp z (hV.comp z (reflect k).hasFDerivAt)

set_option backward.isDefEq.respectTransparency false in
/-- The reflected continuation has exactly the original first jet at the
interface; differentiability of the original flux is the only analytic input. -/
theorem hasFDerivAt_extension_boundary {V : Plane → Plane} {z : Plane}
    {D : Plane →L[ℝ] Plane} (hz : z.1 = 0) (hV : HasFDerivAt V D z) :
    HasFDerivAt (extension V) D z := by
  have hr (k : ℝ) : reflect k z = z := by ext <;> simp [reflect, hz]
  have h1 := hasFDerivAt_reflected 1 (V := V) (z := z) (D := D) (by simpa only [hr] using hV)
  have h2 := hasFDerivAt_reflected 2 (V := V) (z := z) (D := D) (by simpa only [hr] using hV)
  have h3 := hasFDerivAt_reflected 3 (V := V) (z := z) (D := D) (by simpa only [hr] using hV)
  have ht := ((h1.const_smul (6 : ℝ)).sub (h2.const_smul (8 : ℝ))).add (h3.const_smul (3 : ℝ))
  change HasFDerivAt (extension V)
    ((6 : ℝ) • transformed 1 D - (8 : ℝ) • transformed 2 D + (3 : ℝ) • transformed 3 D) z at ht
  rw [transformed_combination] at ht
  exact ht

/-- The reflected combination preserves zero divergence wherever the three
reflected source points satisfy the original divergence equation. -/
theorem divergence_extension {V : Plane → Plane} {z : Plane}
    (h1 : DifferentiableAt ℝ V (reflect 1 z))
    (h2 : DifferentiableAt ℝ V (reflect 2 z))
    (h3 : DifferentiableAt ℝ V (reflect 3 z))
    (hd1 : divergence (fderiv ℝ V (reflect 1 z)) = 0)
    (hd2 : divergence (fderiv ℝ V (reflect 2 z)) = 0)
    (hd3 : divergence (fderiv ℝ V (reflect 3 z)) = 0) :
    divergence (fderiv ℝ (extension V) z) = 0 := by
  have h := (((hasFDerivAt_reflected 1 h1.hasFDerivAt).const_smul (6 : ℝ)).sub
    ((hasFDerivAt_reflected 2 h2.hasFDerivAt).const_smul (8 : ℝ))).add
    ((hasFDerivAt_reflected 3 h3.hasFDerivAt).const_smul (3 : ℝ))
  change HasFDerivAt (extension V) _ z at h
  rw [h.fderiv]
  have hdiv (A B C : Plane →L[ℝ] Plane) :
      divergence ((6 : ℝ) • A - (8 : ℝ) • B + (3 : ℝ) • C) =
        6 * divergence A - 8 * divergence B + 3 * divergence C := by
    simp [divergence]
    ring
  rw [hdiv, divergence_transformed, divergence_transformed, divergence_transformed,
    hd1, hd2, hd3]
  ring

end SteklovLean.PlanarFluxReflection

/-- info: 'SteklovLean.PlanarFluxReflection.divergence_transformed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxReflection.divergence_transformed

/-- info: 'SteklovLean.PlanarFluxReflection.extension_eq_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxReflection.extension_eq_on_boundary

/-- info: 'SteklovLean.PlanarFluxReflection.transformed_combination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxReflection.transformed_combination

/-- info: 'SteklovLean.PlanarFluxReflection.hasFDerivAt_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxReflection.hasFDerivAt_reflected

/-- info: 'SteklovLean.PlanarFluxReflection.hasFDerivAt_extension_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxReflection.hasFDerivAt_extension_boundary

/-- info: 'SteklovLean.PlanarFluxReflection.divergence_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxReflection.divergence_extension
