module

public import SteklovLean.EndAsymptoticData

@[expose] public section

/-!
# Asymptotic data for finitely many ends of varying orders

This is the exact finite-dimensional space in
`paper/conformal/2026-09-23/paper1_conformal.tex`, lines 230 and 358--363.
For an end `l` of order `order l`, one coefficient block has
`2 * order l + 1` real coordinates.  The full asymptotic datum is a pair
`(c,d)` of such blocks, and its form is

`2π (⟨c,d'⟩ - ⟨d,c'⟩)`.

The module proves the dimension formula and symplecticity for arbitrary
finite end types and varying orders.  Extraction of these coefficients from
harmonic functions is a separate analytic construction.
-/

open LinearMap (BilinForm)
open Matrix

noncomputable section

namespace SteklovLean.ConformalVariableOrderAsymptoticData

variable (J : Type*) [Fintype J] (order : J → ℕ)

/-- All principal (or all regular) coefficient blocks, with the order allowed
to vary from end to end. -/
abbrev Coefficients := (l : J) → Fin (2 * order l + 1) → ℝ

/-- A single growing mode, recording both its end and its mode inside that end. -/
abbrev ModeIndex := Σ l : J, Fin (2 * order l + 1)

/-- The same coefficient coordinates equipped with their canonical Euclidean
`\ell²` norm.  The plain `Coefficients` carrier above uses the product
sup-norm, so it is finite-dimensional but is not an inner-product space with
that norm.  Spectral adjoints must therefore be taken on this carrier. -/
abbrev EuclideanCoefficients := EuclideanSpace ℝ (ModeIndex J order)

/-- Flatten the endwise coefficient blocks into the Euclidean mode vector.
This equivalence preserves every labelled coefficient; only the normed-space
presentation changes from the product sup-norm to the Euclidean norm. -/
def coefficientLinearEquiv :
    EuclideanCoefficients J order ≃ₗ[ℝ] Coefficients J order where
  toFun z l n := z ⟨l, n⟩
  invFun c := WithLp.toLp 2 (fun i ↦ c i.1 i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by ext i; rfl
  right_inv c := by ext l n; rfl

/-- The coefficient-flattening equivalence as a continuous linear
equivalence.  Continuity follows from finite dimensionality. -/
def coefficientEquiv :
    EuclideanCoefficients J order ≃L[ℝ] Coefficients J order :=
  (coefficientLinearEquiv J order).toContinuousLinearEquiv

@[simp] theorem coefficientEquiv_apply
    (z : EuclideanCoefficients J order) (l : J)
    (n : Fin (2 * order l + 1)) :
    coefficientEquiv J order z l n = z ⟨l, n⟩ :=
  rfl

@[simp] theorem coefficientEquiv_symm_apply
    (c : Coefficients J order) (i : ModeIndex J order) :
    (coefficientEquiv J order).symm c i = c i.1 i.2 :=
  rfl

/-- The coefficient vector which is one at one endwise mode and zero elsewhere. -/
def coefficientUnit (i : ModeIndex J order) : Coefficients J order := by
  classical
  exact Pi.single i.1 (Pi.single i.2 1)

omit [Fintype J] in
@[simp] theorem coefficientUnit_apply_same (i : ModeIndex J order) :
    coefficientUnit J order i i.1 i.2 = 1 := by
  simp [coefficientUnit]

/-- The canonical individual endwise modes form a linearly independent family. -/
theorem coefficientUnit_linearIndependent :
    LinearIndependent ℝ (coefficientUnit J order) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h := congrFun (congrFun ha i.1) i.2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [Fintype.sum_sigma] at h
  rw [Finset.sum_eq_single i.1] at h
  · rw [Finset.sum_eq_single i.2] at h
    · simpa [coefficientUnit] using h
    · intro j _ hji
      simp [coefficientUnit, hji]
    · simp
  · intro l _ hli
    simp [coefficientUnit, hli]
  · simp

/-- The paper's full asymptotic data space `𝒜 = ℝᴺ × ℝᴺ`, written without
choosing an enumeration of its endwise coordinates. -/
abbrev Data := Coefficients J order × Coefficients J order

/-- The Euclidean pairing on the endwise coefficient space. -/
def pairing (c d : Coefficients J order) : ℝ :=
  ∑ l, dotProduct (c l) (d l)

/-- Pairing against one labelled coefficient vector reads that coordinate. -/
@[simp] theorem pairing_coefficientUnit_right
    (c : Coefficients J order) (i : ModeIndex J order) :
    pairing J order c (coefficientUnit J order i) = c i.1 i.2 := by
  classical
  unfold pairing
  rw [Finset.sum_eq_single i.1]
  · unfold dotProduct
    rw [Finset.sum_eq_single i.2]
    · simp [coefficientUnit]
    · intro n _ hni
      simp [coefficientUnit, hni]
    · simp
  · intro l _ hli
    simp [coefficientUnit, hli]
  · simp

/-- The same coordinate reading with the unit vector in the left slot. -/
@[simp] theorem pairing_coefficientUnit_left
    (c : Coefficients J order) (i : ModeIndex J order) :
    pairing J order (coefficientUnit J order i) c = c i.1 i.2 := by
  rw [show pairing J order (coefficientUnit J order i) c =
      pairing J order c (coefficientUnit J order i) by
    unfold pairing
    apply Finset.sum_congr rfl
    intro l _
    exact dotProduct_comm _ _]
  exact pairing_coefficientUnit_right J order c i

/-- The explicit asymptotic symplectic form from equation `omega_explicit`. -/
def omega : BilinForm ℝ (Data J order) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ 2 * Real.pi * (pairing J order u.1 v.2 - pairing J order u.2 v.1))
    (by intros; simp [pairing, add_dotProduct, Finset.sum_add_distrib]; ring)
    (by
      intros
      simp only [pairing, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_dotProduct, smul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring)
    (by intros; simp [pairing, dotProduct_add, Finset.sum_add_distrib]; ring)
    (by
      intros
      simp only [pairing, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        dotProduct_smul, smul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring)

@[simp] theorem omega_apply (u v : Data J order) :
    omega J order u v =
      2 * Real.pi * (pairing J order u.1 v.2 - pairing J order u.2 v.1) := rfl

/-- There are exactly `Σ l, (2 * order l + 1)` principal coefficients. -/
theorem finrank_coefficients :
    Module.finrank ℝ (Coefficients J order) = ∑ l, (2 * order l + 1) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin]

/-- The full `(c,d)` data space has twice the principal-coefficient dimension. -/
  theorem finrank_data :
    Module.finrank ℝ (Data J order) = 2 * ∑ l, (2 * order l + 1) := by
  rw [Module.finrank_prod, finrank_coefficients]
  omega

/-- The displayed form is alternating. -/
theorem omega_isAlt : (omega J order).IsAlt := by
  intro u
  simp [omega_apply, pairing, dotProduct_comm]

/-- The displayed form separates its left argument. -/
theorem omega_separatingLeft : (omega J order).SeparatingLeft := by
  classical
  intro u hu
  apply Prod.ext
  · funext l
    have h := hu (0, Pi.single l (u.1 l))
    rw [omega_apply] at h
    have hpair : pairing J order u.1 (Pi.single l (u.1 l)) =
        dotProduct (u.1 l) (u.1 l) := by
      unfold pairing
      rw [Finset.sum_eq_single l]
      · rw [Pi.single_eq_same]
      · intro b _ hbl
        rw [Pi.single_eq_of_ne hbl, dotProduct_zero]
      · simp
    rw [hpair] at h
    simp [pairing] at h
    simpa using h
  · funext l
    have h := hu (Pi.single l (u.2 l), 0)
    rw [omega_apply] at h
    have hpair : pairing J order u.2 (Pi.single l (u.2 l)) =
        dotProduct (u.2 l) (u.2 l) := by
      unfold pairing
      rw [Finset.sum_eq_single l]
      · rw [Pi.single_eq_same]
      · intro b _ hbl
        rw [Pi.single_eq_of_ne hbl, dotProduct_zero]
      · simp
    rw [hpair] at h
    simp [pairing] at h
    simpa using h

/-- The explicit varying-order form is nondegenerate. -/
theorem omega_nondegenerate : (omega J order).Nondegenerate :=
  (omega_isAlt J order).isRefl.nondegenerate_iff_separatingLeft.mpr
    (omega_separatingLeft J order)

/-- The paper's full varying-order asymptotic data space is symplectic. -/
theorem omega_isSymplectic : IsSymplectic (omega J order) :=
  ⟨omega_isAlt J order, omega_nondegenerate J order⟩

end SteklovLean.ConformalVariableOrderAsymptoticData

section AxiomCheck

open SteklovLean.ConformalVariableOrderAsymptoticData

/-- info: 'SteklovLean.ConformalVariableOrderAsymptoticData.coefficientEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficientEquiv

/-- info: 'SteklovLean.ConformalVariableOrderAsymptoticData.finrank_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finrank_coefficients

/-- info: 'SteklovLean.ConformalVariableOrderAsymptoticData.finrank_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finrank_data

/-- info: 'SteklovLean.ConformalVariableOrderAsymptoticData.coefficientUnit_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficientUnit_linearIndependent

/-- info: 'SteklovLean.ConformalVariableOrderAsymptoticData.omega_isSymplectic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms omega_isSymplectic

end AxiomCheck
