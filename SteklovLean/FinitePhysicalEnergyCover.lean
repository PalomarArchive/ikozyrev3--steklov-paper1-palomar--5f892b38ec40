module

public import SteklovLean.InvariantWeakNormComparison

@[expose] public section

/-! # Integral-square control from a finite physical cover -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SteklovLean.FinitePhysicalEnergyCover

variable {X : Type*} [MeasurableSpace X]

/-- A compact core and finitely many measurable tails control the full
square integral whenever they cover the underlying space. Overlap is allowed. -/
theorem integral_sq_le_core_add_sum {kappa : Type*} [Fintype kappa]
    (mu : Measure X) (f : X → ℝ) (K : Set X) (U : kappa → Set X)
    (hK : MeasurableSet K) (hU : ∀ j, MeasurableSet (U j))
    (hcover : K ∪ ⋃ j, U j = Set.univ)
    (hf : Integrable (fun x ↦ f x ^ 2) mu) :
    (∫ x, f x ^ 2 ∂mu) ≤
      (∫ x in K, f x ^ 2 ∂mu) + ∑ j, ∫ x in U j, f x ^ 2 ∂mu := by
  let g := fun x : X ↦ f x ^ 2
  have hg0 (x : X) : 0 ≤ g x := sq_nonneg _
  have hind0 (j : kappa) (x : X) : 0 ≤ (U j).indicator g x := by
    by_cases hx : x ∈ U j <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hg0]
  have hpoint (x : X) :
      g x ≤ K.indicator g x + ∑ j, (U j).indicator g x := by
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hind0 j x)
    · rw [Set.indicator_of_notMem hxK, zero_add]
      have hx : x ∈ K ∪ ⋃ j, U j := by rw [hcover]; trivial
      rcases hx with hx | hx
      · exact False.elim (hxK hx)
      · rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
        have hj := Finset.single_le_sum (fun i _ ↦ hind0 i x) (Finset.mem_univ j)
        simpa only [Set.indicator_of_mem hxj] using hj
  have hKi : Integrable (K.indicator g) mu := hf.indicator hK
  have hUi (j : kappa) : Integrable ((U j).indicator g) mu := hf.indicator (hU j)
  have hsum : Integrable (fun x ↦ ∑ j, (U j).indicator g x) mu :=
    integrable_finsetSum Finset.univ (fun j _ ↦ hUi j)
  have hbound := integral_mono hf (hKi.add hsum) hpoint
  calc
    (∫ x, f x ^ 2 ∂mu) ≤
        ∫ x, (K.indicator g + fun x ↦ ∑ j, (U j).indicator g x) x ∂mu := hbound
    _ = (∫ x, K.indicator g x ∂mu) +
        ∫ x, ∑ j, (U j).indicator g x ∂mu := integral_add hKi hsum
    _ = (∫ x in K, f x ^ 2 ∂mu) + ∑ j, ∫ x in U j, f x ^ 2 ∂mu := by
      rw [integral_finsetSum Finset.univ (fun j _ ↦ hUi j), integral_indicator hK]
      simp_rw [integral_indicator (hU _)]
      rfl

/-- A finite measurable cover of one region controls the square integral on
that region.  The covering sets may overlap and may extend beyond the region. -/
theorem integral_sq_restrict_le_core_add_sum {kappa : Type*} [Fintype kappa]
    (mu : Measure X) (f : X → ℝ) (K L : Set X) (U : kappa → Set X)
    (hK : MeasurableSet K) (hL : MeasurableSet L)
    (hU : ∀ j, MeasurableSet (U j))
    (hcover : K ⊆ L ∪ ⋃ j, U j)
    (hf : Integrable (fun x ↦ f x ^ 2) mu) :
    (∫ x in K, f x ^ 2 ∂mu) ≤
      (∫ x in L, f x ^ 2 ∂mu) + ∑ j, ∫ x in U j, f x ^ 2 ∂mu := by
  let g := fun x : X ↦ f x ^ 2
  have hg0 (x : X) : 0 ≤ g x := sq_nonneg _
  have hU0 (j : kappa) (x : X) : 0 ≤ (U j).indicator g x := by
    by_cases hx : x ∈ U j <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hg0]
  have hpoint (x : X) :
      K.indicator g x ≤ L.indicator g x + ∑ j, (U j).indicator g x := by
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      have hx := hcover hxK
      rcases hx with hxL | hxU
      · rw [Set.indicator_of_mem hxL]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hU0 j x)
      · rcases Set.mem_iUnion.mp hxU with ⟨j, hxj⟩
        have hj := Finset.single_le_sum (fun i _ ↦ hU0 i x) (Finset.mem_univ j)
        exact le_trans (by simpa only [Set.indicator_of_mem hxj] using hj)
          (le_add_of_nonneg_left (by
            by_cases hxL : x ∈ L <;>
              simp [Set.indicator_of_mem, Set.indicator_of_notMem, hxL, hg0]))
    · rw [Set.indicator_of_notMem hxK]
      exact add_nonneg (by
        by_cases hxL : x ∈ L <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hxL, hg0])
        (Finset.sum_nonneg fun j _ ↦ hU0 j x)
  have hKi : Integrable (K.indicator g) mu := hf.indicator hK
  have hLi : Integrable (L.indicator g) mu := hf.indicator hL
  have hUi (j : kappa) : Integrable ((U j).indicator g) mu := hf.indicator (hU j)
  have hsum : Integrable (fun x ↦ ∑ j, (U j).indicator g x) mu :=
    integrable_finsetSum Finset.univ (fun j _ ↦ hUi j)
  have hbound := integral_mono hKi (hLi.add hsum) hpoint
  calc
    (∫ x in K, f x ^ 2 ∂mu) = ∫ x, K.indicator g x ∂mu :=
      (integral_indicator hK).symm
    _ ≤ ∫ x, (L.indicator g + fun x ↦ ∑ j, (U j).indicator g x) x ∂mu := hbound
    _ = (∫ x, L.indicator g x ∂mu) +
        ∫ x, ∑ j, (U j).indicator g x ∂mu := integral_add hLi hsum
    _ = (∫ x in L, f x ^ 2 ∂mu) + ∑ j, ∫ x in U j, f x ^ 2 ∂mu := by
      rw [integral_finsetSum Finset.univ (fun j _ ↦ hUi j), integral_indicator hL]
      simp_rw [integral_indicator (hU _)]
      rfl

end SteklovLean.FinitePhysicalEnergyCover

section AxiomCheck

/-- info: 'SteklovLean.FinitePhysicalEnergyCover.integral_sq_le_core_add_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalEnergyCover.integral_sq_le_core_add_sum

/-- info: 'SteklovLean.FinitePhysicalEnergyCover.integral_sq_restrict_le_core_add_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalEnergyCover.integral_sq_restrict_le_core_add_sum

end AxiomCheck
