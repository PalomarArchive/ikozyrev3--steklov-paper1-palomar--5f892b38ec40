module

public import SteklovLean.WeakJetSobolevH3
public import SteklovLean.SobolevSmoothRepresentative

@[expose] public section

/-!
# A compact weak fourth jet gives Sobolev order four

This is the finite regularity bridge needed after the second local
variable-coefficient bootstrap.  The diagonal second derivatives form the
distributional Laplacian of the scalar.  Their diagonal fourth derivatives
show that this Laplacian belongs to `H²`, so constant-coefficient elliptic
regularity gives `H⁴`; in dimension two the Fourier representative theorem
then supplies a genuine `C²` representative of the same scalar.
-/

noncomputable section

open MeasureTheory Set Filter TemperedDistribution
open scoped ContDiff Laplacian LineDeriv

namespace SteklovLean.WeakJetSobolevH4

open CompactWeakSchwartz WeakDeriv
open SteklovLean.WeakJetSobolevH3

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem memSobolev_zero {f : E → ℝ}
    (hf : MemLp f 2 (volume : Measure E)) :
    MemSobolev 0 2 (complexDistribution hf) :=
  memSobolev_zero_iff.mpr ⟨_, rfl⟩

/-- If the Laplacian of an `L²` scalar is represented by an `L²` field, the
scalar belongs to `H²`. -/
theorem memSobolev_two_of_laplacian
    {f Δf : E → ℝ}
    (hf : MemLp f 2 (volume : Measure E))
    (hΔf : MemLp Δf 2 volume)
    (hΔ : Δ (complexDistribution hf) = complexDistribution hΔf) :
    MemSobolev 2 2 (complexDistribution hf) := by
  have hΔzero : MemSobolev 0 2 (Δ (complexDistribution hf)) := by
    rw [hΔ]
    exact memSobolev_zero hΔf
  simpa using Elliptic.memSobolev_of_laplacian (memSobolev_zero hf) hΔzero

/-- If the diagonal second derivatives of `f` are `H²`, then `f` is `H⁴`.
The hypotheses expose only the two Laplacian identities used by the proof. -/
theorem memSobolev_four_of_second_fourth
    {f : E → ℝ} {h : Fin 2 → E → ℝ}
    {q : Fin 2 → Fin 2 → E → ℝ}
    (hf : MemLp f 2 (volume : Measure E))
    (hh : ∀ i, MemLp (h i) 2 volume)
    (hq : ∀ i k, MemLp (q i k) 2 volume)
    (hΔ : Δ (complexDistribution hf) =
      ∑ i, complexDistribution (hh i))
    (hΔh : ∀ i, Δ (complexDistribution (hh i)) =
      ∑ k, complexDistribution (hq i k)) :
    MemSobolev 4 2 (complexDistribution hf) := by
  have hΔzero : MemSobolev 0 2 (Δ (complexDistribution hf)) := by
    rw [hΔ, Fin.sum_univ_two]
    exact (memSobolev_zero (hh 0)).add (memSobolev_zero (hh 1))
  have hf2 : MemSobolev 2 2 (complexDistribution hf) := by
    simpa using Elliptic.memSobolev_of_laplacian (memSobolev_zero hf) hΔzero
  have hh2 (i : Fin 2) : MemSobolev 2 2 (complexDistribution (hh i)) := by
    have hΔi : MemSobolev 0 2 (Δ (complexDistribution (hh i))) := by
      rw [hΔh i, Fin.sum_univ_two]
      exact (memSobolev_zero (hq i 0)).add (memSobolev_zero (hq i 1))
    simpa using Elliptic.memSobolev_of_laplacian
      (memSobolev_zero (hh i)) hΔi
  have hΔtwo : MemSobolev 2 2 (Δ (complexDistribution hf)) := by
    rw [hΔ, Fin.sum_univ_two]
    exact (hh2 0).add (hh2 1)
  simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using
    Elliptic.memSobolev_of_laplacian hf2 hΔtwo

/-- A compactly supported weak jet through ordered fourth derivatives gives
`H⁴` for its scalar slot. -/
theorem memSobolev_four_of_compact_weak_jet
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g : Fin 2 → E → ℝ}
    {h : Fin 2 → Fin 2 → E → ℝ}
    {j : Fin 2 → Fin 2 → Fin 2 → E → ℝ}
    {q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E → ℝ}
    {K : Set E}
    (hf : MemLp f 2 (volume : Measure E))
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hh : ∀ i k, MemLp (h i k) 2 volume)
    (hj : ∀ i k l, MemLp (j i k l) 2 volume)
    (hq : ∀ i k l m, MemLp (q i k l m) 2 volume)
    (hK : IsCompact K)
    (hz : ∀ᵐ x, x ∉ K →
      f x = 0 ∧ (∀ i, g i x = 0) ∧
        (∀ i k, h i k x = 0) ∧
        (∀ i k l, j i k l x = 0) ∧
        ∀ i k l m, q i k l m x = 0)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (g i) (b i))
    (hsecond : ∀ i k,
      HasWeakLineDerivAt volume (g i) (h i k) (b k))
    (hthird : ∀ i k l,
      HasWeakLineDerivAt volume (h i k) (j i k l) (b l))
    (hfourth : ∀ i k l m,
      HasWeakLineDerivAt volume (j i k l) (q i k l m) (b m)) :
    MemSobolev 4 2 (complexDistribution hf) := by
  have hfirstDist (i : Fin 2) :
      ∂_{b i} (complexDistribution hf) = complexDistribution (hg i) :=
    lineDeriv_complexDistribution hf (hg i) hK
      (hz.mono fun x hx hxK ↦ ⟨(hx hxK).1, (hx hxK).2.1 i⟩)
      (hfirst i)
  have hsecondDist (i k : Fin 2) :
      ∂_{b k} (complexDistribution (hg i)) =
        complexDistribution (hh i k) :=
    lineDeriv_complexDistribution (hg i) (hh i k) hK
      (hz.mono fun x hx hxK ↦
        ⟨(hx hxK).2.1 i, (hx hxK).2.2.1 i k⟩)
      (hsecond i k)
  have hthirdDist (i k l : Fin 2) :
      ∂_{b l} (complexDistribution (hh i k)) =
        complexDistribution (hj i k l) :=
    lineDeriv_complexDistribution (hh i k) (hj i k l) hK
      (hz.mono fun x hx hxK ↦
        ⟨(hx hxK).2.2.1 i k, (hx hxK).2.2.2.1 i k l⟩)
      (hthird i k l)
  have hfourthDist (i k l m : Fin 2) :
      ∂_{b m} (complexDistribution (hj i k l)) =
        complexDistribution (hq i k l m) :=
    lineDeriv_complexDistribution (hj i k l) (hq i k l m) hK
      (hz.mono fun x hx hxK ↦
        ⟨(hx hxK).2.2.2.1 i k l, (hx hxK).2.2.2.2 i k l m⟩)
      (hfourth i k l m)
  apply memSobolev_four_of_second_fourth hf
    (fun i ↦ hh i i) (fun i k ↦ hq i i k k)
  · rw [TemperedDistribution.laplacian_eq_sum b]
    apply Finset.sum_congr rfl
    intro i _
    rw [hfirstDist i, hsecondDist i i]
  · intro i
    rw [TemperedDistribution.laplacian_eq_sum b]
    apply Finset.sum_congr rfl
    intro k _
    rw [hthirdDist i i k, hfourthDist i i k k]

/-- The scalar slot of a compact weak fourth jet has a genuine global `C²`
representative equal to it almost everywhere. -/
theorem exists_contDiff_two_ae_of_compact_weak_jet
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g : Fin 2 → E → ℝ}
    {h : Fin 2 → Fin 2 → E → ℝ}
    {j : Fin 2 → Fin 2 → Fin 2 → E → ℝ}
    {q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E → ℝ}
    {K : Set E}
    (hf : MemLp f 2 (volume : Measure E))
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hh : ∀ i k, MemLp (h i k) 2 volume)
    (hj : ∀ i k l, MemLp (j i k l) 2 volume)
    (hq : ∀ i k l m, MemLp (q i k l m) 2 volume)
    (hK : IsCompact K)
    (hz : ∀ᵐ x, x ∉ K →
      f x = 0 ∧ (∀ i, g i x = 0) ∧
        (∀ i k, h i k x = 0) ∧
        (∀ i k l, j i k l x = 0) ∧
        ∀ i k l m, q i k l m x = 0)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (g i) (b i))
    (hsecond : ∀ i k,
      HasWeakLineDerivAt volume (g i) (h i k) (b k))
    (hthird : ∀ i k l,
      HasWeakLineDerivAt volume (h i k) (j i k l) (b l))
    (hfourth : ∀ i k l m,
      HasWeakLineDerivAt volume (j i k l) (q i k l m) (b m)) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ f =ᵐ[volume] u := by
  have h4 := memSobolev_four_of_compact_weak_jet b hf hg hh hj hq hK hz
    hfirst hsecond hthird hfourth
  apply SobolevSmoothRepresentative.exists_contDiff_ae 2
    (by simpa using Module.finrank_eq_card_basis b.toBasis) hf
  convert h4 using 1 <;> norm_num

end SteklovLean.WeakJetSobolevH4

section AxiomCheck

/-- info: 'SteklovLean.WeakJetSobolevH4.memSobolev_four_of_compact_weak_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetSobolevH4.memSobolev_four_of_compact_weak_jet

/-- info: 'SteklovLean.WeakJetSobolevH4.exists_contDiff_two_ae_of_compact_weak_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetSobolevH4.exists_contDiff_two_ae_of_compact_weak_jet

end AxiomCheck
