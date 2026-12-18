module

public import SteklovLean.FiniteCircleSobolevSynthesis
public import SteklovLean.BoundaryWeakParameter

@[expose] public section

/-!
# The full circle H¹ space is the actual weak derivative graph

Every order-one field has a genuine weak L² derivative and the exact Dirichlet
norm. Conversely any real L² field with a weak L² derivative gives a unique
element of the original full H¹ carrier. No smoothness of the field is assumed.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ComplexConjugate

namespace SteklovLean.BoundaryH1WeakGraph

open BoundaryCircle BoundaryRealL2 CircleFourierL2
open BoundaryCircle.ActualBoundarySobolevScale BoundaryCircle.IntrinsicH1
open BoundaryCircle.IntrinsicHsFractional FiniteCircleSobolevSynthesis
open BoundaryWeakAngularDerivative

/-- The physical one-circle synthesis has the original Fourier coefficients. -/
theorem synthesis_coeff {s : ℝ} (hs : 0 ≤ s)
    (f : ConjugateSymmetricFiniteHs Unit s) (n : ℤ) :
    fourierCoeff (complexify (circleSynthesis hs f)) n = f.1 ((), n) := by
  rw [circleSynthesis_eq_realField]
  exact fourierCoeff_realField hs f ((), n)

private theorem real_ext {F G : CircleL2}
    (h : ∀ n : ℤ, fourierCoeff (complexify F) n = fourierCoeff (complexify G) n) : F = G := by
  have he : complexify F = complexify G := by
    apply circleFourierEquiv.injective
    ext n
    simp only [circleFourierEquiv_apply]
    exact h n
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← norm_complexify, map_sub, he, sub_self, norm_zero]

private theorem synthesis_one_emb (f : ConjugateSymmetricFiniteHs Unit 1) :
    circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f = emb f () := rfl

/-- The actual real L² angular derivative of the original order-one data. -/
def derivative (f : ConjugateSymmetricFiniteHs Unit 1) : CircleL2 := boundaryAngularDeriv f ()

/-- This derivative has the true angular derivative coefficients. -/
theorem derivative_coeff (f : ConjugateSymmetricFiniteHs Unit 1) (n : ℤ) :
    fourierCoeff (complexify (derivative f)) n = Complex.I * (n : ℂ) * f.1 ((), n) := by
  have h := boundaryAngularDeriv_deriv_relation f () n
  rw [← synthesis_one_emb, synthesis_coeff] at h
  exact h

/-- Integration by parts holds for every periodic C¹ test, for every H¹ field. -/
theorem derivative_weak (f : ConjugateSymmetricFiniteHs Unit 1) :
    HasWeakAngularDeriv (complexify (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f))
      (complexify (derivative f)) := by
  apply hasWeakAngularDeriv_of_coeff
  intro n
  rw [derivative_coeff, synthesis_coeff]

/-- The complete H¹ norm is exactly the physical circle Dirichlet energy. -/
theorem norm_sq (f : ConjugateSymmetricFiniteHs Unit 1) :
    ‖f‖ ^ 2 = ‖circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f‖ ^ 2 + ‖derivative f‖ ^ 2 := by
  have h := carrier_norm_sq_eq_dirichlet f
  simpa only [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique, synthesis_one_emb, derivative] using h

/-- The genuine weak derivative is unique among all real L² fields. -/
theorem weak_derivative_unique {F G H : CircleL2}
    (hG : HasWeakAngularDeriv (complexify F) (complexify G))
    (hH : HasWeakAngularDeriv (complexify F) (complexify H)) : G = H := by
  apply real_ext
  intro n
  rw [coeff_of_hasWeakAngularDeriv hG, coeff_of_hasWeakAngularDeriv hH]

/-- A genuine real L² weak derivative reconstructs a unique full H¹ element,
with exactly the supplied value and derivative fields. -/
theorem exists_unique_of_weak (F G : CircleL2)
    (h : HasWeakAngularDeriv (complexify F) (complexify G)) :
    ∃! f : ConjugateSymmetricFiniteHs Unit 1,
      circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f = F ∧ derivative f = G := by
  have hsum : Summable fun n : ℤ ↦
      (1 + (n : ℝ) ^ 2) ^ (1 : ℝ) * ‖fourierCoeff (complexify F) n‖ ^ 2 := by
    simpa only [Real.rpow_one] using
      summable_weighted_of_deriv (complexify F) (complexify G)
        (fun n ↦ coeff_of_hasWeakAngularDeriv h n)
  let V : FiniteHs Unit 1 :=
    (memLp_of_summable_weight (fun p : Unit × ℤ ↦ fourierCoeff (complexify F) p.2)
      ((Equiv.uniqueProd ℤ Unit).summable_iff.mpr hsum)).toLp _
  have hV (p : Unit × ℤ) : V p = fourierCoeff (complexify F) p.2 :=
    finiteHs_ae_eq_pointwise_functions (MemLp.coeFn_toLp _) p
  have hc (n : ℤ) : fourierCoeff (complexify F) (-n) = conj (fourierCoeff (complexify F) n) := by
    have hh := ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) F
    have he : (complexify F : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure] fun θ ↦ (F θ : ℂ) := hh
    rw [fourierCoeff_congr_ae he]
    exact fourierCoeff_neg_eq_conj_of_real _ n
  let f : ConjugateSymmetricFiniteHs Unit 1 := ⟨V, by intro p; rw [hV, hV]; exact hc p.2⟩
  have hf : circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f = F := by
    apply real_ext
    intro n
    rw [synthesis_coeff]
    exact hV ((), n)
  have hd : derivative f = G := by
    apply weak_derivative_unique (F := F)
    · rw [← hf]
      exact derivative_weak f
    · exact h
  refine ⟨f, ⟨hf, hd⟩, ?_⟩
  intro g hg
  exact circleSynthesis_injective (by norm_num : (0 : ℝ) ≤ 1) (hg.1.trans hf.symm)

/-- The actual L² fields in the full H¹ range are precisely those with a
weak L² angular derivative. This covers every field, not only smooth ones. -/
theorem mem_range_iff_weak (F : CircleL2) :
    F ∈ Set.range (circleSynthesis (by norm_num : (0 : ℝ) ≤ 1)) ↔
      ∃ G : CircleL2, HasWeakAngularDeriv (complexify F) (complexify G) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨derivative f, derivative_weak f⟩
  · rintro ⟨G, hG⟩
    obtain ⟨f, hf, _⟩ := exists_unique_of_weak F G hG
    exact ⟨f, hf.1⟩

/-- The same weak derivative is valid in the actual line parameter, including
its inverse scale factor and local L² control. -/
theorem derivative_weakLine (f : ConjugateSymmetricFiniteHs Unit 1)
    {scale : ℝ} (hs : 0 < scale) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (fun t ↦ circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f
        (BoundaryInverseParameter.angleParameter scale t))
      (fun t ↦ scale⁻¹ * derivative f (BoundaryInverseParameter.angleParameter scale t)) 1
      (Ioo (-scale * Real.pi) (scale * Real.pi)) :=
  BoundaryWeakParameter.weakLine_locallyL2_of_weakAngular (derivative_weak f) hs

end SteklovLean.BoundaryH1WeakGraph

/-- info: 'SteklovLean.BoundaryH1WeakGraph.synthesis_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH1WeakGraph.synthesis_coeff

/-- info: 'SteklovLean.BoundaryH1WeakGraph.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH1WeakGraph.derivative

/-- info: 'SteklovLean.BoundaryH1WeakGraph.derivative_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH1WeakGraph.derivative_coeff

/-- info: 'SteklovLean.BoundaryH1WeakGraph.derivative_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH1WeakGraph.derivative_weak

/-- info: 'SteklovLean.BoundaryH1WeakGraph.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH1WeakGraph.norm_sq

/-- info: 'SteklovLean.BoundaryH1WeakGraph.weak_derivative_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH1WeakGraph.weak_derivative_unique

/-- info: 'SteklovLean.BoundaryH1WeakGraph.exists_unique_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH1WeakGraph.exists_unique_of_weak

/-- info: 'SteklovLean.BoundaryH1WeakGraph.mem_range_iff_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH1WeakGraph.mem_range_iff_weak

/-- info: 'SteklovLean.BoundaryH1WeakGraph.derivative_weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH1WeakGraph.derivative_weakLine
