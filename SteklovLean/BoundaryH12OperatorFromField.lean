module

public import SteklovLean.BoundaryH12Energy

@[expose] public section

/-!
# Installing a bounded H¹/² operator from its proved real field

The output is assembled in the existing conjugate-symmetric Fourier carrier.
Almost-everywhere linearity of the actual L² reading gives linearity in B12;
the proved Fourier bound gives continuity and exact L² synthesis.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal Topology ComplexConjugate

namespace SteklovLean.BoundaryH12OperatorFromField

open BoundaryCircle BoundaryRealL2 CircleFourierL2 BoundaryCircle.Gagliardo
open BoundaryCircle.ActualBoundarySobolevScale BoundaryCircle.IntrinsicHsFractional

private theorem coeff_add (g h : BoundaryLp) (n : ℤ) :
    fourierCoeff (g + h) n = fourierCoeff g n + fourierCoeff h n := by
  rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_add g h)) n]
  exact congrFun (fourierCoeff.add ((Lp.memLp g).integrable (by norm_num))
    ((Lp.memLp h).integrable (by norm_num))) n

private theorem coeff_smul (r : ℝ) (g : BoundaryLp) (n : ℤ) :
    fourierCoeff (r • g) n = r • fourierCoeff g n := by
  rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul r g)) n]
  change fourierCoeff (fun x ↦ r • g x) n = _
  simp only [Complex.real_smul]
  exact fourierCoeff.const_mul (g : AddCircle boundaryPeriod → ℂ) (r : ℂ) n

set_option maxHeartbeats 800000 in
/-- A real field with proved regularity, almost-everywhere linearity and
a uniform Fourier norm bound yields an operator on the original B12 carrier,
with the same norm bound and the literal L² reading. -/
theorem exists_operator (R : B12 Unit → AddCircle (2 * Real.pi) → ℝ)
    (hLp : ∀ f, MemLp (R f) 2 CircleMeasure)
    (hreg : ∀ f, Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
      ‖fourierCoeff (fun θ ↦ (R f θ : ℂ)) n‖ ^ 2)
    (hadd : ∀ f g, R (f + g) =ᵐ[CircleMeasure] fun θ ↦ R f θ + R g θ)
    (hsmul : ∀ (r : ℝ) f, R (r • f) =ᵐ[CircleMeasure] fun θ ↦ r • R f θ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f, (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
      ‖fourierCoeff (fun θ ↦ (R f θ : ℂ)) n‖ ^ 2) ≤ C * ‖f‖ ^ 2) :
    ∃ T : B12 Unit →L[ℝ] B12 Unit, ∀ f,
      ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
      (i12 (T f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] R f := by
  let G : B12 Unit → CircleL2 := fun f ↦ (hLp f).toLp (R f)
  let H : B12 Unit → BoundaryLp := fun f ↦ complexify (G f)
  have hG (f) : (G f : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] R f := (hLp f).coeFn_toLp
  have hH (f) : (H f : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure] fun θ ↦ (R f θ : ℂ) :=
    (ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) (G f)).trans
      ((hG f).fun_comp ((↑) : ℝ → ℂ))
  have hHa (f g) : H (f + g) = H f + H g := by
    apply Lp.ext
    filter_upwards [hH (f + g), hH f, hH g, Lp.coeFn_add (H f) (H g), hadd f g]
      with θ hfg hf hg hp ha
    simp only [Pi.add_apply] at hp
    rw [hfg, hp, hf, hg, ha, Complex.ofReal_add]
  have hHs (r : ℝ) (f) : H (r • f) = r • H f := by
    apply Lp.ext
    filter_upwards [hH (r • f), hH f, Lp.coeFn_smul r (H f), hsmul r f]
      with θ hrf hf hp hs
    simp only [Pi.smul_apply] at hp
    rw [hrf, hp, hf, hs]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  have hcoeff (f) (n : ℤ) : fourierCoeff (H f) n = fourierCoeff (fun θ ↦ (R f θ : ℂ)) n :=
    congrFun (fourierCoeff_congr_ae (hH f)) n
  have hsum (f) : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff (H f) n‖ ^ 2 := by
    simpa only [hcoeff] using hreg f
  let W : B12 Unit → FiniteHs Unit (1 / 2) := fun f ↦
    (memLp_of_summable_weight (fun p : Unit × ℤ ↦ fourierCoeff (H f) p.2)
      ((Equiv.uniqueProd ℤ Unit).summable_iff.mpr (hsum f))).toLp
        (fun p : Unit × ℤ ↦ fourierCoeff (H f) p.2)
  have hW (f) (p : Unit × ℤ) : W f p = fourierCoeff (H f) p.2 :=
    finiteHs_ae_eq_pointwise_functions (MemLp.coeFn_toLp _) p
  let V : B12 Unit → B12 Unit := fun f ↦ ⟨W f, by
    intro p
    rw [hW, hW, hcoeff, hcoeff]
    exact fourierCoeff_neg_eq_conj_of_real _ p.2⟩
  have hV (f) (p : Unit × ℤ) : (V f).1 p = fourierCoeff (H f) p.2 := hW f p
  have hnorm (f) : ‖V f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
    have he : ‖V f‖ ^ 2 = ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff (H f) n‖ ^ 2 := by
      change ‖W f‖ ^ 2 = _
      rw [norm_sq_finiteHs_eq_tsum]
      simp_rw [hW]
      exact (Equiv.uniqueProd ℤ Unit).tsum_eq (fun n : ℤ ↦
        (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff (H f) n‖ ^ 2)
    rw [he]
    simpa only [hcoeff] using hbound f
  let Vlin : B12 Unit →ₗ[ℝ] B12 Unit := {
    toFun := V
    map_add' := by
      intro f g
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [] with p
      change W (f + g) p = (W f + W g) p
      rw [hW, finiteHs_ae_eq_pointwise_functions (Lp.coeFn_add _ _) p]
      simp only [Pi.add_apply, hW, hHa, coeff_add]
    map_smul' := by
      intro r f
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [] with p
      change W (r • f) p = (r • W f) p
      rw [hW, finiteHs_ae_eq_pointwise_functions (Lp.coeFn_smul r _) p]
      simp only [Pi.smul_apply, hW, hHs, coeff_smul] }
  let T : B12 Unit →L[ℝ] B12 Unit := Vlin.mkContinuous (Real.sqrt C) (fun f ↦ by
    have Hn : ‖V f‖ ^ 2 ≤ (Real.sqrt C * ‖f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC]
      exact hnorm f
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg f))).mp Hn)
  have hsource (f : B12 Unit) (n : ℤ) : fourierCoeff (complexify (i12 f ())) n = f.1 ((), n) := by
    rw [i12_apply_synthesis]
    exact fourierCoeff_realField _ f ((), n)
  refine ⟨T, fun f ↦ ⟨hnorm f, ?_⟩⟩
  have he : complexify (i12 (V f) ()) = H f := by
    apply circleFourierEquiv.injective
    ext n
    simp only [circleFourierEquiv_apply, hsource, hV]
  have hi : (complexify (i12 (V f) ()) : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure]
      fun θ ↦ ((i12 (V f) () : AddCircle (2 * Real.pi) → ℝ) θ : ℂ) :=
    ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) (i12 (V f) ())
  rw [he] at hi
  change (i12 (V f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] R f
  filter_upwards [hi, hH f] with θ hθ hR
  exact Complex.ofReal_injective (hθ.symm.trans hR)

end SteklovLean.BoundaryH12OperatorFromField

section AxiomCheck

/-- info: 'SteklovLean.BoundaryH12OperatorFromField.exists_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH12OperatorFromField.exists_operator

end AxiomCheck
