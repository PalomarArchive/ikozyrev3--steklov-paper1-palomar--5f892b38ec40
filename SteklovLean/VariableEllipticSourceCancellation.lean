module

public import SteklovLean.VariableEllipticWeakDivergence

@[expose] public section

/-!
# Exact cancellation of two local divergence-form sources

The cutoff principal part and its compact Poisson correction are constructed
by different pieces of the formalization.  In a common coordinate chart they
satisfy divergence-form equations with opposite sources.  This file records
the purely analytic assembly step, including the integrability witnesses
needed by the later weak-harmonic regularity theorem.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff BigOperators ENNReal Topology

namespace SteklovLean.VariableEllipticSourceCancellation

open VariableEllipticWeakDivergence WeakDeriv EuclideanClosable

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A local divergence-form equation, with all pairings known to be
integrable.  The convention is
`∫ A G · dφ = ∫ source * φ`. -/
def EquationOn (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (source : E → ℝ) (U : Set E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ U →
    Integrable (fun x ↦ ∑ i, flux a G i x * fderiv ℝ φ x (w i)) μ ∧
    Integrable (fun x ↦ source x * φ x) μ ∧
    (∫ x, ∑ i, flux a G i x * fderiv ℝ φ x (w i) ∂μ) =
      ∫ x, source x * φ x ∂μ

/-- A global equation can be restricted to a smaller test domain without
changing any integrand. -/
theorem EquationOn.mono {w : Fin 2 → E} {a : Fin 2 → Fin 2 → E → ℝ}
    {G : Fin 2 → E → ℝ} {source : E → ℝ} {U V : Set E}
    (h : EquationOn (μ := μ) w a G source U) (hVU : V ⊆ U) :
    EquationOn (μ := μ) w a G source V := by
  intro φ hφ hφc hφV
  exact h φ hφ hφc (hφV.trans hVU)

/-- Inside a local equation, the source may be replaced by a pointwise equal
source on the test domain.  Outside that domain every admitted test vanishes,
so both source pairings are literally the same almost everywhere. -/
theorem EquationOn.congr_source_on
    {w : Fin 2 → E} {a : Fin 2 → Fin 2 → E → ℝ}
    {G : Fin 2 → E → ℝ} {source target : E → ℝ} {U : Set E}
    (h : EquationOn (μ := μ) w a G source U)
    (heq : ∀ x ∈ U, source x = target x) :
    EquationOn (μ := μ) w a G target U := by
  intro φ hφ hφc hφU
  obtain ⟨hleft, hsource, hidentity⟩ := h φ hφ hφc hφU
  have hpair : (fun x ↦ source x * φ x) = (fun x ↦ target x * φ x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [heq x (hφU hx)]
    · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hφx, mul_zero]
  refine ⟨hleft, ?_, ?_⟩
  · simpa only [← hpair] using hsource
  · simpa only [← hpair] using hidentity

/-- The product-rule divergence theorem supplies an `EquationOn` package
for the whole space.  This adapter makes explicit the `L² × L²`
integrability that the source-cancellation step consumes. -/
theorem equationOn_of_weak_jet
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hH : ∀ j i, MemLp (H j i) 2 μ)
    (hweak : ∀ j i, HasWeakLineDerivAt μ (G j) (H j i) (w i)) :
    EquationOn (μ := μ) w a G (source w a G H) Set.univ := by
  intro φ hφ hφc _hφU
  have hflux (i : Fin 2) : MemLp (flux a G i) 2 μ :=
    flux_memLp a G hac has hG i
  have hder (i : Fin 2) :
      MemLp (fun x ↦ fderiv ℝ φ x (w i)) 2 μ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (w i))
  have hterm (i : Fin 2) : Integrable
      (fun x ↦ flux a G i x * fderiv ℝ φ x (w i)) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) (hflux i) (hder i)
  have hleft : Integrable
      (fun x ↦ ∑ i, flux a G i x * fderiv ℝ φ x (w i)) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hterm i)
  have hsource : MemLp (source w a G H) 2 μ :=
    source_memLp w a G H hac has hG hH
  have hφLp : MemLp φ 2 μ :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hright : Integrable (fun x ↦ source w a G H x * φ x) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) hsource hφLp
  refine ⟨hleft, hright, ?_⟩
  have heq := equation_contDiff_one w a G H hac has hG hH hweak φ hφ hφc
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hterm i)]
  calc
    (∑ i, ∫ x, flux a G i x * fderiv ℝ φ x (w i) ∂μ) =
        ∑ i, ∫ x, fderiv ℝ φ x (w i) * flux a G i x ∂μ := by
          apply Finset.sum_congr rfl
          intro i _
          apply integral_congr_ae
          exact Eventually.of_forall fun x ↦ mul_comm _ _
    _ = ∫ x, φ x * source w a G H x ∂μ := heq
    _ = ∫ x, source w a G H x * φ x ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ mul_comm _ _

/-- A divergence identity already known for compact `C²` tests extends to
compact `C¹` tests when its flux rows and source lie in `L²`.  This version
does not require exposing weak derivatives that generated the equation. -/
theorem equationOn_of_contDiff_two
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (source : E → ℝ) (U : Set E)
    (hU : IsOpen U)
    (hflux : ∀ i, MemLp (flux a G i) 2 μ)
    (hsource : MemLp source 2 μ)
    (heq : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ x, ∑ i, flux a G i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, source x * φ x ∂μ) :
    EquationOn (μ := μ) w a G source U := by
  intro φ hφ hφc hφU
  have hder (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ φ x (w i)) 2 μ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (w i))
  have hterm (i : Fin 2) : Integrable
      (fun x ↦ flux a G i x * fderiv ℝ φ x (w i)) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) (hflux i) (hder i)
  have hleft : Integrable
      (fun x ↦ ∑ i, flux a G i x * fderiv ℝ φ x (w i)) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hterm i)
  have hφLp : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hright : Integrable (fun x ↦ source x * φ x) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) hsource hφLp
  refine ⟨hleft, hright, ?_⟩
  obtain ⟨K, hK, hKU, _hφK, s, hs, hval, hfirst⟩ :=
    WeakC1TestApprox.exists_approx μ hφ hφc hU hφU
  have hsc (n : ℕ) : HasCompactSupport (s n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs n).2
  have hsLp (n : ℕ) : MemLp (s n) 2 μ :=
    (hs n).1.continuous.memLp_of_hasCompactSupport (hsc n)
  have hdLp (n : ℕ) (i : Fin 2) :
      MemLp (fun x ↦ fderiv ℝ (s n) x (w i)) 2 μ :=
    (contDiff_fderiv_apply (hs n).1 (w i)).continuous.memLp_of_hasCompactSupport
      ((hsc n).fderiv_apply (𝕜 := ℝ) (w i))
  have htoReal {q : ℕ → E → ℝ}
      (hq : Tendsto (fun n ↦ eLpNorm (q n) 2 μ) atTop (𝓝 0)) :
      Tendsto (fun n ↦ (eLpNorm (q n) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hq
  have hleftTerm (i : Fin 2) : Tendsto
      (fun n ↦ ∫ x, fderiv ℝ (s n) x (w i) * flux a G i x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ φ x (w i) * flux a G i x ∂μ)) :=
    HalfSpaceGreenDensityTransfer.integral_mul_tendsto
      (hflux i) (fun n ↦ hdLp n i) (hder i) (htoReal (hfirst (w i)))
  have hleftSum := tendsto_finsetSum Finset.univ fun i _ ↦ hleftTerm i
  have hrightLim : Tendsto
      (fun n ↦ ∫ x, s n x * source x ∂μ) atTop
      (𝓝 (∫ x, φ x * source x ∂μ)) :=
    HalfSpaceGreenDensityTransfer.integral_mul_tendsto
      hsource hsLp hφLp (htoReal hval)
  have heqSum (n : ℕ) :
      (∑ i, ∫ x, fderiv ℝ (s n) x (w i) * flux a G i x ∂μ) =
        ∫ x, s n x * source x ∂μ := by
    calc
      _ = ∑ i, ∫ x, flux a G i x * fderiv ℝ (s n) x (w i) ∂μ := by
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ mul_comm _ _
      _ = ∫ x, ∑ i, flux a G i x * fderiv ℝ (s n) x (w i) ∂μ := by
        exact (integral_finsetSum Finset.univ (fun i _ ↦
          MemLp.integrable_mul (p := 2) (q := 2) (hflux i) (hdLp n i))).symm
      _ = ∫ x, source x * s n x ∂μ :=
        heq (s n) ((hs n).1.of_le (by norm_num)) (hsc n) ((hs n).2.trans hKU)
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ mul_comm _ _
  have hlimit := tendsto_nhds_unique hleftSum
    (hrightLim.congr (fun n ↦ (heqSum n).symm))
  calc
    (∫ x, ∑ i, flux a G i x * fderiv ℝ φ x (w i) ∂μ) =
        ∑ i, ∫ x, fderiv ℝ φ x (w i) * flux a G i x ∂μ := by
          rw [integral_finsetSum Finset.univ (fun i _ ↦ hterm i)]
          apply Finset.sum_congr rfl
          intro i _
          apply integral_congr_ae
          exact Eventually.of_forall fun x ↦ mul_comm _ _
    _ = ∫ x, φ x * source x ∂μ := hlimit
    _ = ∫ x, source x * φ x ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ mul_comm _ _

/-- Classical first coordinate derivatives of a scalar along the selected
two coordinate directions. -/
def classicalFirst (w : Fin 2 → E) (p : E → ℝ) (j : Fin 2) (x : E) : ℝ :=
  fderiv ℝ p x (w j)

/-- Classical second coordinate derivatives, ordered compatibly with the
weak-jet convention used by `VariableEllipticWeakDivergence`. -/
def classicalSecond (w : Fin 2 → E) (p : E → ℝ)
    (j i : Fin 2) (x : E) : ℝ :=
  fderiv ℝ (classicalFirst w p j) x (w i)

/-- For a classical scalar, the source convention used by the weak equation
is exactly minus the ordinary divergence of its matrix flux. -/
theorem source_classical_eq_neg_divergence
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ) (p : E → ℝ)
    (x : E) (ha : ∀ i j, ContDiffAt ℝ 1 (a i j) x)
    (hp : ContDiffAt ℝ 2 p x) :
    source w a (classicalFirst w p) (classicalSecond w p) x =
      -∑ i, fderiv ℝ (flux a (classicalFirst w p) i) x (w i) := by
  have hA (i j : Fin 2) : DifferentiableAt ℝ (a i j) x :=
    (ha i j).differentiableAt one_ne_zero
  have hG (j : Fin 2) : DifferentiableAt ℝ (classicalFirst w p j) x := by
    exact (hp.fderiv_right (by norm_num)).differentiableAt one_ne_zero
      |>.clm_apply (differentiableAt_const (c := w j))
  have hrow (i : Fin 2) :
      fderiv ℝ (flux a (classicalFirst w p) i) x (w i) =
        ∑ j, (a i j x * classicalSecond w p j i x +
          classicalFirst w p j x * fderiv ℝ (a i j) x (w i)) := by
    unfold flux
    have hs := fderiv_fun_sum (u := Finset.univ)
      (fun j _ ↦ (hA i j).mul (hG j))
    dsimp only [Pi.mul_apply] at hs
    rw [hs]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_mul (hA i j) (hG j)]
    simp only [add_apply, smul_apply, smul_eq_mul, classicalSecond]
  unfold source
  simp_rw [hrow]

/-- A compactly supported `C²` scalar supplies the full local equation for
its classical matrix flux, against compact `C¹` tests. -/
theorem equationOn_classical
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ) (p : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hp : ContDiff ℝ 2 p) (hpc : HasCompactSupport p) :
    EquationOn (μ := μ) w a (classicalFirst w p)
      (source w a (classicalFirst w p) (classicalSecond w p)) Set.univ := by
  have hfirstDiff (j : Fin 2) : ContDiff ℝ 1 (classicalFirst w p j) := by
    exact (hp.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hfirstLp (j : Fin 2) : MemLp (classicalFirst w p j) 2 μ :=
    (hfirstDiff j).continuous.memLp_of_hasCompactSupport
      (hpc.fderiv_apply (𝕜 := ℝ) (w j))
  have hsecondCont (j i : Fin 2) : Continuous (classicalSecond w p j i) := by
    exact ((hfirstDiff j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsecondLp (j i : Fin 2) : MemLp (classicalSecond w p j i) 2 μ :=
    (hsecondCont j i).memLp_of_hasCompactSupport
      ((hpc.fderiv_apply (𝕜 := ℝ) (w j)).fderiv_apply (𝕜 := ℝ) (w i))
  have hweak (j i : Fin 2) : HasWeakLineDerivAt μ
      (classicalFirst w p j) (classicalSecond w p j i) (w i) := by
    change HasWeakLineDerivAt μ (classicalFirst w p j)
      (fun x ↦ fderiv ℝ (classicalFirst w p j) x (w i)) (w i)
    exact hasWeakLineDerivAt_of_differentiable (μ := μ) (w i)
      (hfirstDiff j).differentiable_one (hfirstDiff j).continuous
      (hsecondCont j i)
  exact equationOn_of_weak_jet w a (classicalFirst w p)
    (classicalSecond w p) hac has hfirstLp hsecondLp hweak

/-- Matrix flux is pointwise additive in its gradient slot. -/
theorem flux_add (a : Fin 2 → Fin 2 → E → ℝ)
    (G P : Fin 2 → E → ℝ) (i : Fin 2) (x : E) :
    flux a (G + P) i x = flux a G i x + flux a P i x := by
  simp only [flux, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Opposite local sources cancel exactly after adding their gradient
fields.  No regularity is hidden here: both input equations carry the
integrability of their actual flux and source pairings. -/
theorem equation_add_cancel
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    (G P : Fin 2 → E → ℝ) (source : E → ℝ) (U : Set E)
    (hG : EquationOn (μ := μ) w a G source U)
    (hP : EquationOn (μ := μ) w a P (-source) U) :
    EquationOn (μ := μ) w a (G + P) 0 U := by
  intro φ hφ hφc hφU
  obtain ⟨hGi, hsi, hGeq⟩ := hG φ hφ hφc hφU
  obtain ⟨hPi, hnsi, hPeq⟩ := hP φ hφ hφc hφU
  let LG : E → ℝ := fun x ↦
    ∑ i, flux a G i x * fderiv ℝ φ x (w i)
  let LP : E → ℝ := fun x ↦
    ∑ i, flux a P i x * fderiv ℝ φ x (w i)
  let Lsum : E → ℝ := fun x ↦
    ∑ i, flux a (G + P) i x * fderiv ℝ φ x (w i)
  have hpoint (x : E) : Lsum x = LG x + LP x := by
    simp only [Lsum, LG, LP, flux_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hLsum : Integrable Lsum μ :=
    (hGi.add hPi).congr (Eventually.of_forall fun x ↦ (hpoint x).symm)
  refine ⟨?_, by simp, ?_⟩
  · simpa only [Lsum] using hLsum
  · have hneg : (fun x ↦ (-source) x * φ x) = fun x ↦ -(source x * φ x) := by
      funext x
      simp
    have hPeq' : (∫ x, LP x ∂μ) = -∫ x, source x * φ x ∂μ := by
      rw [show (∫ x, LP x ∂μ) = ∫ x, (-source) x * φ x ∂μ by
        simpa only [LP] using hPeq]
      rw [hneg, integral_neg]
    calc
      (∫ x, ∑ i, flux a (G + P) i x * fderiv ℝ φ x (w i) ∂μ) =
          ∫ x, LG x + LP x ∂μ := by
            apply integral_congr_ae
            exact Eventually.of_forall hpoint
      _ = (∫ x, LG x ∂μ) + ∫ x, LP x ∂μ := integral_add hGi hPi
      _ = 0 := by rw [show (∫ x, LG x ∂μ) = ∫ x, source x * φ x ∂μ by
          simpa only [LG] using hGeq, hPeq']; ring
      _ = ∫ _x, (0 : E → ℝ) _x * φ _x ∂μ := by simp

end SteklovLean.VariableEllipticSourceCancellation

section AxiomCheck

/-- info: 'SteklovLean.VariableEllipticSourceCancellation.equation_add_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSourceCancellation.equation_add_cancel

end AxiomCheck
