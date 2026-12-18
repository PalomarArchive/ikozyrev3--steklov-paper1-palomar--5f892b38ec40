module

public import SteklovLean.VariableEllipticCutoffSource
public import SteklovLean.VariableEllipticFluxSecondDerivative

@[expose] public section

/-!
# Second weak derivative of a cutoff elliptic source

After localizing a divergence equation, its source is a product of the old
source with the cutoff minus cutoff derivatives times the old flux.  This
file differentiates the resulting first source derivative once more.  The
formula uses a third weak jet of the unknown and a second weak derivative of
the old source, but no fourth derivative of the unknown.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff BigOperators

namespace SteklovLean.VariableEllipticCutoffSecondDerivative

open WeakDeriv EuclideanClosable VariableEllipticWeakDivergence
open VariableEllipticCutoffSource
open VariableEllipticFluxSecondDerivative

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem multiplier_memLp {q ψ : E → ℝ}
    (hq : MemLp q 2 μ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    MemLp (fun x ↦ ψ x * q x) 2 μ :=
  ChartLocalH2.memLp_mul_continuous_compact_of_finite
    hq hψ.continuous hψc

/-- One summand subtracted in the first derivative of the cutoff source. -/
def fluxTerm (χ : E → ℝ) (m : E)
    (a : Fin 2 → Fin 2 → E → ℝ) (G Hm : Fin 2 → E → ℝ)
    (wi : E) (i : Fin 2) (x : E) : ℝ :=
  fderiv ℝ χ x wi * fluxDirectionalDerivative m a G Hm i x +
    flux a G i x * fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x m

/-- The derivative in direction `n` of one cutoff-flux summand. -/
def fluxTermDerivative (χ : E → ℝ) (m n : E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hm Hn Jmn : Fin 2 → E → ℝ)
    (wi : E) (i : Fin 2) (x : E) : ℝ :=
  (fderiv ℝ χ x wi *
      fluxSecondDirectionalDerivative m n a G Hm Hn Jmn i x +
    fluxDirectionalDerivative m a G Hm i x *
      fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x n) +
  (fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x m *
      fluxDirectionalDerivative n a G Hn i x +
    flux a G i x *
      fderiv ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ χ z wi) y m) x n)

/-- The complete second weak derivative of the localized source. -/
def secondDerivative (χ r Rk Rl Skl : E → ℝ)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hm Hn Jmn : Fin 2 → E → ℝ)
    (w : Fin 2 → E) (k l : Fin 2) (x : E) : ℝ :=
  ((χ x * Skl x + Rk x * fderiv ℝ χ x (w l)) +
      (fderiv ℝ χ x (w k) * Rl x +
        r x * fderiv ℝ (fun y ↦ fderiv ℝ χ y (w k)) x (w l))) -
    ∑ i : Fin 2,
      fluxTermDerivative χ (w k) (w l) a G Hm Hn Jmn (w i) i x

private theorem fluxTerm_memLp
    (χ : E → ℝ) (m wi : E)
    (a : Fin 2 → Fin 2 → E → ℝ) (G Hm : Fin 2 → E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hHm : ∀ j, MemLp (Hm j) 2 μ) (i : Fin 2) :
    MemLp (fluxTerm χ m a G Hm wi i) 2 μ := by
  have hflux := flux_memLp a G hac has hG i
  have hfluxD := fluxDirectionalDerivative_memLp m a G Hm
    hac has hG hHm i
  have hdi : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ χ x wi) :=
    contDiff_fderiv_apply hχ wi
  have hdic : HasCompactSupport (fun x ↦ fderiv ℝ χ x wi) :=
    hχc.fderiv_apply (𝕜 := ℝ) wi
  have hdim : ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x m) :=
    contDiff_fderiv_apply hdi m
  have hdimc : HasCompactSupport
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x m) :=
    hdic.fderiv_apply (𝕜 := ℝ) m
  have hright' := multiplier_memLp hflux hdim hdimc
  have hright : MemLp
      (fun x ↦ flux a G i x *
        fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x m) 2 μ := by
    simpa only [mul_comm] using hright'
  exact (multiplier_memLp hfluxD hdi hdic).add hright

private theorem fluxTermDerivative_memLp
    (χ : E → ℝ) (m n wi : E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hm Hn Jmn : Fin 2 → E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hHm : ∀ j, MemLp (Hm j) 2 μ)
    (hHn : ∀ j, MemLp (Hn j) 2 μ)
    (hJmn : ∀ j, MemLp (Jmn j) 2 μ) (i : Fin 2) :
    MemLp (fluxTermDerivative χ m n a G Hm Hn Jmn wi i) 2 μ := by
  have hflux := flux_memLp a G hac has hG i
  have hfluxDm := fluxDirectionalDerivative_memLp m a G Hm
    hac has hG hHm i
  have hfluxDn := fluxDirectionalDerivative_memLp n a G Hn
    hac has hG hHn i
  have hfluxDD := fluxSecondDirectionalDerivative_memLp m n a G Hm Hn Jmn
    hac has hG hHm hHn hJmn i
  have hdi : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ χ x wi) :=
    contDiff_fderiv_apply hχ wi
  have hdic : HasCompactSupport (fun x ↦ fderiv ℝ χ x wi) :=
    hχc.fderiv_apply (𝕜 := ℝ) wi
  have hdim : ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x m) :=
    contDiff_fderiv_apply hdi m
  have hdimc : HasCompactSupport
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x m) :=
    hdic.fderiv_apply (𝕜 := ℝ) m
  have hdin : ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x n) :=
    contDiff_fderiv_apply hdi n
  have hdinc : HasCompactSupport
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x n) :=
    hdic.fderiv_apply (𝕜 := ℝ) n
  have hdimn : ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ χ z wi) y m) x n) :=
    contDiff_fderiv_apply hdim n
  have hdimnc : HasCompactSupport
      (fun x ↦ fderiv ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ χ z wi) y m) x n) :=
    hdimc.fderiv_apply (𝕜 := ℝ) n
  have h0 := multiplier_memLp hfluxDD hdi hdic
  have h1' := multiplier_memLp hfluxDm hdin hdinc
  have h1 : MemLp
      (fun x ↦ fluxDirectionalDerivative m a G Hm i x *
        fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x n) 2 μ := by
    simpa only [mul_comm] using h1'
  have h2 := multiplier_memLp hfluxDn hdim hdimc
  have h3' := multiplier_memLp hflux hdimn hdimnc
  have h3 : MemLp
      (fun x ↦ flux a G i x *
        fderiv ℝ
          (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ χ z wi) y m) x n) 2 μ := by
    simpa only [mul_comm] using h3'
  exact (h0.add h1).add (h2.add h3)

private theorem fluxTerm_hasWeakLineDerivAt
    (χ : E → ℝ) (m n wi : E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hm Hn Jmn : Fin 2 → E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hHm : ∀ j, MemLp (Hm j) 2 μ)
    (hHn : ∀ j, MemLp (Hn j) 2 μ)
    (hJmn : ∀ j, MemLp (Jmn j) 2 μ)
    (hGweak : ∀ j, HasWeakLineDerivAt μ (G j) (Hn j) n)
    (hHmweak : ∀ j, HasWeakLineDerivAt μ (Hm j) (Jmn j) n)
    (i : Fin 2) :
    HasWeakLineDerivAt μ (fluxTerm χ m a G Hm wi i)
      (fluxTermDerivative χ m n a G Hm Hn Jmn wi i) n := by
  have hflux := flux_memLp a G hac has hG i
  have hfluxDm := fluxDirectionalDerivative_memLp m a G Hm
    hac has hG hHm i
  have hfluxDn := fluxDirectionalDerivative_memLp n a G Hn
    hac has hG hHn i
  have hfluxDD := fluxSecondDirectionalDerivative_memLp m n a G Hm Hn Jmn
    hac has hG hHm hHn hJmn i
  have hweakFluxDm := fluxDirectionalDerivative_hasWeakLineDerivAt
    m n a G Hm Hn Jmn hac has hG hHm hHn hJmn hGweak hHmweak i
  have hweakFluxDn := flux_hasWeakLineDerivAt n a G Hn
    hac has hG hHn hGweak i
  have hdi : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ χ x wi) :=
    contDiff_fderiv_apply hχ wi
  have hdic : HasCompactSupport (fun x ↦ fderiv ℝ χ x wi) :=
    hχc.fderiv_apply (𝕜 := ℝ) wi
  have hdim : ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x m) :=
    contDiff_fderiv_apply hdi m
  have hdimc : HasCompactSupport
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x m) :=
    hdic.fderiv_apply (𝕜 := ℝ) m
  have hleft := ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
    hweakFluxDm hfluxDm hfluxDD hdi
  have hright := ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
    hweakFluxDn hflux hfluxDn hdim
  have hleftLp := multiplier_memLp hfluxDm hdi hdic
  have hleftDLp : MemLp
      (fun x ↦ fderiv ℝ χ x wi *
          fluxSecondDirectionalDerivative m n a G Hm Hn Jmn i x +
        fluxDirectionalDerivative m a G Hm i x *
          fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x n) 2 μ := by
    have hdin := contDiff_fderiv_apply hdi n
    have hdinc := hdic.fderiv_apply (𝕜 := ℝ) n
    have h1' := multiplier_memLp hfluxDm hdin hdinc
    have h1 : MemLp
        (fun x ↦ fluxDirectionalDerivative m a G Hm i x *
          fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x n) 2 μ := by
      simpa only [mul_comm] using h1'
    exact (multiplier_memLp hfluxDD hdi hdic).add h1
  have hrightLp := multiplier_memLp hflux hdim hdimc
  have hrightDLp : MemLp
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y wi) x m *
          fluxDirectionalDerivative n a G Hn i x +
        flux a G i x * fderiv ℝ
          (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ χ z wi) y m) x n) 2 μ := by
    have h0 := multiplier_memLp hfluxDn hdim hdimc
    have hdimn := contDiff_fderiv_apply hdim n
    have hdimnc := hdimc.fderiv_apply (𝕜 := ℝ) n
    have h1' := multiplier_memLp hflux hdimn hdimnc
    have h1 : MemLp
        (fun x ↦ flux a G i x * fderiv ℝ
          (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ χ z wi) y m) x n) 2 μ := by
      simpa only [mul_comm] using h1'
    exact h0.add h1
  have hadd := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
    hleft hright hleftLp hrightLp hleftDLp hrightDLp
  exact hadd.congr
    (Eventually.of_forall fun x ↦ by simp only [fluxTerm]; ring)
    (Eventually.of_forall fun x ↦ by simp only [fluxTermDerivative])

/-- The complete displayed second cutoff derivative is globally `L²`. -/
theorem secondDerivative_memLp
    (χ r Rk Rl Skl : E → ℝ)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hm Hn Jmn : Fin 2 → E → ℝ)
    (w : Fin 2 → E) (k l : Fin 2)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hr : MemLp r 2 μ) (hRk : MemLp Rk 2 μ)
    (hRl : MemLp Rl 2 μ) (hSkl : MemLp Skl 2 μ)
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hHm : ∀ j, MemLp (Hm j) 2 μ)
    (hHn : ∀ j, MemLp (Hn j) 2 μ)
    (hJmn : ∀ j, MemLp (Jmn j) 2 μ) :
    MemLp (secondDerivative χ r Rk Rl Skl a G Hm Hn Jmn w k l) 2 μ := by
  have hχS := multiplier_memLp hSkl hχ hχc
  have hRkDl := ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact
    hRk hχ hχc (w l)
  have hDkRl' := ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact
    hRl hχ hχc (w k)
  have hDkRl : MemLp
      (fun x ↦ fderiv ℝ χ x (w k) * Rl x) 2 μ := by
    simpa only [mul_comm] using hDkRl'
  have hDk : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ χ x (w k)) :=
    contDiff_fderiv_apply hχ (w k)
  have hDkc : HasCompactSupport (fun x ↦ fderiv ℝ χ x (w k)) :=
    hχc.fderiv_apply (𝕜 := ℝ) (w k)
  have hrDlk := ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact
    hr hDk hDkc (w l)
  have hbase := (hχS.add hRkDl).add (hDkRl.add hrDlk)
  have hterms : MemLp (fun x ↦ ∑ i : Fin 2,
      fluxTermDerivative χ (w k) (w l) a G Hm Hn Jmn (w i) i x) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦
      fluxTermDerivative_memLp χ (w k) (w l) (w i) a G Hm Hn Jmn
        hχ hχc hac has hG hHm hHn hJmn i
  exact hbase.sub hterms

/-- The first derivative of the cutoff source has the displayed second weak
derivative.  This is the final source-regularity input for a localized second
elliptic bootstrap cycle. -/
theorem derivative_hasWeakLineDerivAt
    (χ r Rk Rl Skl : E → ℝ)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hm Hn Jmn : Fin 2 → E → ℝ)
    (w : Fin 2 → E) (k l : Fin 2)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hr : MemLp r 2 μ) (hRk : MemLp Rk 2 μ)
    (hRl : MemLp Rl 2 μ) (hSkl : MemLp Skl 2 μ)
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hHm : ∀ j, MemLp (Hm j) 2 μ)
    (hHn : ∀ j, MemLp (Hn j) 2 μ)
    (hJmn : ∀ j, MemLp (Jmn j) 2 μ)
    (hrweak : HasWeakLineDerivAt μ r Rl (w l))
    (hRkweak : HasWeakLineDerivAt μ Rk Skl (w l))
    (hGweak : ∀ j, HasWeakLineDerivAt μ (G j) (Hn j) (w l))
    (hHmweak : ∀ j, HasWeakLineDerivAt μ (Hm j) (Jmn j) (w l)) :
    HasWeakLineDerivAt μ
      (derivative χ r Rk a G Hm w k)
      (secondDerivative χ r Rk Rl Skl a G Hm Hn Jmn w k l) (w l) := by
  have hleft := ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
    hRkweak hRk hSkl hχ
  have hDk : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ χ x (w k)) :=
    contDiff_fderiv_apply hχ (w k)
  have hright := ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
    hrweak hr hRl hDk
  have hleftLp := multiplier_memLp hRk hχ hχc
  have hleftDLp : MemLp
      (fun x ↦ χ x * Skl x + Rk x * fderiv ℝ χ x (w l)) 2 μ :=
    (multiplier_memLp hSkl hχ hχc).add
      (ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact
        hRk hχ hχc (w l))
  have hDkc : HasCompactSupport (fun x ↦ fderiv ℝ χ x (w k)) :=
    hχc.fderiv_apply (𝕜 := ℝ) (w k)
  have hrightLp := multiplier_memLp hr hDk hDkc
  have hrightDLp : MemLp
      (fun x ↦ fderiv ℝ χ x (w k) * Rl x +
        r x * fderiv ℝ (fun y ↦ fderiv ℝ χ y (w k)) x (w l)) 2 μ := by
    have h0' := ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact
      hRl hχ hχc (w k)
    have h0 : MemLp (fun x ↦ fderiv ℝ χ x (w k) * Rl x) 2 μ := by
      simpa only [mul_comm] using h0'
    have h1 := ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact
      hr hDk hDkc (w l)
    exact h0.add h1
  have hbase := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
    hleft hright hleftLp hrightLp hleftDLp hrightDLp
  have hterm (i : Fin 2) := fluxTerm_hasWeakLineDerivAt
    χ (w k) (w l) (w i) a G Hm Hn Jmn hχ hχc hac has
      hG hHm hHn hJmn hGweak hHmweak i
  have htermLp (i : Fin 2) := fluxTerm_memLp
    χ (w k) (w i) a G Hm hχ hχc hac has hG hHm i
  have htermDLp (i : Fin 2) := fluxTermDerivative_memLp
    χ (w k) (w l) (w i) a G Hm Hn Jmn hχ hχc hac has
      hG hHm hHn hJmn i
  have hsum := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
    (hterm 0) (hterm 1) (htermLp 0) (htermLp 1)
      (htermDLp 0) (htermDLp 1)
  have hsumLp := (htermLp 0).add (htermLp 1)
  have hsumDLp := (htermDLp 0).add (htermDLp 1)
  have hneg := hsum.const_mul (-1)
  have hfinal := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp hbase hneg
    (hleftLp.add hrightLp) (hsumLp.const_mul (-1))
    (hleftDLp.add hrightDLp) (hsumDLp.const_mul (-1))
  apply hfinal.congr
  · exact Eventually.of_forall fun x ↦ by
      simp only [derivative, fluxTerm, Fin.sum_univ_two]
      ring
  · exact Eventually.of_forall fun x ↦ by
      simp only [secondDerivative, Fin.sum_univ_two]
      ring

end SteklovLean.VariableEllipticCutoffSecondDerivative

/-- info: 'SteklovLean.VariableEllipticCutoffSecondDerivative.secondDerivative_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSecondDerivative.secondDerivative_memLp

/-- info: 'SteklovLean.VariableEllipticCutoffSecondDerivative.derivative_hasWeakLineDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSecondDerivative.derivative_hasWeakLineDerivAt
