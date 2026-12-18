module

public import SteklovLean.VariableEllipticWeakDivergence
public import SteklovLean.ChartLocalH2

@[expose] public section

/-!
# A second weak directional derivative of a variable flux

The second localization cycle differentiates a row of `a G` twice.  This
file records the exact second flux formula and proves it from a third weak
jet.  In particular, no fourth derivative of the underlying scalar occurs.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff BigOperators

namespace SteklovLean.VariableEllipticFluxSecondDerivative

open WeakDeriv EuclideanClosable VariableEllipticWeakDivergence

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The derivative in direction `n` of the first flux derivative in direction
`m`.  The slots `Hm`, `Hn`, and `Jmn` represent `D_m G`, `D_n G`, and
`D_n D_m G`, respectively. -/
def fluxSecondDirectionalDerivative (m n : E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hm Hn Jmn : Fin 2 → E → ℝ) (i : Fin 2) (x : E) : ℝ :=
  ∑ j : Fin 2,
    ((a i j x * Jmn j x + Hm j x * fderiv ℝ (a i j) x n) +
      (fderiv ℝ (a i j) x m * Hn j x +
        G j x * fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n))

private theorem multiplier_memLp {q ψ : E → ℝ}
    (hq : MemLp q 2 μ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    MemLp (fun x ↦ ψ x * q x) 2 μ :=
  ChartLocalH2.memLp_mul_continuous_compact_of_finite
    hq hψ.continuous hψc

/-- The displayed second flux derivative is globally `L²` for compactly
supported smooth coefficients and a global `L²` third jet. -/
theorem fluxSecondDirectionalDerivative_memLp
    (m n : E) (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hm Hn Jmn : Fin 2 → E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hHm : ∀ j, MemLp (Hm j) 2 μ)
    (hHn : ∀ j, MemLp (Hn j) 2 μ)
    (hJmn : ∀ j, MemLp (Jmn j) 2 μ) (i : Fin 2) :
    MemLp (fluxSecondDirectionalDerivative m n a G Hm Hn Jmn i) 2 μ := by
  unfold fluxSecondDirectionalDerivative
  apply memLp_finsetSum
  intro j _
  have hdm : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (a i j) x m) :=
    contDiff_fderiv_apply (has i j) m
  have hdmc : HasCompactSupport (fun x ↦ fderiv ℝ (a i j) x m) :=
    (hac i j).fderiv_apply (𝕜 := ℝ) m
  have hdn : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (a i j) x n) :=
    contDiff_fderiv_apply (has i j) n
  have hdnc : HasCompactSupport (fun x ↦ fderiv ℝ (a i j) x n) :=
    (hac i j).fderiv_apply (𝕜 := ℝ) n
  have hdmn : ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n) :=
    contDiff_fderiv_apply hdm n
  have hdmnc : HasCompactSupport
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n) :=
    hdmc.fderiv_apply (𝕜 := ℝ) n
  have h0 := multiplier_memLp (hJmn j) (has i j) (hac i j)
  have h1' := multiplier_memLp (hHm j) hdn hdnc
  have h1 : MemLp
      (fun x ↦ Hm j x * fderiv ℝ (a i j) x n) 2 μ := by
    simpa only [mul_comm] using h1'
  have h2 := multiplier_memLp (hHn j) hdm hdmc
  have h3' := multiplier_memLp (hG j) hdmn hdmnc
  have h3 : MemLp
      (fun x ↦ G j x *
        fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n) 2 μ := by
    simpa only [mul_comm] using h3'
  exact (h0.add h1).add (h2.add h3)

/-- Product-rule construction of the second weak derivative of a flux row.
Only first weak derivatives of `G` and `Hm` are used. -/
theorem fluxDirectionalDerivative_hasWeakLineDerivAt
    (m n : E) (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hm Hn Jmn : Fin 2 → E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hHm : ∀ j, MemLp (Hm j) 2 μ)
    (hHn : ∀ j, MemLp (Hn j) 2 μ)
    (hJmn : ∀ j, MemLp (Jmn j) 2 μ)
    (hGweak : ∀ j, HasWeakLineDerivAt μ (G j) (Hn j) n)
    (hHmweak : ∀ j, HasWeakLineDerivAt μ (Hm j) (Jmn j) n)
    (i : Fin 2) :
    HasWeakLineDerivAt μ (fluxDirectionalDerivative m a G Hm i)
      (fluxSecondDirectionalDerivative m n a G Hm Hn Jmn i) n := by
  let F : Fin 2 → E → ℝ := fun j x ↦
    a i j x * Hm j x + G j x * fderiv ℝ (a i j) x m
  let Q : Fin 2 → E → ℝ := fun j x ↦
    ((a i j x * Jmn j x + Hm j x * fderiv ℝ (a i j) x n) +
      (fderiv ℝ (a i j) x m * Hn j x +
        G j x * fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n))
  have hFL (j : Fin 2) : MemLp (F j) 2 μ := by
    dsimp only [F]
    have hdm : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (a i j) x m) :=
      contDiff_fderiv_apply (has i j) m
    have hdmc : HasCompactSupport (fun x ↦ fderiv ℝ (a i j) x m) :=
      (hac i j).fderiv_apply (𝕜 := ℝ) m
    have hright' := multiplier_memLp (hG j) hdm hdmc
    have hright : MemLp
        (fun x ↦ G j x * fderiv ℝ (a i j) x m) 2 μ := by
      simpa only [mul_comm] using hright'
    exact (multiplier_memLp (hHm j) (has i j) (hac i j)).add hright
  have hQL (j : Fin 2) : MemLp (Q j) 2 μ := by
    have hall := fluxSecondDirectionalDerivative_memLp m n a G Hm Hn Jmn
      hac has hG hHm hHn hJmn i
    -- Each summand has the same estimate used in the finite sum above.
    dsimp only [Q]
    have hdm : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (a i j) x m) :=
      contDiff_fderiv_apply (has i j) m
    have hdmc : HasCompactSupport (fun x ↦ fderiv ℝ (a i j) x m) :=
      (hac i j).fderiv_apply (𝕜 := ℝ) m
    have hdn : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (a i j) x n) :=
      contDiff_fderiv_apply (has i j) n
    have hdnc : HasCompactSupport (fun x ↦ fderiv ℝ (a i j) x n) :=
      (hac i j).fderiv_apply (𝕜 := ℝ) n
    have hdmn : ContDiff ℝ ∞
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n) :=
      contDiff_fderiv_apply hdm n
    have hdmnc : HasCompactSupport
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n) :=
      hdmc.fderiv_apply (𝕜 := ℝ) n
    have h0 := multiplier_memLp (hJmn j) (has i j) (hac i j)
    have h1' := multiplier_memLp (hHm j) hdn hdnc
    have h1 : MemLp
        (fun x ↦ Hm j x * fderiv ℝ (a i j) x n) 2 μ := by
      simpa only [mul_comm] using h1'
    have h2 := multiplier_memLp (hHn j) hdm hdmc
    have h3' := multiplier_memLp (hG j) hdmn hdmnc
    have h3 : MemLp
        (fun x ↦ G j x *
          fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n) 2 μ := by
      simpa only [mul_comm] using h3'
    exact (h0.add h1).add (h2.add h3)
  have hterm (j : Fin 2) : HasWeakLineDerivAt μ (F j) (Q j) n := by
    have hleft := ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
      (hHmweak j) (hHm j) (hJmn j) (has i j)
    have hdm : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (a i j) x m) :=
      contDiff_fderiv_apply (has i j) m
    have hright := ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
      (hGweak j) (hG j) (hHn j) hdm
    have hleftLp : MemLp (fun x ↦ a i j x * Hm j x) 2 μ :=
      multiplier_memLp (hHm j) (has i j) (hac i j)
    have hleftDLp : MemLp
        (fun x ↦ a i j x * Jmn j x +
          Hm j x * fderiv ℝ (a i j) x n) 2 μ := by
      have hdn : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (a i j) x n) :=
        contDiff_fderiv_apply (has i j) n
      have hdnc : HasCompactSupport (fun x ↦ fderiv ℝ (a i j) x n) :=
        (hac i j).fderiv_apply (𝕜 := ℝ) n
      have h1' := multiplier_memLp (hHm j) hdn hdnc
      have h1 : MemLp
          (fun x ↦ Hm j x * fderiv ℝ (a i j) x n) 2 μ := by
        simpa only [mul_comm] using h1'
      exact (multiplier_memLp (hJmn j) (has i j) (hac i j)).add h1
    have hrightLp : MemLp
        (fun x ↦ fderiv ℝ (a i j) x m * G j x) 2 μ := by
      exact multiplier_memLp (hG j) hdm
        ((hac i j).fderiv_apply (𝕜 := ℝ) m)
    have hrightDLp : MemLp
        (fun x ↦ fderiv ℝ (a i j) x m * Hn j x +
          G j x * fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n) 2 μ := by
      have h0 := multiplier_memLp (hHn j) hdm
        ((hac i j).fderiv_apply (𝕜 := ℝ) m)
      have hdmn : ContDiff ℝ ∞
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n) :=
        contDiff_fderiv_apply hdm n
      have hdmnc : HasCompactSupport
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n) :=
        ((hac i j).fderiv_apply (𝕜 := ℝ) m).fderiv_apply (𝕜 := ℝ) n
      have h1' := multiplier_memLp (hG j) hdmn hdmnc
      have h1 : MemLp
          (fun x ↦ G j x *
            fderiv ℝ (fun y ↦ fderiv ℝ (a i j) y m) x n) 2 μ := by
        simpa only [mul_comm] using h1'
      exact h0.add h1
    have hadd := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
      hleft hright hleftLp hrightLp hleftDLp hrightDLp
    exact hadd.congr
      (Eventually.of_forall fun x ↦ by simp only [F]; ring)
      (Eventually.of_forall fun x ↦ by simp only [Q])
  have hadd := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
    (hterm 0) (hterm 1) (hFL 0) (hFL 1) (hQL 0) (hQL 1)
  apply hadd.congr
  · exact Eventually.of_forall fun x ↦ by
      change F 0 x + F 1 x = fluxDirectionalDerivative m a G Hm i x
      simp only [fluxDirectionalDerivative, Fin.sum_univ_two, F]
  · exact Eventually.of_forall fun x ↦ by
      change Q 0 x + Q 1 x =
        fluxSecondDirectionalDerivative m n a G Hm Hn Jmn i x
      simp only [fluxSecondDirectionalDerivative, Fin.sum_univ_two, Q]

end SteklovLean.VariableEllipticFluxSecondDerivative

/-- info: 'SteklovLean.VariableEllipticFluxSecondDerivative.fluxSecondDirectionalDerivative_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticFluxSecondDerivative.fluxSecondDirectionalDerivative_memLp

/-- info: 'SteklovLean.VariableEllipticFluxSecondDerivative.fluxDirectionalDerivative_hasWeakLineDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticFluxSecondDerivative.fluxDirectionalDerivative_hasWeakLineDerivAt
