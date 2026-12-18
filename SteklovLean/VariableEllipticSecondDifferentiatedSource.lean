module

public import SteklovLean.VariableEllipticDifferentiatedWeakEquation
public import SteklovLean.WeakLocalCutoffGlobal

@[expose] public section

/-!
# Weak derivative of the once-differentiated elliptic source

The second bootstrap cycle needs the derivative of the source in the equation
for a first derivative of the unknown.  This file proves that calculation on
the inner domain where the third weak jet is available.  The formula contains
only that known third jet, second derivatives of the smooth coefficients, and
the supplied second derivative of the original load.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff BigOperators

namespace SteklovLean.VariableEllipticSecondDifferentiatedSource

open WeakDeriv VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The weak derivative in direction `w l` of the source in the equation for
the derivative in direction `w k`. -/
def secondDifferentiatedSource (w : Fin 2 → E) (k l : Fin 2)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (S : E → ℝ) (x : E) : ℝ :=
  S x + ∑ i : Fin 2, ∑ j : Fin 2,
    let b := coefficientDirectionalDerivative (w k) a i j
    b x * J j i l x + H j i x * fderiv ℝ b x (w l) +
      fderiv ℝ b x (w i) * H j l x +
      G j x * fderiv ℝ (fun y ↦ fderiv ℝ b y (w i)) x (w l)

/-- With a global third weak jet and a global second derivative of the load,
the second differentiated source is globally `L²`. -/
theorem secondDifferentiatedSource_memLp
    (w : Fin 2 → E) (k l : Fin 2)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (S : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hH : ∀ j i, MemLp (H j i) 2 μ)
    (hJ : ∀ j i q, MemLp (J j i q) 2 μ)
    (hS : MemLp S 2 μ) :
    MemLp (secondDifferentiatedSource w k l a G H J S) 2 μ := by
  let b := coefficientDirectionalDerivative (w k) a
  have hbc : ∀ i j, HasCompactSupport (b i j) :=
    coefficientDirectionalDerivative_hasCompactSupport (w k) a hac
  have hbs : ∀ i j, ContDiff ℝ ∞ (b i j) :=
    coefficientDirectionalDerivative_contDiff (w k) a has
  let c : Fin 2 → Fin 2 → E → ℝ := fun i j x ↦ fderiv ℝ (b i j) x (w i)
  have hcs (i j : Fin 2) : ContDiff ℝ ∞ (c i j) := by
    simpa only [c] using (hbs i j).fderiv_right (by simp) |>.clm_apply contDiff_const
  have hcc (i j : Fin 2) : HasCompactSupport (c i j) := by
    simpa only [c] using (hbc i j).fderiv_apply ℝ (w i)
  let D : Fin 2 → Fin 2 → E → ℝ := fun i j x ↦
    b i j x * J j i l x + H j i x * fderiv ℝ (b i j) x (w l) +
      fderiv ℝ (b i j) x (w i) * H j l x +
      G j x * fderiv ℝ (fun y ↦ fderiv ℝ (b i j) y (w i)) x (w l)
  have hterm (i j : Fin 2) : MemLp (D i j) 2 μ := by
    have h0 := ChartLocalH2.memLp_mul_continuous_compact_of_finite
      (hJ j i l) (hbs i j).continuous (hbc i j)
    have hdl : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (b i j) x (w l)) := by
      simpa using (hbs i j).fderiv_right (by simp) |>.clm_apply contDiff_const
    have hdlc : HasCompactSupport (fun x ↦ fderiv ℝ (b i j) x (w l)) :=
      (hbc i j).fderiv_apply ℝ (w l)
    have h1' := ChartLocalH2.memLp_mul_continuous_compact_of_finite
      (hH j i) hdl.continuous hdlc
    have h1 : MemLp
        (fun x ↦ H j i x * fderiv ℝ (b i j) x (w l)) 2 μ := by
      simpa only [mul_comm] using h1'
    have h2 := ChartLocalH2.memLp_mul_continuous_compact_of_finite
      (hH j l) (hcs i j).continuous (hcc i j)
    have hdil : ContDiff ℝ ∞
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (b i j) y (w i)) x (w l)) := by
      simpa using (hcs i j).fderiv_right (by simp) |>.clm_apply contDiff_const
    have hdilc : HasCompactSupport
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (b i j) y (w i)) x (w l)) := by
      simpa only [c] using (hcc i j).fderiv_apply ℝ (w l)
    have h3' := ChartLocalH2.memLp_mul_continuous_compact_of_finite
      (hG j) hdil.continuous hdilc
    have h3 : MemLp
        (fun x ↦ G j x *
          fderiv ℝ (fun y ↦ fderiv ℝ (b i j) y (w i)) x (w l)) 2 μ := by
      simpa only [mul_comm] using h3'
    exact ((h0.add h1).add h2).add h3
  have hsumI (i : Fin 2) : MemLp (fun x ↦ ∑ j : Fin 2, D i j x) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦ hterm i j
  have hsum : MemLp (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, D i j x) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hsumI i
  have heq : secondDifferentiatedSource w k l a G H J S =
      fun x ↦ S x + ∑ i : Fin 2, ∑ j : Fin 2, D i j x := by
    funext x
    simp only [secondDifferentiatedSource, D, b]
  rw [heq]
  exact hS.add hsum

/-- The once-differentiated source has the displayed compact-local `L²` weak
derivative.  No fourth derivative of the unknown occurs. -/
theorem hasWeakLineDerivAtOnLocallyL2
    {V : Set E} (w : Fin 2 → E) (k l : Fin 2)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (R S : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hH : ∀ j i, MemLp (H j i) 2 μ)
    (hsecond : ∀ j i, HasWeakLineDerivAt μ (G j) (H j i) (w i))
    (hthird : ∀ j i q,
      HasWeakLineDerivAtOnLocallyL2 μ (H j i) (J j i q) (w q) V)
    (hR : HasWeakLineDerivAtOnLocallyL2 μ R S (w l) V) :
    HasWeakLineDerivAtOnLocallyL2 μ
      (differentiatedSource w (w k) a G H R)
      (secondDifferentiatedSource w k l a G H J S) (w l) V := by
  classical
  let b := coefficientDirectionalDerivative (w k) a
  have hbc : ∀ i j, HasCompactSupport (b i j) :=
    coefficientDirectionalDerivative_hasCompactSupport (w k) a hac
  have hbs : ∀ i j, ContDiff ℝ ∞ (b i j) :=
    coefficientDirectionalDerivative_contDiff (w k) a has
  let c : Fin 2 → Fin 2 → E → ℝ := fun i j x ↦ fderiv ℝ (b i j) x (w i)
  have hcs (i j : Fin 2) : ContDiff ℝ ∞ (c i j) := by
    simpa only [c] using (hbs i j).fderiv_right (by simp) |>.clm_apply contDiff_const
  have hcc (i j : Fin 2) : HasCompactSupport (c i j) := by
    simpa only [c] using (hbc i j).fderiv_apply ℝ (w i)
  let F : Fin 2 → Fin 2 → E → ℝ := fun i j x ↦
    b i j x * H j i x + c i j x * G j x
  let D : Fin 2 → Fin 2 → E → ℝ := fun i j x ↦
    (b i j x * J j i l x + H j i x * fderiv ℝ (b i j) x (w l)) +
      (c i j x * H j l x + G j x * fderiv ℝ (c i j) x (w l))
  have hterm (i j : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 μ (F i j) (D i j) (w l) V := by
    have hleft := (hthird j i l).mul_smooth_locallyL2 (hbs i j)
    have hGj : HasWeakLineDerivAtOnLocallyL2 μ (G j) (H j l) (w l) V :=
      ⟨(hsecond j l).toOn, fun K _ _ ↦
        ⟨(hG j).restrict K, (hH j l).restrict K⟩⟩
    have hright := hGj.mul_smooth_locallyL2 (hcs i j)
    exact hleft.add hright
  have hsumI (i : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 μ
        (fun x ↦ ∑ j : Fin 2, F i j x)
        (fun x ↦ ∑ j : Fin 2, D i j x) (w l) V :=
    HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ (hterm i)
  have hsum :
      HasWeakLineDerivAtOnLocallyL2 μ
        (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, F i j x)
        (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, D i j x) (w l) V :=
    HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ hsumI
  have hall := hR.add hsum
  apply hall.congr_on
  · intro x _hx
    simp only [differentiatedSource, source, F, b, c]
    apply congrArg (fun z : ℝ ↦ R x + z)
    rw [neg_neg]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro x _hx
    simp only [secondDifferentiatedSource, D, b, c]
    apply congrArg (fun z : ℝ ↦ S x + z)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The compact-local calculation specializes to a genuine global weak
derivative when the third jet and both load derivatives are globally `L²`. -/
theorem hasWeakLineDerivAt
    (w : Fin 2 → E) (k l : Fin 2)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (R S : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ)
    (hH : ∀ j i, MemLp (H j i) 2 μ)
    (hJ : ∀ j i q, MemLp (J j i q) 2 μ)
    (hsecond : ∀ j i, HasWeakLineDerivAt μ (G j) (H j i) (w i))
    (hthird : ∀ j i q, HasWeakLineDerivAt μ (H j i) (J j i q) (w q))
    (hR : MemLp R 2 μ) (hS : MemLp S 2 μ)
    (hRweak : HasWeakLineDerivAt μ R S (w l)) :
    HasWeakLineDerivAt μ
      (differentiatedSource w (w k) a G H R)
      (secondDifferentiatedSource w k l a G H J S) (w l) := by
  have hlocal := hasWeakLineDerivAtOnLocallyL2 (V := Set.univ)
    w k l a G H J R S hac has hG hH hsecond
      (fun j i q ↦ (hthird j i q).toOnLocallyL2 (hH j i) (hJ j i q))
      (hRweak.toOnLocallyL2 hR hS)
  intro φ hφ hφc
  exact hlocal.1 φ hφ hφc (fun _ _ ↦ Set.mem_univ _)

end SteklovLean.VariableEllipticSecondDifferentiatedSource

/-- info: 'SteklovLean.VariableEllipticSecondDifferentiatedSource.hasWeakLineDerivAtOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSecondDifferentiatedSource.hasWeakLineDerivAtOnLocallyL2

/-- info: 'SteklovLean.VariableEllipticSecondDifferentiatedSource.secondDifferentiatedSource_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSecondDifferentiatedSource.secondDifferentiatedSource_memLp

/-- info: 'SteklovLean.VariableEllipticSecondDifferentiatedSource.hasWeakLineDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticSecondDifferentiatedSource.hasWeakLineDerivAt
