module

public import SteklovLean.ChartLocalH2
public import SteklovLean.VariableEllipticWeakDivergence
public import SteklovLean.WeakLocalCutoffGlobal

@[expose] public section

/-!
# The differentiated source of a cutoff divergence equation

Testing a local equation with `χ φ` replaces its source `r` by

`χ r - Σᵢ (Dᵢχ) (A∇u)ᵢ`.

The weak derivative of this expression uses only the already available
first derivative of `r` and the weak Hessian of `u`.  In particular, it does
not assume any third derivative of the unknown that the elliptic bootstrap
is meant to construct.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff BigOperators

namespace SteklovLean.VariableEllipticCutoffSource

open WeakDeriv EuclideanClosable
open VariableEllipticWeakDivergence

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The coefficient matrix localized by the same scalar cutoff. -/
def coefficient (χ : E → ℝ) (a : Fin 2 → Fin 2 → E → ℝ)
    (i j : Fin 2) (x : E) : ℝ :=
  χ x * a i j x

theorem coefficient_hasCompactSupport {χ : E → ℝ}
    (a : Fin 2 → Fin 2 → E → ℝ) (hχc : HasCompactSupport χ) :
    ∀ i j, HasCompactSupport (coefficient χ a i j) :=
  fun _ _ ↦ hχc.mul_right

theorem coefficient_contDiff {χ : E → ℝ}
    (a : Fin 2 → Fin 2 → E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) :
    ∀ i j, ContDiff ℝ ∞ (coefficient χ a i j) :=
  fun i j ↦ hχ.mul (has i j)

/-- The exact source obtained by testing the original divergence equation
with the product of the desired test and the cutoff. -/
def source (χ r : E → ℝ) (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (w : Fin 2 → E) (x : E) : ℝ :=
  χ x * r x - ∑ i : Fin 2,
    fderiv ℝ χ x (w i) * flux a G i x

/-- The noncircular candidate weak derivative of `source`. -/
def derivative (χ r R : E → ℝ) (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hk : Fin 2 → E → ℝ) (w : Fin 2 → E) (k : Fin 2) (x : E) : ℝ :=
  (χ x * R x + r x * fderiv ℝ χ x (w k)) -
    ∑ i : Fin 2,
      (fderiv ℝ χ x (w i) *
          fluxDirectionalDerivative (w k) a G Hk i x +
        flux a G i x *
          fderiv ℝ (fun y ↦ fderiv ℝ χ y (w i)) x (w k))

private theorem multiplier_memLp {q ψ : E → ℝ}
    (hq : MemLp q 2 μ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    MemLp (fun x ↦ ψ x * q x) 2 μ :=
  ChartLocalH2.memLp_mul_continuous_compact hq hψ.continuous hψc

/-- The cutoff source is globally `L²` under the global `L²` hypotheses used
by the weak `H² → H³` bootstrap. -/
theorem source_memLp (χ r : E → ℝ) (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (w : Fin 2 → E)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hr : MemLp r 2 μ) (hG : ∀ j, MemLp (G j) 2 μ) :
    MemLp (source χ r a G w) 2 μ := by
  have hbase : MemLp (fun x ↦ χ x * r x) 2 μ :=
    multiplier_memLp hr hχ hχc
  have hflux (i : Fin 2) : MemLp (flux a G i) 2 μ :=
    flux_memLp a G hac has hG i
  have hterm (i : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ χ x (w i) * flux a G i x) 2 μ :=
    multiplier_memLp (hflux i) (contDiff_fderiv_apply hχ (w i))
      (hχc.fderiv_apply (𝕜 := ℝ) (w i))
  have hsum : MemLp
      (fun x ↦ ∑ i : Fin 2, fderiv ℝ χ x (w i) * flux a G i x) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hterm i
  exact hbase.sub hsum

/-- Exact localization of a local divergence equation.  The conclusion is
global because the coefficient cutoff is compactly supported inside the
domain on which the original equation is known. -/
theorem equation {U : Set E} (χ r : E → ℝ)
    (a : Fin 2 → Fin 2 → E → ℝ) (G : Fin 2 → E → ℝ)
    (w : Fin 2 → E)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hr : MemLp r 2 μ) (hG : ∀ j, MemLp (G j) 2 μ)
    (horig : ∀ ψ : E → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      Integrable (fun x ↦ ∑ i, flux a G i x * fderiv ℝ ψ x (w i)) μ ∧
      Integrable (fun x ↦ r x * ψ x) μ ∧
      (∫ x, ∑ i, flux a G i x * fderiv ℝ ψ x (w i) ∂μ) =
        ∫ x, r x * ψ x ∂μ)
    (φ : E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
      flux (coefficient χ a) G i x ∂μ) =
      ∫ x, φ x * source χ r a G w x ∂μ := by
  let L : E → ℝ := fun x ↦ ∑ i, fderiv ℝ φ x (w i) *
    flux (coefficient χ a) G i x
  let C : E → ℝ := fun x ↦ ∑ i,
    fderiv ℝ χ x (w i) * flux a G i x * φ x
  have hcoefc := coefficient_hasCompactSupport a hχc
  have hcoefs := coefficient_contDiff a hχ has
  have hlocalFlux (i : Fin 2) : MemLp (flux (coefficient χ a) G i) 2 μ :=
    flux_memLp (coefficient χ a) G hcoefc hcoefs hG i
  have hrawFlux (i : Fin 2) : MemLp (flux a G i) 2 μ :=
    flux_memLp a G hac has hG i
  have hdφ (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ φ x (w i)) 2 μ := by
    have hc : Continuous (fun x ↦ fderiv ℝ φ x (w i)) :=
      (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) (w i))
  have hφLp : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hLterm (i : Fin 2) : Integrable
      (fun x ↦ fderiv ℝ φ x (w i) * flux (coefficient χ a) G i x) μ :=
    (hdφ i).integrable_mul (hlocalFlux i)
  have hCterm (i : Fin 2) : Integrable
      (fun x ↦ fderiv ℝ χ x (w i) * flux a G i x * φ x) μ := by
    have hm : MemLp (fun x ↦ fderiv ℝ χ x (w i) * flux a G i x) 2 μ :=
      multiplier_memLp (hrawFlux i) (contDiff_fderiv_apply hχ (w i))
        (hχc.fderiv_apply (𝕜 := ℝ) (w i))
    exact hm.integrable_mul hφLp
  have hLint : Integrable L μ := by
    apply integrable_finsetSum
    intro i _
    exact hLterm i
  have hCint : Integrable C μ := by
    apply integrable_finsetSum
    intro i _
    exact hCterm i
  have hprod (x : E) (i : Fin 2) :
      fderiv ℝ (fun y ↦ χ y * φ y) x (w i) =
        χ x * fderiv ℝ φ x (w i) + fderiv ℝ χ x (w i) * φ x := by
    have hm := ((hχ.differentiable (by simp) x).hasFDerivAt.mul
      (hφ.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ (χ * φ) x (w i) = _
    simpa [mul_comm] using congrArg (fun A : E →L[ℝ] ℝ ↦ A (w i)) hm
  have htest := horig (fun x ↦ χ x * φ x)
    ((hχ.of_le (by norm_num)).mul hφ)
    hχc.mul_right (tsupport_mul_subset_left.trans hχU)
  have hleftPoint : (fun x ↦ ∑ i,
      flux a G i x * fderiv ℝ (fun y ↦ χ y * φ y) x (w i)) =
      fun x ↦ L x + C x := by
    funext x
    simp only [hprod, L, C, coefficient, flux, Fin.sum_univ_two]
    ring
  have hrightPoint : (fun x ↦ r x * (χ x * φ x)) =
      fun x ↦ φ x * (χ x * r x) := by
    funext x
    ring
  rw [hleftPoint, integral_add hLint hCint, hrightPoint] at htest
  have hsumL : (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
      flux (coefficient χ a) G i x ∂μ) = ∫ x, L x ∂μ := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hLterm i)]
  rw [hsumL]
  calc
    (∫ x, L x ∂μ) =
        (∫ x, φ x * (χ x * r x) ∂μ) - ∫ x, C x ∂μ := by
          linarith [htest.2.2]
    _ = ∫ x, φ x * source χ r a G w x ∂μ := by
      rw [← integral_sub htest.2.1 hCint]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        simp only [source, C, Fin.sum_univ_two]
        ring

/-- The displayed differentiated source is globally `L²`. -/
theorem derivative_memLp (χ r R : E → ℝ)
    (a : Fin 2 → Fin 2 → E → ℝ) (G Hk : Fin 2 → E → ℝ)
    (w : Fin 2 → E) (k : Fin 2)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hr : MemLp r 2 μ) (hR : MemLp R 2 μ)
    (hG : ∀ j, MemLp (G j) 2 μ) (hHk : ∀ j, MemLp (Hk j) 2 μ) :
    MemLp (derivative χ r R a G Hk w k) 2 μ := by
  have hbase : MemLp
      (fun x ↦ χ x * R x + r x * fderiv ℝ χ x (w k)) 2 μ :=
    (multiplier_memLp hR hχ hχc).add
      (ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact hr hχ hχc (w k))
  have hflux (i : Fin 2) : MemLp (flux a G i) 2 μ :=
    flux_memLp a G hac has hG i
  have hfluxD (i : Fin 2) :
      MemLp (fluxDirectionalDerivative (w k) a G Hk i) 2 μ :=
    fluxDirectionalDerivative_memLp (w k) a G Hk hac has hG hHk i
  have hterm (i : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ χ x (w i) *
          fluxDirectionalDerivative (w k) a G Hk i x +
        flux a G i x *
          fderiv ℝ (fun y ↦ fderiv ℝ χ y (w i)) x (w k)) 2 μ := by
    apply MemLp.add
    · exact multiplier_memLp (hfluxD i) (contDiff_fderiv_apply hχ (w i))
        (hχc.fderiv_apply (𝕜 := ℝ) (w i))
    · exact ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact (hflux i)
        (contDiff_fderiv_apply hχ (w i))
        (hχc.fderiv_apply (𝕜 := ℝ) (w i)) (w k)
  exact hbase.sub (memLp_finsetSum Finset.univ fun i _ ↦ hterm i)

/-- The cutoff source has exactly the displayed weak derivative.  This is
the source regularity input required by `VariableEllipticWeakH3`. -/
theorem hasWeakLineDerivAt
    (χ r R : E → ℝ) (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hk : Fin 2 → E → ℝ) (w : Fin 2 → E) (k : Fin 2)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hr : MemLp r 2 μ) (hR : MemLp R 2 μ)
    (hG : ∀ j, MemLp (G j) 2 μ) (hHk : ∀ j, MemLp (Hk j) 2 μ)
    (hrweak : HasWeakLineDerivAt μ r R (w k))
    (hGweak : ∀ j, HasWeakLineDerivAt μ (G j) (Hk j) (w k)) :
    HasWeakLineDerivAt μ (source χ r a G w)
      (derivative χ r R a G Hk w k) (w k) := by
  have hbase := ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp
    hrweak hr hR hχ
  have hbaseLp : MemLp (fun x ↦ χ x * r x) 2 μ :=
    multiplier_memLp hr hχ hχc
  have hbaseDLp : MemLp
      (fun x ↦ χ x * R x + r x * fderiv ℝ χ x (w k)) 2 μ :=
    (multiplier_memLp hR hχ hχc).add
      (ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact hr hχ hχc (w k))
  have hflux (i : Fin 2) : MemLp (flux a G i) 2 μ :=
    flux_memLp a G hac has hG i
  have hfluxD (i : Fin 2) :
      MemLp (fluxDirectionalDerivative (w k) a G Hk i) 2 μ :=
    fluxDirectionalDerivative_memLp (w k) a G Hk hac has hG hHk i
  have hterm (i : Fin 2) : HasWeakLineDerivAt μ
      (fun x ↦ fderiv ℝ χ x (w i) * flux a G i x)
      (fun x ↦ fderiv ℝ χ x (w i) *
          fluxDirectionalDerivative (w k) a G Hk i x +
        flux a G i x *
          fderiv ℝ (fun y ↦ fderiv ℝ χ y (w i)) x (w k)) (w k) := by
    have hfd := flux_hasWeakLineDerivAt (w k) a G Hk hac has hG hHk hGweak i
    exact ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp hfd
      (hflux i) (hfluxD i) (contDiff_fderiv_apply hχ (w i))
  have htermLp (i : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ χ x (w i) * flux a G i x) 2 μ :=
    multiplier_memLp (hflux i) (contDiff_fderiv_apply hχ (w i))
      (hχc.fderiv_apply (𝕜 := ℝ) (w i))
  have htermDLp (i : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ χ x (w i) *
          fluxDirectionalDerivative (w k) a G Hk i x +
        flux a G i x *
          fderiv ℝ (fun y ↦ fderiv ℝ χ y (w i)) x (w k)) 2 μ := by
    apply MemLp.add
    · exact multiplier_memLp (hfluxD i) (contDiff_fderiv_apply hχ (w i))
        (hχc.fderiv_apply (𝕜 := ℝ) (w i))
    · exact ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact (hflux i)
        (contDiff_fderiv_apply hχ (w i))
        (hχc.fderiv_apply (𝕜 := ℝ) (w i)) (w k)
  have hsum := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
    (hterm 0) (hterm 1) (htermLp 0) (htermLp 1) (htermDLp 0) (htermDLp 1)
  have hsumLp := (htermLp 0).add (htermLp 1)
  have hsumDLp := (htermDLp 0).add (htermDLp 1)
  have hneg := hsum.const_mul (-1)
  have hfinal := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp hbase hneg
    hbaseLp (hsumLp.const_mul (-1)) hbaseDLp (hsumDLp.const_mul (-1))
  apply hfinal.congr
  · exact Filter.Eventually.of_forall fun x ↦ by
      simp only [source, Fin.sum_univ_two]
      ring
  · exact Filter.Eventually.of_forall fun x ↦ by
      simp only [derivative, Fin.sum_univ_two]
      ring

/-- Local-to-global form of the cutoff-source derivative.  The derivative of
the old load is required only on a domain containing the cutoff support; the
cutoff turns that compact-local weak pair into the global pair needed by the
next whole-plane elliptic cycle. -/
theorem source_hasWeakLineDerivAt_of_local
    {U : Set E} (χ r R : E → ℝ)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G Hk : Fin 2 → E → ℝ) (w : Fin 2 → E) (k : Fin 2)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hr : MemLp r 2 μ)
    (hG : ∀ j, MemLp (G j) 2 μ) (hHk : ∀ j, MemLp (Hk j) 2 μ)
    (hrweak : HasWeakLineDerivAtOnLocallyL2 μ r R (w k) U)
    (hGweak : ∀ j, HasWeakLineDerivAt μ (G j) (Hk j) (w k)) :
    MemLp (source χ r a G w) 2 μ ∧
      MemLp (derivative χ r R a G Hk w k) 2 μ ∧
      HasWeakLineDerivAt μ (source χ r a G w)
        (derivative χ r R a G Hk w k) (w k) := by
  obtain ⟨hbaseLp, hbaseDLp, hbase⟩ :=
    hrweak.mul_smooth_global hχ hχc hχU
  have hflux (i : Fin 2) : MemLp (flux a G i) 2 μ :=
    flux_memLp a G hac has hG i
  have hfluxD (i : Fin 2) :
      MemLp (fluxDirectionalDerivative (w k) a G Hk i) 2 μ :=
    fluxDirectionalDerivative_memLp (w k) a G Hk hac has hG hHk i
  have hterm (i : Fin 2) : HasWeakLineDerivAt μ
      (fun x ↦ fderiv ℝ χ x (w i) * flux a G i x)
      (fun x ↦ fderiv ℝ χ x (w i) *
          fluxDirectionalDerivative (w k) a G Hk i x +
        flux a G i x *
          fderiv ℝ (fun y ↦ fderiv ℝ χ y (w i)) x (w k)) (w k) := by
    have hfd := flux_hasWeakLineDerivAt (w k) a G Hk hac has hG hHk hGweak i
    exact ChartLocalH2.hasWeakLineDerivAt_mul_smooth_of_memLp hfd
      (hflux i) (hfluxD i) (contDiff_fderiv_apply hχ (w i))
  have htermLp (i : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ χ x (w i) * flux a G i x) 2 μ :=
    multiplier_memLp (hflux i) (contDiff_fderiv_apply hχ (w i))
      (hχc.fderiv_apply (𝕜 := ℝ) (w i))
  have htermDLp (i : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ χ x (w i) *
          fluxDirectionalDerivative (w k) a G Hk i x +
        flux a G i x *
          fderiv ℝ (fun y ↦ fderiv ℝ χ y (w i)) x (w k)) 2 μ := by
    apply MemLp.add
    · exact multiplier_memLp (hfluxD i) (contDiff_fderiv_apply hχ (w i))
        (hχc.fderiv_apply (𝕜 := ℝ) (w i))
    · exact ChartLocalH2.memLp_mul_fderiv_of_contDiff_compact (hflux i)
        (contDiff_fderiv_apply hχ (w i))
        (hχc.fderiv_apply (𝕜 := ℝ) (w i)) (w k)
  have hsum := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp
    (hterm 0) (hterm 1) (htermLp 0) (htermLp 1)
      (htermDLp 0) (htermDLp 1)
  have hsumLp := (htermLp 0).add (htermLp 1)
  have hsumDLp := (htermDLp 0).add (htermDLp 1)
  have hneg := hsum.const_mul (-1)
  have hfinal := ChartLocalH2.hasWeakLineDerivAt_add_of_memLp hbase hneg
    hbaseLp (hsumLp.const_mul (-1)) hbaseDLp (hsumDLp.const_mul (-1))
  have hsource : MemLp (source χ r a G w) 2 μ :=
    source_memLp χ r a G w hχ hχc hac has hr hG
  have hderivative : MemLp (derivative χ r R a G Hk w k) 2 μ := by
    apply (hbaseDLp.add (hsumDLp.const_mul (-1))).ae_eq
    exact Filter.Eventually.of_forall fun x ↦ by
      simp only [derivative, Fin.sum_univ_two, Pi.add_apply]
      ring
  refine ⟨hsource, hderivative, ?_⟩
  apply hfinal.congr
  · exact Filter.Eventually.of_forall fun x ↦ by
      simp only [source, Fin.sum_univ_two]
      ring
  · exact Filter.Eventually.of_forall fun x ↦ by
      simp only [derivative, Fin.sum_univ_two]
      ring

end SteklovLean.VariableEllipticCutoffSource

/-- info: 'SteklovLean.VariableEllipticCutoffSource.source_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSource.source_memLp

/-- info: 'SteklovLean.VariableEllipticCutoffSource.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSource.equation

/-- info: 'SteklovLean.VariableEllipticCutoffSource.derivative_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSource.derivative_memLp

/-- info: 'SteklovLean.VariableEllipticCutoffSource.hasWeakLineDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSource.hasWeakLineDerivAt

/-- info: 'SteklovLean.VariableEllipticCutoffSource.source_hasWeakLineDerivAt_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticCutoffSource.source_hasWeakLineDerivAt_of_local
