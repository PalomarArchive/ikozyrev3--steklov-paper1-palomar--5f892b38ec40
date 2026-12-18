module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.SobolevW12
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-!
# The honest frontier of `W^{1,2}_δ`: is the completion a space of functions?

`SteklovLean.SobolevW12` builds `W12` as a completion and a continuous `inclusionW12 : W12 →L L²_δ`,
and records that nothing there proves the inclusion INJECTIVE — i.e. nothing says the abstract
completion consists of honest functions.  This file settles that question in the two ways it can
be settled: abstractly, by an equivalence, and concretely, on the witness `Set.Icc (0:ℝ) 1`.

## What is proved

1. **The frontier, named** (§1).  `GradClosable` is the classical closability of the gradient: a
   `W^{1,2}_δ`-Cauchy sequence of `C¹` functions that tends to `0` in `L²_δ` has gradient term
   tending to `0`.  `injective_inclusionW12_iff_gradClosable` proves `inclusionW12` injective
   **iff** the gradient is closable, both directions.  So the gap is not an artefact of the
   Meyers–Serrin route: it is exactly the classical analytic question.

2. **`|df|_g` is an honest derivative** (§2).  On the witness the fibre is one-dimensional, so the
   canonical unit field `Xc` spans it (`exists_smul_Xc`) and equals Mathlib's `oneTangentSpaceIcc`
   (`one_eq_Xc` — proved, since the coordinate function is `Subtype.val`).  Hence
   `dfNorm_eq_abs_sderiv : |df|_g = |sderiv f|` for a SIGNED derivative `sderiv`, which is
   continuous (`continuous_sderiv`) and, at interior points, is the ordinary derivative of the
   pullback of `f` to the line (`hasDerivAt_pull`, through Mathlib's
   `mfderivWithin_comp_projIcc_one`).  The sign matters: the `W^{1,2}` norm only sees `|df|_g`,
   and integration by parts needs the sign back.

3. **The Riemannian measure of the witness is Lebesgue** (§2.4).  `map_val_νIcc`: the measure
   built chart by chart out of a metric on the tangent bundle pushes forward, under the inclusion
   `Icc 0 1 → ℝ`, to Lebesgue measure restricted to `[0,1]` — exactly.  Earlier files only bounded
   it from one side.  `eLpNorm_pull` turns integrals over the manifold into integrals over `[0,1]`.

4. **Closability on the line** (§3).  `closable_line`: if `Fₙ → 0` in `L²` and their derivatives
   `Hₙ → G` in `L²`, then `G = 0`.  Stated for functions on `ℝ`, no manifold in sight; proved by
   integrating by parts against a test function supported in an interval strictly inside `(0,1)`,
   passing to the limit in the `L²` pairing, and applying Mathlib's fundamental lemma of the
   calculus of variations.

5. **The verdict on the witness** (§4).  `gradClosable_witness` and
   `injective_inclusionW12_witness`: for `ρ ≡ 1` on `Icc 0 1` and EVERY `δ`, the gradient is
   closable and `W^{1,2}_δ ↪ L²_δ` is injective.  So on the witness the completion really is a
   space of functions, and `SobolevW12`'s warning that "downstream work must not assume its
   elements are honest classes" is lifted there.

6. **The carrier is the intended class** (§5).  `SobolevW12` had to define its carrier through a
   continuous representing vector field rather than through `C¹`, and recorded that it might
   therefore be a PROPER subset of `C¹ ∩ W^{1,2}_δ`.  On the witness the two coincide:
   `hasContGrad_iff_contMDiff` (both directions, through `derivWithin` of the pullback and
   Mathlib's `contDiffOn_one_iff_derivWithin`), whence `mem_C1d_iff`.  So the completion there is
   not the closure of something smaller than intended.

7. **The identification** (§6).  On the witness the image of `W^{1,2}_δ` in `L²_δ` is EXACTLY the
   set of primitives of `L²` densities — the classical `H¹([0,1])`.  Both inclusions are proved:
   `exists_prim_of_W12` (every element of the completion satisfies Newton–Leibniz with an `L²`
   density) and `exists_W12_of_prim` (every such primitive comes from the completion, by
   approximating the DENSITY by bounded continuous functions and integrating — no mollifier is
   needed in dimension one), combined in `mem_range_incl_iff`.  That is Meyers–Serrin `H = W` for
   the witness, with no weak derivative anywhere in the statement or the proof.

## Injectivity in general — no longer open

This file used to record injectivity in general as an open point, on the ground that it needs an
integration-by-parts identity on a manifold.  **That is out of date: it is now proved.**  §1
reduces injectivity to closability of the gradient, and `SteklovLean.ClosableManifold` discharges
closability on *any* Riemannian manifold carrying a continuous strictly positive weight
(`ClosableManifold.gradClosable`), whence `ClosableManifold.injective_inclusionW12`.  No
divergence theorem was needed: the argument reads `|∇fₙ|` as a *scalar* and works chart by chart,
where the components of `df` are ordinary partial derivatives and the Euclidean closability of
`SteklovLean.EuclideanClosable` applies.  What §4 below still does is settle the same statement on
the witness *directly*, which is worth keeping as an independent check.

## What is NOT proved

* **Density (`H = W`) on a general manifold.**  §6 settles it on the witness, by identifying the
  image with a concrete function space rather than by producing weak derivatives.  In general the
  identification is still out of reach: Mathlib has no weak derivative on a manifold, no cotangent
  bundle, and no Bochner `L^p` of bundle sections.
* **`ContMDiff → HasContGrad` on a general manifold.**  §5 settles it on the witness; in general
  it still waits on continuity of `mvfderiv` as a bundle section, which Mathlib does not have.
* The witness is one-dimensional, and §2 uses that: `exists_smul_Xc` is where dimension one is
  spent.  The measure and the analysis are dimension-honest, but the identification of `|df|_g`
  with a scalar derivative is not.
-/
open MeasureTheory Filter SteklovLean.Pointwise Bundle
open scoped ENNReal Manifold RealInnerProductSpace Topology ContDiff

noncomputable section

namespace SteklovLean.MS

/-! ## 1. Closability of the gradient, and what it is worth -/

section Abstract

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

/-- **Closability of the gradient.**  If a sequence of `C¹` functions is Cauchy for the
`W^{1,2}_δ` norm and tends to `0` in `L²_δ`, then its gradient term tends to `0` too.

Equivalently: the gradient, as an operator defined on the `C¹` functions, has a closed graph.
This is the analytic content of "the completion consists of honest functions", and
`injective_inclusionW12_iff_gradClosable` says exactly that. -/
def GradClosable : Prop :=
  ∀ v : ℕ → C1dT I μ b rho δ, CauchySeq v →
    Tendsto (fun n ↦ aTerm I μ b rho δ (C1dT.fn I μ b rho δ (v n))) atTop (𝓝 0) →
    Tendsto (fun n ↦ bTerm I μ b rho δ (C1dT.fn I μ b rho δ (v n))) atTop (𝓝 0)

/-- `b ≤ √(a² + b²)`: the gradient term is dominated by the full norm. -/
theorem l2pair_le_right {a c : ℝ} (hc : 0 ≤ c) : c ≤ Real.sqrt (a * a + c * c) := by
  rw [show a * a + c * c = c * c + a * a by ring]
  exact l2pair_le_left hc

/-- the `L²_δ` norm of the image of a carrier element is its `a`-term -/
theorem norm_inclusionW12_coe (v : C1dT I μ b rho δ) :
    ‖inclusionW12 I μ b rho δ (v : W12 I μ b rho δ)‖
      = aTerm I μ b rho δ (C1dT.fn I μ b rho δ v) := by
  rw [inclusionW12_coe, Lp.norm_toLp]
  rfl

/-- `‖v‖ = √(a² + b²)` in the form used below -/
theorem norm_C1dT_eq_sqrt (v : C1dT I μ b rho δ) :
    ‖v‖ = Real.sqrt (aTerm I μ b rho δ (C1dT.fn I μ b rho δ v)
        * aTerm I μ b rho δ (C1dT.fn I μ b rho δ v)
      + bTerm I μ b rho δ (C1dT.fn I μ b rho δ v)
        * bTerm I μ b rho δ (C1dT.fn I μ b rho δ v)) := rfl

/-- an approximating sequence from the carrier for a given element of the completion -/
theorem exists_approx (x : W12 I μ b rho δ) :
    ∃ v : ℕ → C1dT I μ b rho δ,
      Tendsto (fun n ↦ ((v n : W12 I μ b rho δ))) atTop (𝓝 x) ∧ CauchySeq v := by
  have hmem : ∀ n : ℕ, ∃ v : C1dT I μ b rho δ,
      dist x (v : W12 I μ b rho δ) < 1 / (n + 1) := by
    intro n
    have h0 : (0:ℝ) < 1 / (n + 1) := by positivity
    exact Metric.mem_closure_range_iff.mp
      (by simpa using (UniformSpace.Completion.denseRange_coe (α := C1dT I μ b rho δ)) x) _ h0
  choose v hv using hmem
  have hdist : Tendsto (fun n : ℕ ↦ dist x ((v n : W12 I μ b rho δ))) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ (hv n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n ↦ ((v n : W12 I μ b rho δ))) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_comm] using hdist
  refine ⟨v, hlim, ?_⟩
  have hcoe : CauchySeq (fun n ↦ ((v n : W12 I μ b rho δ))) := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcoe ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hcoe ε hε
  exact ⟨N, fun m hm n hn ↦ by
    have h := hN m hm n hn
    rwa [UniformSpace.Completion.dist_eq] at h⟩

/-- **Closability implies injectivity.** -/
theorem injective_inclusionW12_of_gradClosable (hc : GradClosable I μ b rho δ) :
    Function.Injective (inclusionW12 I μ b rho δ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- an approximating sequence from the carrier
  have hmem : ∀ n : ℕ, ∃ v : C1dT I μ b rho δ,
      dist x (v : W12 I μ b rho δ) < 1 / (n + 1) := by
    intro n
    have h0 : (0:ℝ) < 1 / (n + 1) := by positivity
    exact Metric.mem_closure_range_iff.mp
      (by simpa using (UniformSpace.Completion.denseRange_coe (α := C1dT I μ b rho δ)) x) _ h0
  choose v hv using hmem
  -- it converges to `x`
  have hdist : Tendsto (fun n : ℕ ↦ dist x ((v n : W12 I μ b rho δ))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ (hv n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n ↦ ((v n : W12 I μ b rho δ))) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_comm] using hdist
  -- hence it is Cauchy, in the carrier as well as in the completion
  have hcoe : CauchySeq (fun n ↦ ((v n : W12 I μ b rho δ))) := hlim.cauchySeq
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hcoe ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcoe ε hε
    exact ⟨N, fun m hm n hn ↦ by
      have := hN m hm n hn
      rwa [UniformSpace.Completion.dist_eq] at this⟩
  -- the `a`-terms tend to zero, since the image of `x` is zero
  have ha : Tendsto (fun n ↦ aTerm I μ b rho δ (C1dT.fn I μ b rho δ (v n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ aTerm_nonneg I μ b rho δ _) (fun n ↦ ?_) hdist
    rw [← norm_inclusionW12_coe I μ b rho δ (v n)]
    have : inclusionW12 I μ b rho δ ((v n : W12 I μ b rho δ))
        = inclusionW12 I μ b rho δ ((v n : W12 I μ b rho δ) - x) := by
      rw [map_sub, hx, sub_zero]
    rw [this]
    refine le_trans (norm_inclusionW12_le I μ b rho δ _) ?_
    rw [← dist_eq_norm, dist_comm]
  -- closability gives the `b`-terms
  have hb := hc v hcauchy ha
  -- so the carrier norms tend to zero
  have hnorm : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 0) := by
    have hab : Tendsto (fun n ↦
        aTerm I μ b rho δ (C1dT.fn I μ b rho δ (v n))
            * aTerm I μ b rho δ (C1dT.fn I μ b rho δ (v n))
          + bTerm I μ b rho δ (C1dT.fn I μ b rho δ (v n))
            * bTerm I μ b rho δ (C1dT.fn I μ b rho δ (v n))) atTop (𝓝 0) := by
      simpa using (ha.mul ha).add (hb.mul hb)
    have hsq := hab.sqrt
    rw [Real.sqrt_zero] at hsq
    simpa [norm_C1dT_eq_sqrt] using hsq
  have hzero : Tendsto (fun n ↦ ((v n : W12 I μ b rho δ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [UniformSpace.Completion.norm_coe] using hnorm
  exact tendsto_nhds_unique hlim hzero

/-- **Injectivity implies closability.** -/
theorem gradClosable_of_injective_inclusionW12
    (hinj : Function.Injective (inclusionW12 I μ b rho δ)) : GradClosable I μ b rho δ := by
  intro v hv ha
  -- the sequence converges in the completion
  have hcoe : CauchySeq (fun n ↦ ((v n : W12 I μ b rho δ))) := by
    rw [Metric.cauchySeq_iff] at hv ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hv ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [UniformSpace.Completion.dist_eq]; exact hN m hm n hn⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcoe
  -- its image is the limit of the images, which is `0`
  have himg : Tendsto (fun n ↦ inclusionW12 I μ b rho δ ((v n : W12 I μ b rho δ))) atTop
      (𝓝 (inclusionW12 I μ b rho δ x)) :=
    ((inclusionW12 I μ b rho δ).continuous.tendsto x).comp hx
  have himg0 : Tendsto (fun n ↦ inclusionW12 I μ b rho δ ((v n : W12 I μ b rho δ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inclusionW12_coe] using ha
  have hx0 : x = 0 := hinj (by rw [tendsto_nhds_unique himg himg0, map_zero])
  -- hence the norms tend to zero, and the `b`-term is dominated by the norm
  have hnorm : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ‖(v n : W12 I μ b rho δ)‖) atTop (𝓝 0) := by
      rw [← norm_zero (E := W12 I μ b rho δ), ← hx0]
      exact (continuous_norm.tendsto x).comp hx
    simpa only [UniformSpace.Completion.norm_coe] using h1
  refine squeeze_zero (fun n ↦ bTerm_nonneg I μ b rho δ _) (fun n ↦ ?_) hnorm
  rw [norm_C1dT_eq_sqrt]
  exact l2pair_le_right (bTerm_nonneg I μ b rho δ _)

/-- **The frontier, named.**  The completion `W^{1,2}_δ` consists of honest functions — i.e. the
canonical map to `L²_δ` is injective — exactly when the gradient is closable.  Neither side is
free: this is the classical analytic question, not a defect of the construction. -/
theorem injective_inclusionW12_iff_gradClosable :
    Function.Injective (inclusionW12 I μ b rho δ) ↔ GradClosable I μ b rho δ :=
  ⟨gradClosable_of_injective_inclusionW12 I μ b rho δ,
    injective_inclusionW12_of_gradClosable I μ b rho δ⟩

end Abstract

/-! ## 2. The witness `Set.Icc (0:ℝ) 1`: the differential IS an honest derivative

On the two-chart witness the fibre is one-dimensional, so the canonical unit field `Xc` of
`SobolevW12` spans it, and `|df|_g` is the absolute value of a SIGNED derivative `sderiv`.  That
signed derivative is then identified with the ordinary derivative of the pullback of `f` to the
real line, through Mathlib's `mfderivWithin_comp_projIcc_one`.  Both steps are needed: the first
because the `W^{1,2}` norm only ever sees `|df|_g`, the second because the analysis (integration
by parts) lives on the line. -/

namespace Icc

open REF SteklovLean.Pointwise.Icc

attribute [local instance] REF.RBstd

set_option backward.isDefEq.respectTransparency false

/-! ### 2.1 One dimension: `Xc` is a unit vector, and it spans -/

/-- a fibre vector, read in the model space.  `TangentSpace I p` is definitionally `E₁`, but the
elaborator will not apply a term of the former as a function, so the reading has to be named. -/
def fib {p : REF.MI} (w : TangentSpace (𝓡∂ 1) p) : REF.E1 := w

/-- every vector of the model space is a multiple of `e₀` -/
theorem eq_smul_e0 (v : REF.E1) : v = (v 0) • e0 := by
  ext i
  fin_cases i
  simp [e0]

/-- **`|Xc| = 1`.**  It is the gradient of the coordinate function, whose `|df|_g` is `1`. -/
theorem norm_Xc (p : REF.MI) : ‖Xc p‖ = 1 := by
  rw [← dfNorm_eq_of_representative (𝓡∂ 1) (X := Xc) (mvfderiv_coord p)]
  exact dfNorm_coord p

/-- **`Xc p` spans the fibre.**  This is where one dimension enters. -/
theorem exists_smul_Xc {p : REF.MI} (w : TangentSpace (𝓡∂ 1) p) : ∃ c : ℝ, w = c • Xc p := by
  by_cases h : (p:ℝ) < 1
  · refine ⟨fib w 0, ?_⟩
    have hX : Xc p = (e0 : REF.E1) := by simp only [Xc, ite_eq_left h]
    rw [hX]
    exact eq_smul_e0 (fib w)
  · refine ⟨-(fib w 0), ?_⟩
    have hX : Xc p = (-e0 : REF.E1) := by simp only [Xc, ite_eq_right h]
    rw [hX, smul_neg, neg_smul, neg_neg]
    exact eq_smul_e0 (fib w)

/-- **`Xc` IS Mathlib's canonical unit tangent vector of the `Icc` manifold.**  Both point "to the
right"; the sign flip of `Xc` at `⊤` is exactly the orientation reversal of the right chart, and
Mathlib's `oneTangentSpaceIcc` flips with it. -/
theorem one_eq_Xc (p : REF.MI) : (1 : TangentSpace (𝓡∂ 1) p) = Xc p := by
  have hone : (⟪Xc p, (1 : TangentSpace (𝓡∂ 1) p)⟫ : ℝ) = 1 := by
    rw [← mvfderiv_coord p, mvfderiv_eq_mfderiv]
    exact mfderiv_subtypeVal_Icc_one p
  rw [inner_fibre] at hone
  have hsplit : fib (1 : TangentSpace (𝓡∂ 1) p) = (fib (1 : TangentSpace (𝓡∂ 1) p) 0) • e0 :=
    eq_smul_e0 _
  by_cases h : (p:ℝ) < 1
  · have hX : Xc p = (e0 : REF.E1) := by simp only [Xc, ite_eq_left h]
    rw [hX, inner_e0] at hone
    have hc : fib (1 : TangentSpace (𝓡∂ 1) p) 0 = 1 := hone
    show fib (1 : TangentSpace (𝓡∂ 1) p) = (Xc p : REF.E1)
    rw [hX, hsplit, hc, one_smul]
  · have hX : Xc p = (-e0 : REF.E1) := by simp only [Xc, ite_eq_right h]
    rw [hX, inner_neg_left, inner_e0] at hone
    have hc' : -(fib (1 : TangentSpace (𝓡∂ 1) p) 0) = 1 := hone
    have hc : fib (1 : TangentSpace (𝓡∂ 1) p) 0 = -1 := by linarith
    show fib (1 : TangentSpace (𝓡∂ 1) p) = (Xc p : REF.E1)
    rw [hX, hsplit, hc, neg_one_smul]

/-! ### 2.2 The signed derivative -/

/-- the derivative of `f` along the canonical unit field: a SIGNED scalar, unlike `dfNorm`. -/
def sderiv (f : REF.MI → ℝ) (p : REF.MI) : ℝ := mvfderiv (𝓡∂ 1) f p (Xc p)

theorem mvfderiv_eq_mfderiv' (f : REF.MI → ℝ) (p : REF.MI) (w : TangentSpace (𝓡∂ 1) p) :
    mvfderiv (𝓡∂ 1) f p w = (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f p) w := rfl

/-- **`|df|_g = |f'|`.**  The `W^{1,2}` gradient slot measures the absolute value of `sderiv`. -/
theorem dfNorm_eq_abs_sderiv (f : REF.MI → ℝ) (p : REF.MI) :
    dfNorm (𝓡∂ 1) f p = |sderiv f p| := by
  have hle : ‖mvfderiv (𝓡∂ 1) f p‖ ≤ |sderiv f p| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) (fun w ↦ ?_)
    obtain ⟨c, rfl⟩ := exists_smul_Xc w
    rw [map_smul, norm_smul, norm_smul, norm_Xc, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_of_eq (mul_comm _ _)
  have hge : |sderiv f p| ≤ ‖mvfderiv (𝓡∂ 1) f p‖ := by
    have h := (mvfderiv (𝓡∂ 1) f p).le_opNorm (Xc p)
    rwa [norm_Xc, mul_one, Real.norm_eq_abs] at h
  exact le_antisymm hle hge

theorem sderiv_sub {f g : REF.MI → ℝ} {p : REF.MI}
    (hf : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) f p) (hg : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) g p) :
    sderiv (f - g) p = sderiv f p - sderiv g p := by
  unfold sderiv
  rw [mvfderiv_sub hf hg]
  rfl

/-- **`sderiv` is continuous** for a function with a continuous gradient field.  Note that only
`|sderiv|` was known to be continuous before: `dfNorm` loses the sign, and the sign is what the
integration by parts below needs. -/
theorem continuous_sderiv {f : REF.MI → ℝ} (hf : HasContGrad (𝓡∂ 1) f) :
    Continuous (sderiv f) := by
  obtain ⟨-, X, hXc, hXr⟩ := hf
  have h1 : Continuous (fun p : REF.MI ↦ (⟪X p, Xc p⟫ : ℝ)) := hXc.inner_bundle continuous_Xc
  exact h1.congr (fun p ↦ (hXr p (Xc p)).symm)

/-! ### 2.3 The pullback to the line, and its derivative -/

/-- `f`, pulled back to the real line by the projection `ℝ → Icc 0 1` -/
def pull (f : REF.MI → ℝ) : ℝ → ℝ := f ∘ Set.projIcc (0:ℝ) 1 zero_le_one

theorem pull_apply (f : REF.MI → ℝ) (t : ℝ) :
    pull f t = f (Set.projIcc (0:ℝ) 1 zero_le_one t) := rfl

theorem coe_projIcc_of_mem {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ((Set.projIcc (0:ℝ) 1 zero_le_one t : REF.MI) : ℝ) = t := by
  rw [Set.projIcc_of_mem _ (Set.mem_Icc.2 ⟨ht.1.le, ht.2.le⟩)]

/-- **The bridge.**  At an interior point the pullback is differentiable in the ordinary sense,
with derivative the signed manifold derivative. -/
theorem hasDerivAt_pull {f : REF.MI → ℝ} (hf : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ) f)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (pull f) (sderiv f (Set.projIcc (0:ℝ) 1 zero_le_one t)) t := by
  have hpt : ((Set.projIcc (0:ℝ) 1 zero_le_one t : REF.MI) : ℝ) = t := coe_projIcc_of_mem ht
  have hnhds : Set.Icc (0:ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  -- differentiability at an interior point
  have hmw : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (pull f) (Set.Icc 0 1)
      ((Set.projIcc (0:ℝ) 1 zero_le_one t : REF.MI) : ℝ) :=
    mdifferentiableWithinAt_comp_projIcc_iff.2 (hf _)
  rw [hpt] at hmw
  have hdw : DifferentiableWithinAt ℝ (pull f) (Set.Icc 0 1) t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1 hmw
  have hd : DifferentiableAt ℝ (pull f) t := hdw.differentiableAt hnhds
  -- and the derivative is the manifold one
  have hval : deriv (pull f) t = sderiv f (Set.projIcc (0:ℝ) 1 zero_le_one t) := by
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (pull f) (Set.Icc 0 1)
          ((Set.projIcc (0:ℝ) 1 zero_le_one t : REF.MI) : ℝ) 1
        = mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f (Set.projIcc (0:ℝ) 1 zero_le_one t) 1 :=
      mfderivWithin_comp_projIcc_one
    rw [hpt, mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhds hnhds] at h1
    calc deriv (pull f) t
        = (fderiv ℝ (pull f) t) (1 : TangentSpace 𝓘(ℝ, ℝ) t) := rfl
      _ = (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f (Set.projIcc (0:ℝ) 1 zero_le_one t))
            (1 : TangentSpace (𝓡∂ 1) (Set.projIcc (0:ℝ) 1 zero_le_one t)) := h1
      _ = (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f (Set.projIcc (0:ℝ) 1 zero_le_one t))
            (Xc (Set.projIcc (0:ℝ) 1 zero_le_one t)) := by rw [one_eq_Xc]
      _ = sderiv f (Set.projIcc (0:ℝ) 1 zero_le_one t) := rfl
  rw [← hval]
  exact hd.hasDerivAt

/-! ### 2.4 The Riemannian measure of the witness IS Lebesgue

`WeightedL2` and `SobolevObstruction` only ever bounded `νIcc` from one side (enough to know a
weight blows up).  The analysis below needs the exact statement, and it is worth having on its own:
the measure this package builds chart by chart on `Icc 0 1`, from a metric on the tangent bundle,
is the restriction of Lebesgue measure — no constant, no correction. -/

/-- the model-space picture of the line -/
def emb : ℝ → REF.E1 := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

theorem emb_apply_zero (t : ℝ) : emb t 0 = t := rfl

theorem measurable_coord : Measurable (fun v : REF.E1 ↦ v 0) :=
  (@PiLp.continuous_apply 2 (Fin 1) (fun _ ↦ ℝ) _ 0).measurable

/-- in one dimension the embedding is onto, so its images are coordinate preimages -/
theorem emb_image (B : Set ℝ) : emb '' B = (fun v : REF.E1 ↦ v 0) ⁻¹' B := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hv
    refine ⟨v 0, hv, ?_⟩
    ext i
    fin_cases i
    rfl

theorem emb_injective : Function.Injective emb := fun _ _ hst ↦ congrArg (fun v : REF.E1 ↦ v 0) hst

theorem measurableSet_emb_image {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet (emb '' B) := by
  rw [emb_image]
  exact measurable_coord hB

theorem measurePreserving_emb : MeasurePreserving emb volume volume := by
  have h1 : MeasurePreserving (⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm)
      (volume : Measure ℝ) (volume : Measure (Fin 1 → ℝ)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have h2 : MeasurePreserving (WithLp.toLp 2 : (Fin 1 → ℝ) → REF.E1) volume volume :=
    PiLp.volume_preserving_toLp (Fin 1)
  have heq : emb
      = (WithLp.toLp 2 : (Fin 1 → ℝ) → REF.E1) ∘ ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm := rfl
  rw [heq]
  exact h2.comp h1

theorem volume_emb_image {B : Set ℝ} (hB : MeasurableSet B) : volume (emb '' B) = volume B := by
  have h := measurePreserving_emb.measure_preimage (measurableSet_emb_image hB).nullMeasurableSet
  rw [Set.preimage_image_eq B emb_injective] at h
  exact h.symm

theorem mem_Lsrc_iff {p : REF.MI} : p ∈ RefIcc.Lsrc ↔ (p:ℝ) < 1 := by
  rw [RefIcc.Lsrc, SteklovLean.chart_bot]
  exact Iff.rfl

theorem νIcc_singleton_top : νIcc {(⊤ : REF.MI)} = 0 := by
  have hsub : ({(⊤ : REF.MI)} : Set REF.MI)
      ⊆ (chartAt (EuclideanHalfSpace 1) (⊤ : REF.MI)).source := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [SteklovLean.chart_top]
    show (0:ℝ) < ((⊤ : REF.MI) : ℝ)
    norm_num
  rw [νIcc_apply (⊤ : REF.MI) _ (measurableSet_singleton _) hsub, Set.image_singleton,
    setLIntegral_measure_zero _ _ (measure_singleton _)]

theorem measurableEmbedding_val : MeasurableEmbedding (fun p : REF.MI ↦ (p:ℝ)) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

/-- on the left chart source, the Riemannian measure is the Lebesgue measure of the image -/
theorem νIcc_eq_volume_image {A : Set REF.MI} (hA : MeasurableSet A) (hsub : A ⊆ RefIcc.Lsrc) :
    νIcc A = volume ((fun p : REF.MI ↦ (p:ℝ)) '' A) := by
  rw [νIcc_of_subset A hA hsub]
  have himg : extChartAt (𝓡∂ 1) (⊥ : REF.MI) '' A = emb '' ((fun p : REF.MI ↦ (p:ℝ)) '' A) := by
    rw [Set.image_image]
    exact Set.image_congr (fun p _ ↦ RefIcc.extL (⊥ : REF.MI) (by norm_num) p)
  rw [himg, volume_emb_image (measurableEmbedding_val.measurableSet_image.2 hA)]

/-- **The Riemannian measure of `Icc 0 1` is Lebesgue.** -/
theorem map_val_νIcc :
    Measure.map (fun p : REF.MI ↦ (p:ℝ)) νIcc = volume.restrict (Set.Icc (0:ℝ) 1) := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs, Measure.restrict_apply hs]
  have hA : MeasurableSet ((fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s) := measurable_subtype_coe hs
  have hAL : MeasurableSet (((fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s) ∩ RefIcc.Lsrc) :=
    hA.inter RefIcc.isOpen_Lsrc.measurableSet
  -- the right endpoint carries no mass, so it may be discarded
  have hsplit : νIcc ((fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s)
      = νIcc (((fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s) ∩ RefIcc.Lsrc) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hsub : (fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s
        ⊆ (((fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s) ∩ RefIcc.Lsrc) ∪ {(⊤ : REF.MI)} := by
      intro p hp
      by_cases h : (p:ℝ) < 1
      · exact Or.inl ⟨hp, mem_Lsrc_iff.2 h⟩
      · exact Or.inr (by rw [Set.mem_singleton_iff]; exact eq_top_of_one_le (not_lt.mp h))
    calc νIcc ((fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s)
        ≤ νIcc ((((fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s) ∩ RefIcc.Lsrc) ∪ {(⊤ : REF.MI)}) :=
          measure_mono hsub
      _ ≤ νIcc (((fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s) ∩ RefIcc.Lsrc) + νIcc {(⊤ : REF.MI)} :=
          measure_union_le _ _
      _ = νIcc (((fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s) ∩ RefIcc.Lsrc) := by
          rw [νIcc_singleton_top, add_zero]
  rw [hsplit, νIcc_eq_volume_image hAL Set.inter_subset_right]
  have himg : (fun p : REF.MI ↦ (p:ℝ)) '' (((fun p : REF.MI ↦ (p:ℝ)) ⁻¹' s) ∩ RefIcc.Lsrc)
      = s ∩ Set.Ico 0 1 := by
    ext t
    constructor
    · rintro ⟨p, ⟨hps, hpL⟩, rfl⟩
      exact ⟨hps, ⟨p.2.1, mem_Lsrc_iff.1 hpL⟩⟩
    · rintro ⟨hts, ht0, ht1⟩
      exact ⟨⟨t, ⟨ht0, ht1.le⟩⟩, ⟨hts, mem_Lsrc_iff.2 ht1⟩, rfl⟩
  rw [himg]
  apply measure_congr
  filter_upwards [Ico_ae_eq_Icc (a := (0 : ℝ)) (b := 1)] with t ht
  exact propext (and_congr_right (fun _ => Iff.of_eq ht))

theorem measurePreserving_val :
    MeasurePreserving (fun p : REF.MI ↦ (p:ℝ)) νIcc (volume.restrict (Set.Icc (0:ℝ) 1)) :=
  ⟨measurable_subtype_coe, map_val_νIcc⟩

theorem pull_comp_val (g : REF.MI → ℝ) : (pull g) ∘ (fun p : REF.MI ↦ (p:ℝ)) = g := by
  funext p
  show g (Set.projIcc (0:ℝ) 1 zero_le_one (p:ℝ)) = g p
  rw [Set.projIcc_val]

/-- **the transfer of the `L²` seminorm**: on the witness, an integral over the manifold is an
integral over `[0,1]` of the pullback -/
theorem eLpNorm_pull (g : REF.MI → ℝ)
    (hg : AEStronglyMeasurable (pull g) (volume.restrict (Set.Icc (0:ℝ) 1))) :
    eLpNorm g 2 νIcc = eLpNorm (pull g) 2 (volume.restrict (Set.Icc (0:ℝ) 1)) := by
  have h := eLpNorm_comp_measurePreserving (g := pull g) (p := 2) hg measurePreserving_val
  rwa [pull_comp_val g] at h

end Icc

/-! ## 3. The analytic heart: on the line, the derivative is closable

Everything above is bookkeeping; this is the theorem.  If `Fₙ → 0` in `L²` and the derivatives
`Fₙ' = Hₙ` converge in `L²` to `G`, then `G = 0`.  The proof is the classical one — integrate by
parts against a test function, pass to the limit, and apply the fundamental lemma of the calculus
of variations — and it is stated for functions on `ℝ`, with no manifold in sight. -/

section Line

/-- the witness measure, read on the line -/
abbrev μI : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

instance instIsFiniteMeasureMuI : IsFiniteMeasure μI :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

/-- the `L²` pairing of two `Lp` classes is the integral of the product -/
theorem inner_toLp {u w : ℝ → ℝ} (hu : MemLp u 2 μI) (hw : MemLp w 2 μI) :
    (inner ℝ (hu.toLp u) (hw.toLp w) : ℝ) = ∫ x, u x * w x ∂μI := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hw.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2]
  simp [RCLike.inner_apply, mul_comm]

/-- **Closability, on the line.** -/
theorem closable_line {F H : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hFcont : ∀ n, Continuous (F n)) (hHcont : ∀ n, Continuous (H n))
    (hderiv : ∀ n, ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (F n) (H n t) t)
    (hFmem : ∀ n, MemLp (F n) 2 μI) (hHmem : ∀ n, MemLp (H n) 2 μI) (hGmem : MemLp G 2 μI)
    (hF0 : Tendsto (fun n ↦ (eLpNorm (F n) 2 μI).toReal) atTop (𝓝 0))
    (hHG : Tendsto (fun n ↦ (eLpNorm (H n - G) 2 μI).toReal) atTop (𝓝 0)) :
    G =ᵐ[μI] 0 := by
  -- the `Lp` pictures of the hypotheses
  have hHn : Tendsto (fun n ↦ (hHmem n).toLp (H n)) atTop (𝓝 (hGmem.toLp G)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hHG.congr (fun n ↦ ?_)
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
  have hFn : Tendsto (fun n ↦ (hFmem n).toLp (F n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hF0.congr (fun n ↦ (Lp.norm_toLp _ _).symm)
  -- the test-function identity
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (0:ℝ) 1 →
      ∫ x, φ x • G x ∂(volume : Measure ℝ) = 0 := by
    intro φ hφ hφc hφs
    have hφcont : Continuous φ := hφ.continuous
    have hdφcont : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hzero : ∀ x ∉ tsupport φ, φ x = 0 ∧ deriv φ x = 0 := by
      intro x hx
      refine ⟨image_eq_zero_of_notMem_tsupport hx, ?_⟩
      by_contra hne
      exact hx (support_deriv_subset (by simpa [Function.mem_support] using hne))
    have hφmem : MemLp φ 2 μI := hφcont.memLp_of_hasCompactSupport hφc
    have hdφmem : MemLp (deriv φ) 2 μI := hdφcont.memLp_of_hasCompactSupport hφc.deriv
    -- restricting the ambient integral to `[0,1]` changes nothing
    have hrestr : ∀ g : ℝ → ℝ, ∫ x, φ x * g x ∂(volume : Measure ℝ) = ∫ x, φ x * g x ∂μI := by
      intro g
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (0:ℝ) 1)
        (fun x hx ↦ ?_)).symm
      rw [(hzero x (fun hxK ↦ hx (Set.mem_Icc_of_Ioo (hφs hxK)))).1, zero_mul]
    have hrestr' : ∀ g : ℝ → ℝ,
        ∫ x, deriv φ x * g x ∂(volume : Measure ℝ) = ∫ x, deriv φ x * g x ∂μI := by
      intro g
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (0:ℝ) 1)
        (fun x hx ↦ ?_)).symm
      rw [(hzero x (fun hxK ↦ hx (Set.mem_Icc_of_Ioo (hφs hxK)))).2, zero_mul]
    -- an interval strictly inside `(0,1)` carrying the whole support
    rcases Set.eq_empty_or_nonempty (tsupport φ) with hK | hK
    · have hφ0 : φ = 0 := funext fun x ↦
        image_eq_zero_of_notMem_tsupport (by rw [hK]; exact Set.notMem_empty x)
      simp [hφ0]
    obtain ⟨a, b, hab, ha0, hb1, hKsub⟩ :
        ∃ a b : ℝ, a < b ∧ 0 < a ∧ b < 1 ∧ tsupport φ ⊆ Set.Ioo a b := by
      have hKc : IsCompact (tsupport φ) := hφc
      have hinf : sInf (tsupport φ) ∈ tsupport φ := hKc.sInf_mem hK
      have hsup : sSup (tsupport φ) ∈ tsupport φ := hKc.sSup_mem hK
      have h0 : 0 < sInf (tsupport φ) := (hφs hinf).1
      have h1 : sSup (tsupport φ) < 1 := (hφs hsup).2
      have hle : sInf (tsupport φ) ≤ sSup (tsupport φ) := le_csSup hKc.bddAbove hinf
      refine ⟨sInf (tsupport φ) / 2, (sSup (tsupport φ) + 1) / 2, by linarith, by linarith,
        by linarith, fun t ht ↦ ⟨?_, ?_⟩⟩
      · have := csInf_le hKc.bddBelow ht; linarith
      · have := le_csSup hKc.bddAbove ht; linarith
    have hIccsub : Set.Icc a b ⊆ Set.Ioo (0:ℝ) 1 :=
      fun t ht ↦ ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb1⟩
    have hφa : φ a = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ absurd (hKsub h).1 (lt_irrefl a))
    have hφb : φ b = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ absurd (hKsub h).2 (lt_irrefl b))
    -- integration by parts, one `n` at a time
    have hIBP : ∀ n, ∫ x, φ x * H n x ∂μI = -∫ x, deriv φ x * F n x ∂μI := by
      intro n
      have hcompl : ∀ x ∉ Set.Ioc a b, φ x = 0 ∧ deriv φ x = 0 := fun x hx ↦
        hzero x (fun hxK ↦ hx (Set.Ioo_subset_Ioc_self (hKsub hxK)))
      have e1 : ∫ x in a..b, H n x * φ x = ∫ x, φ x * H n x ∂(volume : Measure ℝ) := by
        rw [intervalIntegral.integral_of_le hab.le,
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun x hx ↦ by rw [(hcompl x hx).1, mul_zero])]
        exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
      have e2 : ∫ x in a..b, F n x * deriv φ x = ∫ x, deriv φ x * F n x ∂(volume : Measure ℝ) := by
        rw [intervalIntegral.integral_of_le hab.le,
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun x hx ↦ by rw [(hcompl x hx).2, mul_zero])]
        exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
      have hparts : ∫ x in a..b, F n x * deriv φ x
          = F n b * φ b - F n a * φ a - ∫ x in a..b, H n x * φ x := by
        refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
          (hFcont n).continuousOn hφcont.continuousOn (fun x hx ↦ ?_) (fun x hx ↦ ?_)
          ((hHcont n).intervalIntegrable a b) (hdφcont.intervalIntegrable a b)
        · rw [min_eq_left hab.le, max_eq_right hab.le] at hx
          exact hderiv n x (hIccsub (Set.mem_Icc_of_Ioo hx))
        · exact (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
      rw [← hrestr, ← hrestr', ← e1, ← e2, hparts, hφa, hφb]
      ring
    -- pass to the limit in the pairing
    have hlim1 : Tendsto (fun n ↦ ∫ x, φ x * H n x ∂μI) atTop (𝓝 (∫ x, φ x * G x ∂μI)) := by
      have h : Tendsto (fun n ↦ (inner ℝ (hφmem.toLp φ) ((hHmem n).toLp (H n)) : ℝ)) atTop
          (𝓝 (inner ℝ (hφmem.toLp φ) (hGmem.toLp G) : ℝ)) :=
        Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds hHn
      simpa only [inner_toLp] using h
    have hlim2 : Tendsto (fun n ↦ ∫ x, deriv φ x * F n x ∂μI) atTop (𝓝 0) := by
      have h : Tendsto (fun n ↦ (inner ℝ (hdφmem.toLp (deriv φ)) ((hFmem n).toLp (F n)) : ℝ)) atTop
          (𝓝 (inner ℝ (hdφmem.toLp (deriv φ)) (0 : Lp ℝ 2 μI) : ℝ)) :=
        Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds hFn
      rw [inner_zero_right] at h
      exact h.congr (fun n ↦ inner_toLp _ _)
    have hlim3 : Tendsto (fun n ↦ ∫ x, φ x * H n x ∂μI) atTop (𝓝 0) := by
      have h := hlim2.neg
      rw [neg_zero] at h
      exact h.congr (fun n ↦ (hIBP n).symm)
    have hGpair : ∫ x, φ x * G x ∂μI = 0 := by
      have := tendsto_nhds_unique hlim1 hlim3
      simpa using this
    calc ∫ x, φ x • G x ∂(volume : Measure ℝ) = ∫ x, φ x * G x ∂(volume : Measure ℝ) := by
          simp [smul_eq_mul]
      _ = ∫ x, φ x * G x ∂μI := hrestr G
      _ = 0 := hGpair
  -- the fundamental lemma of the calculus of variations
  have hint : IntegrableOn G (Set.Icc (0:ℝ) 1) volume := hGmem.integrable (by norm_num)
  have hloc : LocallyIntegrableOn G (Set.Ioo (0:ℝ) 1) volume :=
    (hint.mono_set Set.Ioo_subset_Icc_self).locallyIntegrableOn
  have hae := (isOpen_Ioo (a := (0:ℝ)) (b := 1)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hloc key
  -- and back to the restricted measure
  have hrestrIoo : (volume : Measure ℝ).restrict (Set.Ioo (0:ℝ) 1) = μI :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have h1 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioo (0:ℝ) 1)), x ∈ Set.Ioo (0:ℝ) 1 → G x = 0 :=
    ae_restrict_of_ae hae
  have h2 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioo (0:ℝ) 1)), x ∈ Set.Ioo (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have h3 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioo (0:ℝ) 1)), G x = 0 := by
    filter_upwards [h1, h2] with x hx1 hx2 using hx1 hx2
  rwa [hrestrIoo] at h3

end Line

/-! ## 4. The witness: the gradient IS closable, so the inclusion IS injective

The three previous sections are now joined: the `W^{1,2}` gradient slot is `|sderiv|` (§2), the
measure is Lebesgue (§2.4), and on the line the derivative is closable (§3).  Together they decide
the frontier question of `SobolevW12` on the witness. -/

namespace Icc

open REF SteklovLean.Pointwise.Icc

attribute [local instance] REF.RBstd

/-- with `ρ ≡ 1` the `j = 0` measure is the Riemannian measure itself -/
theorem mu0_eq (δ : ℝ) : mu0 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
    (fun _ : REF.MI ↦ (1:ℝ)) δ = νIcc := withDensity_wt_one _

/-- and so is the `j = 1` measure -/
theorem mu1_eq (δ : ℝ) : mu1 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
    (fun _ : REF.MI ↦ (1:ℝ)) δ = νIcc := withDensity_wt_one _

theorem memLp_pull {g : REF.MI → ℝ} (hgc : Continuous (pull g)) (hg : MemLp g 2 νIcc) :
    MemLp (pull g) 2 μI := by
  have hiff := memLp_map_measure_iff (μ := νIcc) (f := fun p : REF.MI ↦ (p:ℝ))
    (g := pull g) (p := 2) (by rw [map_val_νIcc]; exact hgc.aestronglyMeasurable)
    measurable_subtype_coe.aemeasurable
  rw [map_val_νIcc] at hiff
  exact hiff.2 (by rw [pull_comp_val]; exact hg)

/-- the pullback of `|df|_g` is the absolute value of the pulled-back derivative -/
theorem pull_dfNorm (g : REF.MI → ℝ) :
    pull (dfNorm (𝓡∂ 1) g) = fun t ↦ |pull (sderiv g) t| :=
  funext fun t ↦ dfNorm_eq_abs_sderiv g (Set.projIcc (0:ℝ) 1 zero_le_one t)

theorem eLpNorm_abs (u : ℝ → ℝ) (hu : AEStronglyMeasurable u μI) : eLpNorm (fun t ↦ |u t|) 2 μI = eLpNorm u 2 μI := by
  simpa [Real.norm_eq_abs] using eLpNorm_norm (μ := μI) (p := 2) u hu

/-- **The gradient is closable on the witness.** -/
theorem gradClosable_witness (δ : ℝ) :
    GradClosable (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ := by
  intro v hv ha
  set f : ℕ → REF.MI → ℝ := fun n ↦ C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1
    (fun _ : REF.MI ↦ (1:ℝ)) δ (v n) with hfdef
  set F : ℕ → ℝ → ℝ := fun n ↦ pull (f n) with hFdef
  set H : ℕ → ℝ → ℝ := fun n ↦ pull (sderiv (f n)) with hHdef
  have hfn : ∀ n, HasContGrad (𝓡∂ 1) (f n) := fun n ↦ C1dT.hasContGrad _ _ _ _ _ (v n)
  have hmem : ∀ n, MemW12Pointwise (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ (f n) := fun n ↦ C1dT.memW12 _ _ _ _ _ (v n)
  -- continuity and the derivative, from §2
  have hFcont : ∀ n, Continuous (F n) := fun n ↦ (hfn n).1.continuous.comp continuous_projIcc
  have hHcont : ∀ n, Continuous (H n) := fun n ↦ (continuous_sderiv (hfn n)).comp continuous_projIcc
  have hderiv : ∀ n, ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (F n) (H n t) t :=
    fun n t ht ↦ hasDerivAt_pull (hfn n).1 ht
  -- membership, transported by §2.4
  have hmem0 : ∀ n, MemLp (f n) 2 (mu0 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ) := fun n ↦ (hmem n).1
  have hmem1 : ∀ n, MemLp (dfNorm (𝓡∂ 1) (f n)) 2
      (mu1 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
        (fun _ : REF.MI ↦ (1:ℝ)) δ) := fun n ↦ (hmem n).2
  have hFmem : ∀ n, MemLp (F n) 2 μI := fun n ↦
    memLp_pull (hFcont n) (by have h := hmem0 n; rwa [mu0_eq] at h)
  have hHmem : ∀ n, MemLp (H n) 2 μI := by
    intro n
    have h2 : MemLp (pull (dfNorm (𝓡∂ 1) (f n))) 2 μI := by
      refine memLp_pull ?_ ?_
      · rw [pull_dfNorm]
        exact (hHcont n).abs
      · have h := hmem1 n
        rwa [mu1_eq] at h
    rw [pull_dfNorm] at h2
    rw [memLp_iff, ← eLpNorm_abs _ (hHcont n).aestronglyMeasurable]
    exact h2.eLpNorm_lt_top
  -- the two terms of the norm, read on the line
  have haTerm : ∀ n, aTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ (f n) = (eLpNorm (F n) 2 μI).toReal := by
    intro n
    unfold aTerm
    rw [mu0_eq, eLpNorm_pull (f n) (hFcont n).aestronglyMeasurable]
  have hbTermOf : ∀ g : REF.MI → ℝ, Continuous (pull (sderiv g)) →
      bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ g
        = (eLpNorm (pull (sderiv g)) 2 μI).toReal := by
    intro g hg
    unfold bTerm
    rw [mu1_eq, eLpNorm_pull (dfNorm (𝓡∂ 1) g) (by rw [pull_dfNorm]; exact hg.abs.aestronglyMeasurable),
      pull_dfNorm, eLpNorm_abs _ hg.aestronglyMeasurable]
  have hbTerm : ∀ n, bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ (f n) = (eLpNorm (H n) 2 μI).toReal :=
    fun n ↦ hbTermOf (f n) (hHcont n)
  -- differences: the derivative is linear, so the `b`-term of a difference is an `L²` distance
  have hsub : ∀ n m, pull (sderiv (f n - f m)) = H n - H m := by
    intro n m
    funext t
    show sderiv (f n - f m) _ = H n t - H m t
    exact sderiv_sub ((hfn n).1 _) ((hfn m).1 _)
  have hbdiff : ∀ n m, bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ (f n - f m) = (eLpNorm (H n - H m) 2 μI).toReal := by
    intro n m
    rw [hbTermOf (f n - f m) (by rw [hsub]; exact (hHcont n).sub (hHcont m)), hsub]
  -- the derivatives form a Cauchy sequence in `L²`
  have hcauchy : CauchySeq (fun n ↦ (hHmem n).toLp (H n)) := by
    rw [Metric.cauchySeq_iff] at hv ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hv ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdom : bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
        (fun _ : REF.MI ↦ (1:ℝ)) δ (f m - f n) ≤ ‖v m - v n‖ := by
      rw [norm_C1dT_eq_sqrt]
      exact l2pair_le_right (bTerm_nonneg _ _ _ _ _ _)
    calc dist ((hHmem m).toLp (H m)) ((hHmem n).toLp (H n))
        = (eLpNorm (H m - H n) 2 μI).toReal := by
          rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
      _ = bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
            (fun _ : REF.MI ↦ (1:ℝ)) δ (f m - f n) := (hbdiff m n).symm
      _ ≤ ‖v m - v n‖ := hdom
      _ = dist (v m) (v n) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm n hn
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hGmem : MemLp (⇑L) 2 μI := Lp.memLp L
  have hHG : Tendsto (fun n ↦ (eLpNorm (H n - ⇑L) 2 μI).toReal) atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 hL
    refine h1.congr (fun n ↦ ?_)
    calc ‖(hHmem n).toLp (H n) - L‖
        = ‖(hHmem n).toLp (H n) - (Lp.memLp L).toLp (⇑L)‖ := by rw [Lp.toLp_coeFn]
      _ = ‖((hHmem n).sub (Lp.memLp L)).toLp (H n - ⇑L)‖ := by rw [MemLp.toLp_sub]
      _ = (eLpNorm (H n - ⇑L) 2 μI).toReal := Lp.norm_toLp _ _
  have hF0 : Tendsto (fun n ↦ (eLpNorm (F n) 2 μI).toReal) atTop (𝓝 0) := ha.congr haTerm
  -- the analytic heart
  have hG0 : (⇑L : ℝ → ℝ) =ᵐ[μI] 0 :=
    closable_line hFcont hHcont hderiv hFmem hHmem hGmem hF0 hHG
  -- so the gradient terms tend to zero
  have heq : ∀ n, (eLpNorm (H n - ⇑L) 2 μI).toReal
      = bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
          (fun _ : REF.MI ↦ (1:ℝ)) δ (f n) := by
    intro n
    rw [hbTerm n]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [hG0] with x hx
    simp [hx]
  exact hHG.congr heq

/-- **`W^{1,2}_δ` of the witness consists of honest functions.**  The completion injects into
`L²_δ`; nothing of it is invisible to the function space. -/
theorem injective_inclusionW12_witness (δ : ℝ) :
    Function.Injective (inclusionW12 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ) :=
  injective_inclusionW12_of_gradClosable _ _ _ _ _ (gradClosable_witness δ)

/-! ## 5. On the witness the carrier is EXACTLY the `C¹` functions

`SobolevW12` had to define its carrier through a *continuous representing vector field* rather
than through `C¹`, because Mathlib gives no continuity of `mvfderiv` as a bundle section — and it
recorded honestly that the carrier might therefore be a PROPER subset of the intended class, so
that the completion would be the closure of something smaller.  On the witness that worry is now
settled: the two classes coincide. -/

/-- **`sderiv` is the derivative of the pullback**, at every point, the endpoints included. -/
theorem sderiv_eq_derivWithin (f : REF.MI → ℝ) (p : REF.MI) :
    sderiv f p = derivWithin (pull f) (Set.Icc (0:ℝ) 1) (p:ℝ) := by
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (pull f) (Set.Icc 0 1) ((p : ℝ)) 1
      = mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f p 1 := mfderivWithin_comp_projIcc_one
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : sderiv f p = (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f p) (1 : TangentSpace (𝓡∂ 1) p) := by
    show mvfderiv (𝓡∂ 1) f p (Xc p) = _
    rw [← one_eq_Xc]
    rfl
  rw [h2, ← h1]
  rfl

theorem uniqueDiffOn_unit : UniqueDiffOn ℝ (Set.Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)

theorem coe_projIcc_mem {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((Set.projIcc (0:ℝ) 1 zero_le_one t : REF.MI) : ℝ) = t := by
  rw [Set.projIcc_of_mem _ ht]

/-- the pullback of a `C¹` function of the witness is `C¹` on `[0,1]`, and conversely -/
theorem contDiffOn_pull_iff {f : REF.MI → ℝ} :
    ContDiffOn ℝ 1 (pull f) (Set.Icc (0:ℝ) 1) ↔ ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 f := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact contMDiffOn_comp_projIcc_iff

/-- **`C¹` implies a continuous gradient field.**  The field is `f' · Xc`; the point is that on
the witness `f'` can be *produced*, as `derivWithin` of the pullback, and its continuity is
Mathlib's `ContDiffOn.continuousOn_derivWithin`. -/
theorem hasContGrad_of_contMDiff {f : REF.MI → ℝ} (hf : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 f) :
    HasContGrad (𝓡∂ 1) f := by
  have hF : ContDiffOn ℝ 1 (pull f) (Set.Icc (0:ℝ) 1) := contDiffOn_pull_iff.2 hf
  have hcont : ContinuousOn (derivWithin (pull f) (Set.Icc (0:ℝ) 1)) (Set.Icc (0:ℝ) 1) :=
    hF.continuousOn_derivWithin uniqueDiffOn_unit le_rfl
  have hsd : Continuous (sderiv f) := by
    have hfun : sderiv f
        = (derivWithin (pull f) (Set.Icc (0:ℝ) 1)) ∘ (fun p : REF.MI ↦ (p:ℝ)) :=
      funext fun p ↦ sderiv_eq_derivWithin f p
    rw [hfun]
    exact hcont.comp_continuous continuous_subtype_val (fun p ↦ p.2)
  refine ⟨hf.mdifferentiable one_ne_zero, sderiv f • Xc, ?_, ?_⟩
  · rw [← contMDiff_zero_iff (I := 𝓡∂ 1) (I' := (𝓡∂ 1).prod 𝓘(ℝ, REF.E1))]
    exact (contMDiff_zero_iff.2 hsd).smul_section
      (contMDiff_zero_iff (I := 𝓡∂ 1) (I' := (𝓡∂ 1).prod 𝓘(ℝ, REF.E1)) |>.2 continuous_Xc)
  · intro p w
    obtain ⟨c, rfl⟩ := exists_smul_Xc w
    show mvfderiv (𝓡∂ 1) f p (c • Xc p) = ⟪sderiv f p • Xc p, c • Xc p⟫
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
      norm_Xc]
    show c • sderiv f p = sderiv f p * (c * (1 * 1))
    rw [smul_eq_mul]
    ring

/-- **and conversely.**  So on the witness `HasContGrad` is not a technical weakening: it is `C¹`
on the nose, and the carrier `C1d` is the intended class. -/
theorem hasContGrad_iff_contMDiff {f : REF.MI → ℝ} :
    HasContGrad (𝓡∂ 1) f ↔ ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 f := by
  refine ⟨fun hf ↦ contDiffOn_pull_iff.1 ?_, hasContGrad_of_contMDiff⟩
  refine (contDiffOn_one_iff_derivWithin uniqueDiffOn_unit).2 ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact mdifferentiableWithinAt_iff_differentiableWithinAt.1
      (mdifferentiableWithinAt_comp_projIcc_iff (w := ⟨t, ht⟩).2 (hf.1 ⟨t, ht⟩))
  · refine ContinuousWithinAt.congr (f := (sderiv f) ∘ (Set.projIcc (0:ℝ) 1 zero_le_one))
      (((continuous_sderiv hf).comp continuous_projIcc).continuousWithinAt) (fun s hs ↦ ?_) ?_
    · rw [Function.comp_apply, sderiv_eq_derivWithin]
      congr 1
      exact (coe_projIcc_mem hs).symm
    · rw [Function.comp_apply, sderiv_eq_derivWithin]
      congr 1
      exact (coe_projIcc_mem ht).symm

/-- **the carrier, identified**: on the witness `C1d` is exactly the `C¹` functions of finite
`W^{1,2}_δ` norm — no smaller. -/
theorem mem_C1d_iff (δ : ℝ) (f : REF.MI → ℝ) :
    f ∈ C1d (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
      ↔ ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 f ∧
        MemW12Pointwise (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
          (fun _ : REF.MI ↦ (1:ℝ)) δ f := by
  rw [mem_C1d]
  exact and_congr_left (fun _ ↦ hasContGrad_iff_contMDiff)
/-! ## 6. The witness, in classical terms: `W^{1,2}` IS the Sobolev space of the interval

Injectivity says the elements of the completion are functions.  This section says WHICH functions:
exactly the ones satisfying Newton–Leibniz with an `L²` density — the classical `H¹([0,1])`,
written with no weak-derivative machinery at all.  Both inclusions are proved, so this is the
Meyers–Serrin identification `H = W`, in dimension one, on the witness. -/

section Identify

/-- the carrier of the witness, named -/
abbrev CW (δ : ℝ) := C1dT (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
  (fun _ : REF.MI ↦ (1:ℝ)) δ

/-- the completion of the witness, named -/
abbrev WW (δ : ℝ) := W12 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
  (fun _ : REF.MI ↦ (1:ℝ)) δ

/-- the inclusion of the witness, named -/
abbrev incl (δ : ℝ) := inclusionW12 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
  (fun _ : REF.MI ↦ (1:ℝ)) δ

/-- the honest function of a carrier element -/
def fnOf {δ : ℝ} (v : CW δ) : REF.MI → ℝ :=
  C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ v

/-- its pullback to the line -/
def pf {δ : ℝ} (v : CW δ) : ℝ → ℝ := pull (fnOf v)

/-- and the pullback of its derivative -/
def ph {δ : ℝ} (v : CW δ) : ℝ → ℝ := pull (sderiv (fnOf v))

variable {δ : ℝ}

theorem hasContGrad_fnOf (v : CW δ) : HasContGrad (𝓡∂ 1) (fnOf v) :=
  C1dT.hasContGrad _ _ _ _ _ v

theorem memW12_fnOf (v : CW δ) : MemW12Pointwise (M := REF.MI) (𝓡∂ 1)
    (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ (fnOf v) :=
  C1dT.memW12 _ _ _ _ _ v

theorem continuous_pf (v : CW δ) : Continuous (pf v) :=
  (hasContGrad_fnOf v).1.continuous.comp continuous_projIcc

theorem continuous_ph (v : CW δ) : Continuous (ph v) :=
  (continuous_sderiv (hasContGrad_fnOf v)).comp continuous_projIcc

theorem hasDerivAt_pf (v : CW δ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (pf v) (ph v t) t :=
  hasDerivAt_pull (hasContGrad_fnOf v).1 ht

theorem memLp_pf (v : CW δ) : MemLp (pf v) 2 μI :=
  memLp_pull (continuous_pf v) (by
    have h : MemLp (fnOf v) 2 (mu0 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ) := (memW12_fnOf v).1
    rwa [mu0_eq] at h)

theorem memLp_ph (v : CW δ) : MemLp (ph v) 2 μI := by
  have h2 : MemLp (pull (dfNorm (𝓡∂ 1) (fnOf v))) 2 μI := by
    refine memLp_pull ?_ ?_
    · rw [pull_dfNorm]
      exact (continuous_ph v).abs
    · have h : MemLp (dfNorm (𝓡∂ 1) (fnOf v)) 2
        (mu1 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
          (fun _ : REF.MI ↦ (1:ℝ)) δ) := (memW12_fnOf v).2
      rwa [mu1_eq] at h
  rw [pull_dfNorm] at h2
  rw [memLp_iff, ← eLpNorm_abs _ (continuous_ph v).aestronglyMeasurable]
  exact h2.eLpNorm_lt_top

theorem aTerm_eq (v : CW δ) : aTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
    (fun _ : REF.MI ↦ (1:ℝ)) δ (fnOf v) = (eLpNorm (pf v) 2 μI).toReal := by
  unfold aTerm
  rw [mu0_eq, eLpNorm_pull (fnOf v) (continuous_pf v).aestronglyMeasurable]
  rfl

theorem bTerm_eq (v : CW δ) : bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
    (fun _ : REF.MI ↦ (1:ℝ)) δ (fnOf v) = (eLpNorm (ph v) 2 μI).toReal := by
  unfold bTerm
  rw [mu1_eq, eLpNorm_pull (dfNorm (𝓡∂ 1) (fnOf v))
      (by rw [pull_dfNorm]; exact (continuous_ph v).abs.aestronglyMeasurable),
    pull_dfNorm]
  change (eLpNorm (fun t ↦ |ph v t|) 2 μI).toReal = _
  rw [eLpNorm_abs _ (continuous_ph v).aestronglyMeasurable]

@[simp] theorem fnOf_sub (u v : CW δ) : fnOf (u - v) = fnOf u - fnOf v := rfl

theorem pf_sub (u v : CW δ) : pf (u - v) = pf u - pf v := rfl

theorem ph_sub (u v : CW δ) : ph (u - v) = ph u - ph v := by
  funext t
  show sderiv (fnOf u - fnOf v) _ = ph u t - ph v t
  exact sderiv_sub ((hasContGrad_fnOf u).1 _) ((hasContGrad_fnOf v).1 _)

/-- **Newton–Leibniz for a carrier element**, endpoints included: the pullback is the primitive
of its derivative.  The interior derivative plus continuity on `[0,1]` is exactly what Mathlib's
`integral_eq_sub_of_hasDeriv_right_of_le` consumes. -/
theorem newtonLeibniz (v : CW δ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    pf v t = pf v 0 + ∫ s in (0:ℝ)..t, ph v s := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · simp [← h]
  · have hderiv : ∀ s ∈ Set.Ioo (0:ℝ) t, HasDerivWithinAt (pf v) (ph v s) (Set.Ioi s) s := by
      intro s hs
      exact (hasDerivAt_pf v ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).hasDerivWithinAt
    have hFTC : ∫ s in (0:ℝ)..t, ph v s = pf v t - pf v 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h.le
        (continuous_pf v).continuousOn hderiv ((continuous_ph v).intervalIntegrable 0 t)
    rw [hFTC]
    ring

/-! ### 6.1 Estimates on the witness measure

`μI` is a probability measure, so the `L¹`–`L²` comparison has constant `1` and a sup bound is an
`L²` bound.  These are the only inequalities the identification needs. -/

theorem μI_univ : μI Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

instance instIsProbabilityMeasureMuI : IsProbabilityMeasure μI := ⟨μI_univ⟩

theorem eLpNorm_const_one : (eLpNorm (fun _ : ℝ ↦ (1:ℝ)) 2 μI).toReal = 1 := by
  rw [eLpNorm_const (1:ℝ) (by norm_num) (NeZero.ne μI), μI_univ]
  simp

/-- a sup bound on `[0,1]` is an `L²` bound, with constant `1` -/
theorem norm_toLp_le_of_bound {u : ℝ → ℝ} (hu : MemLp u 2 μI) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |u t| ≤ C) : ‖hu.toLp u‖ ≤ C := by
  rw [Lp.norm_toLp]
  have hae : ∀ᵐ t ∂μI, ‖u t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    exact hb t ht
  have h := eLpNorm_le_of_ae_bound (p := 2) hu.aestronglyMeasurable hae
  rw [μI_univ, ENNReal.one_rpow, one_mul] at h
  calc (eLpNorm u 2 μI).toReal ≤ (ENNReal.ofReal C).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = C := ENNReal.toReal_ofReal hC

/-- a continuous function bounded on `[0,1]` lies in `L²(μI)` -/
theorem memLp_of_bound {u : ℝ → ℝ} (hu : Continuous u) {C : ℝ}
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |u t| ≤ C) : MemLp u 2 μI := by
  refine MemLp.of_bound hu.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact hb t ht

/-- every continuous function is in `L²(μI)`: the measure sits on a compact set -/
theorem memLp_of_continuous {u : ℝ → ℝ} (hu : Continuous u) : MemLp u 2 μI := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hu.continuousOn
  exact memLp_of_bound hu (fun t ht ↦ by rw [← Real.norm_eq_abs]; exact hC t ht)

/-- **`L¹ ≤ L²` on a probability measure**, by Cauchy–Schwarz against the constant `1`. -/
theorem integral_abs_le {u : ℝ → ℝ} (hu : MemLp u 2 μI) :
    ∫ t, |u t| ∂μI ≤ (eLpNorm u 2 μI).toReal := by
  have h1 : MemLp (fun _ : ℝ ↦ (1:ℝ)) 2 μI := memLp_const 1
  have habs : MemLp (fun t ↦ |u t|) 2 μI := by
    simpa [Real.norm_eq_abs] using hu.norm
  have hcs := abs_real_inner_le_norm (h1.toLp _) (habs.toLp _)
  rw [inner_toLp h1 habs, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_const_one, one_mul,
    eLpNorm_abs _ hu.aestronglyMeasurable] at hcs
  calc ∫ t, |u t| ∂μI = ∫ t, (1:ℝ) * |u t| ∂μI := by simp
    _ ≤ |∫ t, (1:ℝ) * |u t| ∂μI| := le_abs_self _
    _ ≤ (eLpNorm u 2 μI).toReal := hcs

/-- hence the primitive of an `L²` function is bounded by its `L²` norm on `[0,1]` -/
theorem abs_intervalIntegral_le {u : ℝ → ℝ} (hu : MemLp u 2 μI) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : |∫ s in (0:ℝ)..t, u s| ≤ (eLpNorm u 2 μI).toReal := by
  have hint : IntegrableOn u (Set.Icc (0:ℝ) 1) volume := hu.integrable (by norm_num)
  have habs : IntegrableOn (fun s ↦ |u s|) (Set.Icc (0:ℝ) 1) volume := hint.abs
  calc |∫ s in (0:ℝ)..t, u s|
      ≤ ∫ s in (0:ℝ)..t, |u s| := intervalIntegral.abs_integral_le_integral_abs ht.1
    _ = ∫ s in Set.Ioc (0:ℝ) t, |u s| := intervalIntegral.integral_of_le ht.1
    _ ≤ ∫ s in Set.Icc (0:ℝ) 1, |u s| :=
        setIntegral_mono_set habs (.of_forall fun s ↦ abs_nonneg _)
          (LE.le.eventuallyLE (fun s hs ↦ ⟨hs.1.le, le_trans hs.2 ht.2⟩))
    _ = ∫ s, |u s| ∂μI := rfl
    _ ≤ (eLpNorm u 2 μI).toReal := integral_abs_le hu

/-! ### 6.2 `W ⊆ H¹`: every element of the completion is a primitive

Injectivity says the elements of the completion are functions; this says they are *Sobolev*
functions.  The proof is the classical one: along an approximating sequence the derivatives
converge in `L²`, the values at the left endpoint converge in `ℝ` (that is where the probability
measure and Cauchy–Schwarz are used), and Newton–Leibniz passes to the limit uniformly. -/

/-- the primitive of `g` with initial value `c` -/
def prim (c : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun t ↦ c + ∫ s in (0:ℝ)..t, g s

/-- functions agreeing on `[0,1]` have the same `L²(μI)` norm -/
theorem eLpNorm_congr_Icc {u w : ℝ → ℝ} (h : ∀ t ∈ Set.Icc (0:ℝ) 1, u t = w t) :
    eLpNorm u 2 μI = eLpNorm w 2 μI := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using h t ht

/-- **`W ⊆ H¹`.**  Every element of the completion is, as an `L²` class, the primitive of an
`L²` function: the Newton–Leibniz formula survives the completion. -/
theorem exists_prim_of_W12 (δ : ℝ) (x : WW δ) :
    ∃ (c : ℝ) (g : ℝ → ℝ), MemLp g 2 μI ∧
      (incl δ x : REF.MI → ℝ) =ᵐ[νIcc] fun p : REF.MI ↦ prim c g (p:ℝ) := by
  obtain ⟨v, hlim, hcauchy⟩ := exists_approx (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
    (fun _ : REF.MI ↦ (1:ℝ)) δ x
  -- both terms of the norm dominate the corresponding `L²` distance
  have hdomA : ∀ n m : ℕ, (eLpNorm (pf (v n) - pf (v m)) 2 μI).toReal ≤ ‖v n - v m‖ := by
    intro n m
    rw [← pf_sub, ← aTerm_eq, norm_C1dT_eq_sqrt]
    exact l2pair_le_left (aTerm_nonneg _ _ _ _ _ _)
  have hdomB : ∀ n m : ℕ, (eLpNorm (ph (v n) - ph (v m)) 2 μI).toReal ≤ ‖v n - v m‖ := by
    intro n m
    rw [← ph_sub, ← bTerm_eq, norm_C1dT_eq_sqrt]
    exact l2pair_le_right (bTerm_nonneg _ _ _ _ _ _)
  -- the derivatives converge in `L²`
  have hQcauchy : CauchySeq (fun n ↦ (memLp_ph (v n)).toLp (ph (v n))) := by
    rw [Metric.cauchySeq_iff] at hcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc dist ((memLp_ph (v m)).toLp (ph (v m))) ((memLp_ph (v n)).toLp (ph (v n)))
        = (eLpNorm (ph (v m) - ph (v n)) 2 μI).toReal := by
          rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
      _ ≤ ‖v m - v n‖ := hdomB m n
      _ = dist (v m) (v n) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm n hn
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hQcauchy
  -- read the limit as a function vanishing off `[0,1]`, so that it has honest primitives
  set g : ℝ → ℝ := Set.indicator (Set.Icc (0:ℝ) 1) (⇑L) with hgdef
  have hgae : g =ᵐ[μI] (⇑L) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hgdef, Set.indicator_of_mem ht]
  have hgmem : MemLp g 2 μI := (Lp.memLp L).ae_eq hgae.symm
  have hgL : hgmem.toLp g = L := by
    refine Lp.ext ?_
    filter_upwards [hgmem.coeFn_toLp, hgae] with t h1 h2
    rw [h1, h2]
  have hQ : Tendsto (fun n ↦ (eLpNorm (ph (v n) - g) 2 μI).toReal) atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 hL
    refine h1.congr (fun n ↦ ?_)
    rw [← hgL, ← MemLp.toLp_sub, Lp.norm_toLp]
  have hgint : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    refine Integrable.intervalIntegrable ?_
    exact (IntegrableOn.integrable_indicator ((Lp.memLp L).integrable (by norm_num))
      measurableSet_Icc)
  -- the values at the left endpoint converge
  have hconstBound : ∀ n m : ℕ, |pf (v n) 0 - pf (v m) 0|
      ≤ (eLpNorm (pf (v n) - pf (v m)) 2 μI).toReal
        + (eLpNorm (ph (v n) - ph (v m)) 2 μI).toReal := by
    intro n m
    set K := (eLpNorm (ph (v n) - ph (v m)) 2 μI).toReal with hK
    have hpt : ∀ t ∈ Set.Icc (0:ℝ) 1,
        |pf (v n) 0 - pf (v m) 0| ≤ |(pf (v n) - pf (v m)) t| + K := by
      intro t ht
      have h1 := newtonLeibniz (v n) ht
      have h2 := newtonLeibniz (v m) ht
      have hsub : ∫ s in (0:ℝ)..t, (ph (v n) - ph (v m)) s
          = (∫ s in (0:ℝ)..t, ph (v n) s) - ∫ s in (0:ℝ)..t, ph (v m) s :=
        intervalIntegral.integral_sub ((continuous_ph (v n)).intervalIntegrable 0 t)
          ((continuous_ph (v m)).intervalIntegrable 0 t)
      have hb := abs_intervalIntegral_le ((memLp_ph (v n)).sub (memLp_ph (v m))) ht
      rw [hsub] at hb
      have hid : pf (v n) 0 - pf (v m) 0
          = ((pf (v n) - pf (v m)) t)
            - ((∫ s in (0:ℝ)..t, ph (v n) s) - ∫ s in (0:ℝ)..t, ph (v m) s) := by
        show _ = (pf (v n) t - pf (v m) t) - _
        rw [h1, h2]
        ring
      rw [hid]
      calc |((pf (v n) - pf (v m)) t)
              - ((∫ s in (0:ℝ)..t, ph (v n) s) - ∫ s in (0:ℝ)..t, ph (v m) s)|
          ≤ |(pf (v n) - pf (v m)) t|
            + |(∫ s in (0:ℝ)..t, ph (v n) s) - ∫ s in (0:ℝ)..t, ph (v m) s| := by
            rw [sub_eq_add_neg]
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_neg]
        _ ≤ |(pf (v n) - pf (v m)) t| + K := by linarith
    have hdiffMem : MemLp (fun t ↦ |(pf (v n) - pf (v m)) t|) 2 μI := by
      simpa [Real.norm_eq_abs] using ((memLp_pf (v n)).sub (memLp_pf (v m))).norm
    have hInt : Integrable (fun t ↦ |(pf (v n) - pf (v m)) t|) μI :=
      hdiffMem.integrable (by norm_num)
    have hmono : (∫ _t : ℝ, |pf (v n) 0 - pf (v m) 0| ∂μI)
        ≤ ∫ t, (|(pf (v n) - pf (v m)) t| + K) ∂μI := by
      refine integral_mono_ae (integrable_const _) (hInt.add (integrable_const _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hpt t ht
    rw [integral_const, integral_add hInt (integrable_const _), integral_const] at hmono
    simp only [probReal_univ, one_smul] at hmono
    have hIA := integral_abs_le ((memLp_pf (v n)).sub (memLp_pf (v m)))
    linarith
  have hcCauchy : CauchySeq (fun n ↦ pf (v n) 0) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcauchy (ε/3) (by linarith)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h2 : ‖v m - v n‖ < ε/3 := by
      have := hN m hm n hn
      rwa [dist_eq_norm] at this
    have h3 := hconstBound m n
    have h4 := hdomA m n
    have h5 := hdomB m n
    rw [Real.dist_eq]
    linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcCauchy
  refine ⟨c, g, hgmem, ?_⟩
  -- the candidate limit and its regularity
  have hψcont : Continuous (prim c g) :=
    continuous_const.add (intervalIntegral.continuous_primitive hgint 0)
  have hψμI : MemLp (prim c g) 2 μI := memLp_of_continuous hψcont
  have hψmem : MemLp (fun p : REF.MI ↦ prim c g (p:ℝ)) 2 νIcc :=
    hψμI.comp_measurePreserving measurePreserving_val
  have hψmem0 : MemLp (fun p : REF.MI ↦ prim c g (p:ℝ)) 2
      (mu0 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ) := by
    rw [mu0_eq]
    exact hψmem
  -- uniform convergence of the approximants to the primitive
  have hunif : ∀ n : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1, |(pf (v n) - prim c g) t|
      ≤ |pf (v n) 0 - c| + (eLpNorm (ph (v n) - g) 2 μI).toReal := by
    intro n t ht
    have h1 := newtonLeibniz (v n) ht
    have hsub : ∫ s in (0:ℝ)..t, (ph (v n) - g) s
        = (∫ s in (0:ℝ)..t, ph (v n) s) - ∫ s in (0:ℝ)..t, g s :=
      intervalIntegral.integral_sub ((continuous_ph (v n)).intervalIntegrable 0 t) (hgint 0 t)
    have hb := abs_intervalIntegral_le ((memLp_ph (v n)).sub hgmem) ht
    rw [hsub] at hb
    show |pf (v n) t - prim c g t| ≤ _
    rw [h1]
    have hid : pf (v n) 0 + (∫ s in (0:ℝ)..t, ph (v n) s) - prim c g t
        = (pf (v n) 0 - c) + ((∫ s in (0:ℝ)..t, ph (v n) s) - ∫ s in (0:ℝ)..t, g s) := by
      unfold prim
      ring
    rw [hid]
    refine le_trans (abs_add_le _ _) (by linarith)
  -- hence convergence in `L²`, and the limit is the primitive
  have hstep2 : ∀ n : ℕ, ‖incl δ ((v n : WW δ)) - hψmem0.toLp _‖
      ≤ |pf (v n) 0 - c| + (eLpNorm (ph (v n) - g) 2 μI).toReal := by
    intro n
    rw [inclusionW12_coe, ← MemLp.toLp_sub, Lp.norm_toLp]
    have hcontdiff : Continuous (pull (C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1
        (fun _ : REF.MI ↦ (1:ℝ)) δ (v n) - fun p : REF.MI ↦ prim c g (p:ℝ))) := by
      show Continuous (pf (v n) - fun t : ℝ ↦
        prim c g ((Set.projIcc (0:ℝ) 1 zero_le_one t : REF.MI) : ℝ))
      exact (continuous_pf (v n)).sub
        (hψcont.comp (continuous_subtype_val.comp continuous_projIcc))
    have hmeas : eLpNorm (C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1
          (fun _ : REF.MI ↦ (1:ℝ)) δ (v n) - fun p : REF.MI ↦ prim c g (p:ℝ)) 2
          (mu0 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ)
        = eLpNorm (pf (v n) - prim c g) 2 μI := by
      rw [mu0_eq, eLpNorm_pull _ hcontdiff.aestronglyMeasurable]
      refine eLpNorm_congr_Icc (fun t ht ↦ ?_)
      show pf (v n) t - prim c g ((Set.projIcc (0:ℝ) 1 zero_le_one t : REF.MI) : ℝ)
        = pf (v n) t - prim c g t
      rw [coe_projIcc_mem ht]
    rw [hmeas]
    have hmem : MemLp (pf (v n) - prim c g) 2 μI := (memLp_pf (v n)).sub hψμI
    have := norm_toLp_le_of_bound hmem
      (le_trans (abs_nonneg _) (le_add_of_nonneg_right ENNReal.toReal_nonneg)) (hunif n)
    rwa [Lp.norm_toLp] at this
  have hlimit : Tendsto (fun n : ℕ ↦ ‖x - (v n : WW δ)‖
      + (|pf (v n) 0 - c| + (eLpNorm (ph (v n) - g) 2 μI).toReal)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ‖x - (v n : WW δ)‖) atTop (𝓝 0) := by
      have h := tendsto_iff_norm_sub_tendsto_zero.1 hlim
      simpa only [norm_sub_rev] using h
    have h2 : Tendsto (fun n : ℕ ↦ |pf (v n) 0 - c|) atTop (𝓝 0) := by
      rw [← tendsto_sub_nhds_zero_iff] at hc
      simpa [Real.norm_eq_abs] using hc.abs
    simpa using (h1.add (h2.add hQ))
  have hzero : ‖incl δ x - hψmem0.toLp _‖ ≤ 0 := by
    refine ge_of_tendsto hlimit (Filter.Eventually.of_forall (fun n ↦ ?_))
    calc ‖incl δ x - hψmem0.toLp _‖
        ≤ ‖incl δ x - incl δ ((v n : WW δ))‖ + ‖incl δ ((v n : WW δ)) - hψmem0.toLp _‖ := by
          simpa [dist_eq_norm] using dist_triangle (incl δ x) (incl δ ((v n : WW δ)))
            (hψmem0.toLp _)
      _ ≤ ‖x - (v n : WW δ)‖ + (|pf (v n) 0 - c| + (eLpNorm (ph (v n) - g) 2 μI).toReal) := by
          refine add_le_add ?_ (hstep2 n)
          rw [← map_sub]
          exact norm_inclusionW12_le _ _ _ _ _ _
  have heq : incl δ x = hψmem0.toLp _ := by
    have := le_antisymm hzero (norm_nonneg _)
    rwa [norm_eq_zero, sub_eq_zero] at this
  rw [heq, ← mu0_eq δ]
  exact hψmem0.coeFn_toLp

/-! ### 6.3 `H¹ ⊆ W`: every primitive of an `L²` function comes from the completion

This is the density half — the Meyers–Serrin direction.  In one dimension it needs no mollifier:
approximate the DENSITY in `L²` by a bounded continuous function (Mathlib), and integrate.  The
primitive of a continuous function is `C¹`, hence in the carrier by §5, and primitives of
`L²`-close densities are uniformly close. -/

/-- the primitive, as a function on the witness -/
def primM (c : ℝ) (u : ℝ → ℝ) : REF.MI → ℝ := fun p ↦ prim c u (p:ℝ)

theorem pull_primM (c : ℝ) (u : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    pull (primM c u) t = prim c u t := by
  show prim c u ((Set.projIcc (0:ℝ) 1 zero_le_one t : REF.MI) : ℝ) = prim c u t
  rw [coe_projIcc_mem ht]

theorem hasDerivAt_prim {u : ℝ → ℝ} (hu : Continuous u) (c : ℝ) (t : ℝ) :
    HasDerivAt (prim c u) (u t) t := by
  have h : HasDerivAt (fun y : ℝ ↦ ∫ s in (0:ℝ)..y, u s) (u t) t :=
    (hu.integral_hasStrictDerivAt 0 t).hasDerivAt
  exact HasDerivAt.const_add c h

theorem continuous_prim {u : ℝ → ℝ} (hu : Continuous u) (c : ℝ) : Continuous (prim c u) := by
  have hdiff : Differentiable ℝ (prim c u) := fun t ↦ (hasDerivAt_prim hu c t).differentiableAt
  exact hdiff.continuous

theorem derivWithin_prim {u : ℝ → ℝ} (hu : Continuous u) (c : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : derivWithin (prim c u) (Set.Icc (0:ℝ) 1) t = u t :=
  (hasDerivAt_prim hu c t).hasDerivWithinAt.derivWithin (uniqueDiffOn_unit t ht)

theorem contDiffOn_prim {u : ℝ → ℝ} (hu : Continuous u) (c : ℝ) :
    ContDiffOn ℝ 1 (prim c u) (Set.Icc (0:ℝ) 1) := by
  refine (contDiffOn_one_iff_derivWithin uniqueDiffOn_unit).2
    ⟨fun t ht ↦ ((hasDerivAt_prim hu c t).differentiableAt).differentiableWithinAt, ?_⟩
  intro t ht
  exact ContinuousWithinAt.congr (hu.continuousAt.continuousWithinAt)
    (fun s hs ↦ derivWithin_prim hu c hs) (derivWithin_prim hu c ht)

theorem contMDiff_primM {u : ℝ → ℝ} (hu : Continuous u) (c : ℝ) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 (primM c u) :=
  contDiffOn_pull_iff.1 ((contDiffOn_prim hu c).congr (fun _ ht ↦ pull_primM c u ht))

theorem sderiv_primM {u : ℝ → ℝ} (hu : Continuous u) (c : ℝ) (p : REF.MI) :
    sderiv (primM c u) p = u (p:ℝ) := by
  rw [sderiv_eq_derivWithin,
    derivWithin_congr (fun s hs ↦ pull_primM c u hs) (pull_primM c u p.2)]
  exact derivWithin_prim hu c p.2

/-- **the primitive of a continuous function is a carrier element** -/
theorem primM_mem_C1d (δ : ℝ) {u : ℝ → ℝ} (hu : Continuous u) (c : ℝ) :
    primM c u ∈ C1d (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ := by
  refine ⟨hasContGrad_of_contMDiff (contMDiff_primM hu c), ?_, ?_⟩
  · show MemLp (primM c u) 2 (mu0 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ)
    rw [mu0_eq]
    exact (memLp_of_continuous (continuous_prim hu c)).comp_measurePreserving measurePreserving_val
  · show MemLp (dfNorm (𝓡∂ 1) (primM c u)) 2 (mu1 (M := REF.MI) (𝓡∂ 1)
      (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ)
    rw [mu1_eq]
    have habs : dfNorm (𝓡∂ 1) (primM c u) = fun p : REF.MI ↦ |u (p:ℝ)| := by
      funext p
      rw [dfNorm_eq_abs_sderiv, sderiv_primM hu c]
    rw [habs]
    exact (memLp_of_continuous hu.abs).comp_measurePreserving measurePreserving_val

/-- the carrier element attached to a continuous density -/
def primElt (δ c : ℝ) {u : ℝ → ℝ} (hu : Continuous u) : CW δ :=
  show CW δ from (⟨primM c u, primM_mem_C1d δ hu c⟩ :
    ↥(C1d (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ))

theorem pf_primElt (δ c : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : pf (primElt δ c hu) t = prim c u t := pull_primM c u ht

theorem ph_primElt (δ c : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : ph (primElt δ c hu) t = u t := by
  show sderiv (primM c u) _ = u t
  rw [sderiv_primM hu c, coe_projIcc_mem ht]

/-- **primitives of `L²`-close densities are `W^{1,2}`-close.** -/
theorem norm_primElt_sub_le (δ c : ℝ) {u w : ℝ → ℝ} (hu : Continuous u) (hw : Continuous w) :
    ‖primElt δ c hu - primElt δ c hw‖ ≤ 2 * (eLpNorm (u - w) 2 μI).toReal := by
  have hboundB : (eLpNorm (ph (primElt δ c hu) - ph (primElt δ c hw)) 2 μI).toReal
      ≤ (eLpNorm (u - w) 2 μI).toReal := by
    refine le_of_eq (congrArg ENNReal.toReal (eLpNorm_congr_Icc (fun t ht ↦ ?_)))
    show ph (primElt δ c hu) t - ph (primElt δ c hw) t = u t - w t
    rw [ph_primElt δ c hu ht, ph_primElt δ c hw ht]
  have hboundA : (eLpNorm (pf (primElt δ c hu) - pf (primElt δ c hw)) 2 μI).toReal
      ≤ (eLpNorm (u - w) 2 μI).toReal := by
    have hmem : MemLp (pf (primElt δ c hu) - pf (primElt δ c hw)) 2 μI :=
      (memLp_pf _).sub (memLp_pf _)
    have hb : ∀ t ∈ Set.Icc (0:ℝ) 1,
        |(pf (primElt δ c hu) - pf (primElt δ c hw)) t| ≤ (eLpNorm (u - w) 2 μI).toReal := by
      intro t ht
      have hsub : ∫ s in (0:ℝ)..t, (u - w) s
          = (∫ s in (0:ℝ)..t, u s) - ∫ s in (0:ℝ)..t, w s :=
        intervalIntegral.integral_sub (hu.intervalIntegrable 0 t) (hw.intervalIntegrable 0 t)
      have hbb := abs_intervalIntegral_le
        ((memLp_of_continuous hu).sub (memLp_of_continuous hw)) ht
      rw [hsub] at hbb
      show |pf (primElt δ c hu) t - pf (primElt δ c hw) t| ≤ _
      rw [pf_primElt δ c hu ht, pf_primElt δ c hw ht]
      unfold prim
      have hid : c + (∫ s in (0:ℝ)..t, u s) - (c + ∫ s in (0:ℝ)..t, w s)
          = (∫ s in (0:ℝ)..t, u s) - ∫ s in (0:ℝ)..t, w s := by ring
      rw [hid]
      exact hbb
    have := norm_toLp_le_of_bound hmem ENNReal.toReal_nonneg hb
    rwa [Lp.norm_toLp] at this
  rw [norm_C1dT_eq_sqrt]
  have hA : aTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
      (C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
        (primElt δ c hu - primElt δ c hw)) ≤ (eLpNorm (u - w) 2 μI).toReal := by
    rw [show C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
        (primElt δ c hu - primElt δ c hw)
      = fnOf (primElt δ c hu - primElt δ c hw) from rfl, aTerm_eq, pf_sub]
    exact hboundA
  have hB : bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
      (C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
        (primElt δ c hu - primElt δ c hw)) ≤ (eLpNorm (u - w) 2 μI).toReal := by
    rw [show C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
        (primElt δ c hu - primElt δ c hw)
      = fnOf (primElt δ c hu - primElt δ c hw) from rfl, bTerm_eq, ph_sub]
    exact hboundB
  set K := (eLpNorm (u - w) 2 μI).toReal with hK
  have hKnn : 0 ≤ K := ENNReal.toReal_nonneg
  have hsum : aTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
        (C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
          (primElt δ c hu - primElt δ c hw))
      * aTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
        (C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
          (primElt δ c hu - primElt δ c hw))
      + bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
        (C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
          (primElt δ c hu - primElt δ c hw))
      * bTerm (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
        (C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
          (primElt δ c hu - primElt δ c hw))
      ≤ K * K + K * K :=
    add_le_add (mul_self_le_mul_self (aTerm_nonneg _ _ _ _ _ _) hA)
      (mul_self_le_mul_self (bTerm_nonneg _ _ _ _ _ _) hB)
  calc Real.sqrt _ ≤ Real.sqrt (K * K + K * K) := Real.sqrt_le_sqrt hsum
    _ ≤ Real.sqrt ((2 * K) * (2 * K)) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 2 * K := Real.sqrt_mul_self (by positivity)

/-- the primitive only sees the density on `[0,1]` -/
theorem prim_indicator_eq {c : ℝ} {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    prim c (Set.indicator (Set.Icc (0:ℝ) 1) g) t = prim c g t := by
  unfold prim
  congr 1
  refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
  rw [Set.uIcc_of_le ht.1] at hs
  exact Set.indicator_of_mem (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs.1, le_trans hs.2 ht.2⟩) g

/-- **`H¹ ⊆ W`.**  Every primitive of an `L²` density is the image of an element of the
completion.  Together with `exists_prim_of_W12` this identifies the image of `W^{1,2}_δ` in
`L²_δ` with the classical Sobolev space of the interval: Meyers–Serrin, in dimension one. -/
theorem exists_W12_of_prim (δ c : ℝ) {g : ℝ → ℝ} (hg : MemLp g 2 μI) :
    ∃ x : WW δ, (incl δ x : REF.MI → ℝ) =ᵐ[νIcc] fun p : REF.MI ↦ prim c g (p:ℝ) := by
  -- read the density as zero off `[0,1]`, so that its primitive is continuous
  set G : ℝ → ℝ := Set.indicator (Set.Icc (0:ℝ) 1) g with hGdef
  have hGae : G =ᵐ[μI] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hGdef, Set.indicator_of_mem ht]
  have hGmem : MemLp G 2 μI := hg.ae_eq hGae.symm
  have hGint : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b ↦
    Integrable.intervalIntegrable
      (IntegrableOn.integrable_indicator (hg.integrable (by norm_num)) measurableSet_Icc)
  have hψcont : Continuous (prim c G) :=
    continuous_const.add (intervalIntegral.continuous_primitive hGint 0)
  have hψμI : MemLp (prim c G) 2 μI := memLp_of_continuous hψcont
  -- approximate the density by bounded continuous functions
  have hstep : ∀ n : ℕ, ∃ u : BoundedContinuousFunction ℝ ℝ,
      eLpNorm (G - (u : ℝ → ℝ)) 2 μI ≤ ENNReal.ofReal (1/(n+1)) := by
    intro n
    have hpos : (0:ℝ) < 1/(n+1) := by positivity
    obtain ⟨u, hu, -⟩ := hGmem.exists_boundedContinuous_eLpNorm_sub_le (by simp)
      (ε := ENNReal.ofReal (1/(n+1)))
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hpos)
    exact ⟨u, hu⟩
  choose u hu using hstep
  have hUmem : ∀ n : ℕ, MemLp ((u n : ℝ → ℝ)) 2 μI :=
    fun n ↦ memLp_of_continuous (u n).continuous
  have hdist : ∀ n : ℕ, (eLpNorm ((u n : ℝ → ℝ) - G) 2 μI).toReal ≤ 1/(n+1) := by
    intro n
    have hneg : ((u n : ℝ → ℝ) - G) = -(G - (u n : ℝ → ℝ)) := by funext t; simp
    rw [hneg, eLpNorm_neg]
    calc (eLpNorm (G - (u n : ℝ → ℝ)) 2 μI).toReal
        ≤ (ENNReal.ofReal (1/(n+1))).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu n)
      _ = 1/(n+1) := ENNReal.toReal_ofReal (by positivity)
  -- the carrier elements are Cauchy, hence converge in the completion
  have hCauchy : CauchySeq (fun n ↦ primElt δ c (u n).continuous) := by
    have hUlim : Tendsto (fun n ↦ (hUmem n).toLp ((u n : ℝ → ℝ))) atTop (𝓝 (hGmem.toLp G)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
      exact hdist n
    have hUcauchy : CauchySeq (fun n ↦ (hUmem n).toLp ((u n : ℝ → ℝ))) := hUlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hUcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hUcauchy (ε/3) (by linarith)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 : ‖primElt δ c (u m).continuous - primElt δ c (u n).continuous‖
        ≤ 2 * (eLpNorm ((u m : ℝ → ℝ) - (u n : ℝ → ℝ)) 2 μI).toReal :=
      norm_primElt_sub_le δ c (u m).continuous (u n).continuous
    have h2 : dist ((hUmem m).toLp ((u m : ℝ → ℝ))) ((hUmem n).toLp ((u n : ℝ → ℝ)))
        = (eLpNorm ((u m : ℝ → ℝ) - (u n : ℝ → ℝ)) 2 μI).toReal := by
      rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    have h3 := hN m hm n hn
    rw [h2] at h3
    rw [dist_eq_norm]
    linarith
  have hCoeCauchy : CauchySeq (fun n ↦ ((primElt δ c (u n).continuous : WW δ))) := by
    rw [Metric.cauchySeq_iff] at hCauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchy ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [UniformSpace.Completion.dist_eq]; exact hN m hm n hn⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hCoeCauchy
  refine ⟨x, ?_⟩
  -- the image of the limit is the primitive
  have hψmem0 : MemLp (fun p : REF.MI ↦ prim c G (p:ℝ)) 2
      (mu0 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ) := by
    rw [mu0_eq]
    exact hψμI.comp_measurePreserving measurePreserving_val
  have hstep2 : ∀ n : ℕ, ‖incl δ ((primElt δ c (u n).continuous : WW δ)) - hψmem0.toLp _‖
      ≤ (eLpNorm ((u n : ℝ → ℝ) - G) 2 μI).toReal := by
    intro n
    rw [inclusionW12_coe, ← MemLp.toLp_sub, Lp.norm_toLp]
    have hcontdiff : Continuous (pull (C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1
        (fun _ : REF.MI ↦ (1:ℝ)) δ (primElt δ c (u n).continuous)
          - fun p : REF.MI ↦ prim c G (p:ℝ))) := by
      show Continuous (pf (primElt δ c (u n).continuous) - fun t : ℝ ↦
        prim c G ((Set.projIcc (0:ℝ) 1 zero_le_one t : REF.MI) : ℝ))
      exact (continuous_pf _).sub (hψcont.comp (continuous_subtype_val.comp continuous_projIcc))
    have hmeas : eLpNorm (C1dT.fn (𝓡∂ 1) (volume : Measure REF.E1) b1
          (fun _ : REF.MI ↦ (1:ℝ)) δ (primElt δ c (u n).continuous)
            - fun p : REF.MI ↦ prim c G (p:ℝ)) 2
          (mu0 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ)
        = eLpNorm (prim c (u n : ℝ → ℝ) - prim c G) 2 μI := by
      rw [mu0_eq, eLpNorm_pull _ hcontdiff.aestronglyMeasurable]
      refine eLpNorm_congr_Icc (fun t ht ↦ ?_)
      show pf (primElt δ c (u n).continuous) t
          - prim c G ((Set.projIcc (0:ℝ) 1 zero_le_one t : REF.MI) : ℝ)
        = prim c (u n : ℝ → ℝ) t - prim c G t
      rw [pf_primElt δ c (u n).continuous ht, coe_projIcc_mem ht]
    rw [hmeas]
    have hmem : MemLp (prim c (u n : ℝ → ℝ) - prim c G) 2 μI :=
      (memLp_of_continuous (continuous_prim (u n).continuous c)).sub hψμI
    have hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |(prim c (u n : ℝ → ℝ) - prim c G) t|
        ≤ (eLpNorm ((u n : ℝ → ℝ) - G) 2 μI).toReal := by
      intro t ht
      have hsub : ∫ s in (0:ℝ)..t, ((u n : ℝ → ℝ) - G) s
          = (∫ s in (0:ℝ)..t, (u n : ℝ → ℝ) s) - ∫ s in (0:ℝ)..t, G s :=
        intervalIntegral.integral_sub ((u n).continuous.intervalIntegrable 0 t) (hGint 0 t)
      have hbb := abs_intervalIntegral_le ((hUmem n).sub hGmem) ht
      rw [hsub] at hbb
      show |prim c (u n : ℝ → ℝ) t - prim c G t| ≤ _
      unfold prim
      have hid : c + (∫ s in (0:ℝ)..t, (u n : ℝ → ℝ) s) - (c + ∫ s in (0:ℝ)..t, G s)
          = (∫ s in (0:ℝ)..t, (u n : ℝ → ℝ) s) - ∫ s in (0:ℝ)..t, G s := by ring
      rw [hid]
      exact hbb
    have hfin := norm_toLp_le_of_bound hmem ENNReal.toReal_nonneg hb
    rwa [Lp.norm_toLp] at hfin
  have hlimit : Tendsto (fun n : ℕ ↦ ‖x - ((primElt δ c (u n).continuous : WW δ))‖
      + (eLpNorm ((u n : ℝ → ℝ) - G) 2 μI).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ‖x - ((primElt δ c (u n).continuous : WW δ))‖)
        atTop (𝓝 0) := by
      have h := tendsto_iff_norm_sub_tendsto_zero.1 hx
      simpa only [norm_sub_rev] using h
    have h2 : Tendsto (fun n : ℕ ↦ (eLpNorm ((u n : ℝ → ℝ) - G) 2 μI).toReal) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ ENNReal.toReal_nonneg) hdist tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h1.add h2
  have hzero : ‖incl δ x - hψmem0.toLp _‖ ≤ 0 := by
    refine ge_of_tendsto hlimit (Filter.Eventually.of_forall (fun n ↦ ?_))
    calc ‖incl δ x - hψmem0.toLp _‖
        ≤ ‖incl δ x - incl δ ((primElt δ c (u n).continuous : WW δ))‖
          + ‖incl δ ((primElt δ c (u n).continuous : WW δ)) - hψmem0.toLp _‖ := by
          simpa [dist_eq_norm] using dist_triangle (incl δ x)
            (incl δ ((primElt δ c (u n).continuous : WW δ))) (hψmem0.toLp _)
      _ ≤ ‖x - ((primElt δ c (u n).continuous : WW δ))‖
          + (eLpNorm ((u n : ℝ → ℝ) - G) 2 μI).toReal := by
          refine add_le_add ?_ (hstep2 n)
          rw [← map_sub]
          exact norm_inclusionW12_le _ _ _ _ _ _
  have heq : incl δ x = hψmem0.toLp _ := by
    have hle := le_antisymm hzero (norm_nonneg _)
    rwa [norm_eq_zero, sub_eq_zero] at hle
  have hfun : (fun p : REF.MI ↦ prim c G (p:ℝ)) = fun p : REF.MI ↦ prim c g (p:ℝ) := by
    funext p
    exact prim_indicator_eq p.2
  rw [heq, ← mu0_eq δ, ← hfun]
  exact hψmem0.coeFn_toLp

/-- **The identification.**  The image of `W^{1,2}_δ` in `L²_δ` is exactly the set of `L²`
classes of primitives of `L²` densities — the classical Sobolev space `H¹([0,1])`.  This is the
Meyers–Serrin theorem `H = W` for the witness: the abstract completion of `SobolevW12` has been
identified with a concrete function space, with no weak derivative anywhere in sight. -/
theorem mem_range_incl_iff (δ : ℝ)
    (φ : Lp ℝ 2 (mu0 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1
      (fun _ : REF.MI ↦ (1:ℝ)) δ)) :
    (∃ x : WW δ, incl δ x = φ) ↔
      ∃ (c : ℝ) (g : ℝ → ℝ), MemLp g 2 μI ∧
        (φ : REF.MI → ℝ) =ᵐ[νIcc] fun p : REF.MI ↦ prim c g (p:ℝ) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact exists_prim_of_W12 δ x
  · rintro ⟨c, g, hg, hφ⟩
    obtain ⟨x, hx⟩ := exists_W12_of_prim δ c hg
    refine ⟨x, Lp.ext ?_⟩
    rw [← mu0_eq δ] at hx hφ
    exact hx.trans hφ.symm

end Identify

end Icc


end SteklovLean.MS


/-! ###################  REFUTER PROBES  ################### -/

namespace RefuterCheck

open SteklovLean.MS SteklovLean.Pointwise REF SteklovLean.Pointwise.Icc

noncomputable section

section Std
attribute [local instance] REF.RBstd

/-- **the injectivity has teeth.**  The element built in `SobolevW12` — the coordinate function,
whose gradient slot is nonzero — has NONZERO image in `L²_δ`.  So the theorem is not the empty
statement that an injection out of a zero space is injective. -/
theorem incl_coordElt_ne_zero (δ : ℝ) :
    inclusionW12 (M := REF.MI) (𝓡∂ 1) (volume : Measure REF.E1) b1 (fun _ : REF.MI ↦ (1:ℝ)) δ
      ((coordElt δ : WT δ)) ≠ 0 := by
  intro h
  refine coordElt_ne_zero δ (SteklovLean.MS.Icc.injective_inclusionW12_witness δ ?_)
  rw [h, map_zero]

end Std

end

end RefuterCheck

section AxiomAudit
/-- info: 'SteklovLean.MS.injective_inclusionW12_iff_gradClosable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.injective_inclusionW12_iff_gradClosable
/-- info: 'SteklovLean.MS.closable_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.closable_line
/-- info: 'SteklovLean.MS.Icc.one_eq_Xc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.Icc.one_eq_Xc
/-- info: 'SteklovLean.MS.Icc.hasDerivAt_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.Icc.hasDerivAt_pull
/-- info: 'SteklovLean.MS.Icc.map_val_νIcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.Icc.map_val_νIcc
/-- info: 'SteklovLean.MS.Icc.gradClosable_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.Icc.gradClosable_witness
/-- info: 'SteklovLean.MS.Icc.injective_inclusionW12_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.Icc.injective_inclusionW12_witness
/-- info: 'SteklovLean.MS.Icc.hasContGrad_iff_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.Icc.hasContGrad_iff_contMDiff
/-- info: 'SteklovLean.MS.Icc.mem_C1d_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.Icc.mem_C1d_iff
/-- info: 'SteklovLean.MS.Icc.exists_prim_of_W12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.Icc.exists_prim_of_W12
/-- info: 'SteklovLean.MS.Icc.exists_W12_of_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.Icc.exists_W12_of_prim
/-- info: 'SteklovLean.MS.Icc.mem_range_incl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MS.Icc.mem_range_incl_iff
/-- info: 'RefuterCheck.incl_coordElt_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefuterCheck.incl_coordElt_ne_zero
end AxiomAudit
