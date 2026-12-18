module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.EuclideanClosable
public import Mathlib.Analysis.Convolution

@[expose] public section

/-!
# The weak derivative

Mathlib has no weak derivative, under any spelling.  Its only Sobolev space is the Bessel-potential
`TemperedDistribution.MemSobolev`: a `Prop` on tempered distributions, hard-wired to `volume` on all
of a finite-dimensional space, unbundled, unnormed, not complete, not local, not weighted.  Nothing
in it can express "`u` has a weak derivative".

That is the first of the three theorems standing between this package and the Meyers–Serrin
identification `H = W` for `SteklovLean.SobolevW12` — and it is the one now within reach, because
both of its ingredients were built for the closability argument:

* integration by parts against a test function, `SteklovLean.EuclideanClosable`'s
  `integral_fderiv_mul_test`, which shows a `C¹` function *has* a weak derivative;
* the fundamental lemma of the calculus of variations, which makes it *unique*.

The derivative here is directional — along a fixed vector `v` — which is what the closability
argument produces in a chart and what a Sobolev norm integrates.

## Junk-value warning

`HasWeakLineDerivAt` is stated with bare integrals, and Lean's `∫` returns `0` for a
non-integrable function.  So the predicate alone says nothing about a wild `f`, exactly as
`SteklovLean.SobolevObstruction` warns for the pointwise `W^{1,2}`.  Every theorem below that needs
the integrals to mean something carries `LocallyIntegrable` or an integrability hypothesis
explicitly; none is hidden in the definition.

## Main results

* `HasWeakLineDerivAt` — the definition.
* `hasWeakLineDerivAt_of_differentiable` — a `C¹` function is weakly differentiable, with the
  classical derivative.
* `HasWeakLineDerivAt.unique` — the weak derivative is unique almost everywhere.
* `HasWeakLineDerivAt.add`, `.const_mul`, `.congr` — the calculus.
* `hasWeakLineDerivAt_const` — constants have derivative zero.
-/

open MeasureTheory Filter Set Function
open scoped Topology ContDiff BigOperators ENNReal

noncomputable section

namespace SteklovLean.WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **`g` is the weak derivative of `f` in the direction `v`**: integration by parts holds against
every smooth compactly supported test function. -/
def HasWeakLineDerivAt (μ : Measure E) (f g : E → ℝ) (v : E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, f x * (fderiv ℝ φ x v) ∂μ = - ∫ x, g x * φ x ∂μ

/-- A weak directional derivative tested only against smooth compact functions whose topological
support stays in `U`.  This is the local form appropriate for an honest chart overlap: it keeps
the same raw-Haar integration-by-parts convention as `HasWeakLineDerivAt`, while making the
admissible test domain explicit instead of falsely asserting a global derivative. -/
def HasWeakLineDerivAtOn (μ : Measure E) (f g : E → ℝ) (v : E) (U : Set E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x, f x * (fderiv ℝ φ x v) ∂μ = - ∫ x, g x * φ x ∂μ

/-- A local weak derivative together with explicit `L²` control of both displayed functions on
every compact subset of its test domain.  The compact measures are restrictions of the same
measure used in integration by parts, so this records local integrability without silently
promoting it to a global statement. -/
def HasWeakLineDerivAtOnLocallyL2 (μ : Measure E) (f g : E → ℝ) (v : E) (U : Set E) : Prop :=
  HasWeakLineDerivAtOn μ f g v U ∧
    ∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp f 2 (μ.restrict K) ∧ MemLp g 2 (μ.restrict K)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A local weak identity is unchanged when its two representatives agree on the displayed test
domain.  Unlike global a.e. congruence, this uses the test-support inclusion explicitly, so it
does not assert equality outside `U`. -/
theorem HasWeakLineDerivAtOn.congr_on {f f' g g' : E → ℝ} {v : E} {U : Set E}
    (h : HasWeakLineDerivAtOn μ f g v U)
    (hf : ∀ x ∈ U, f x = f' x) (hg : ∀ x ∈ U, g x = g' x) :
    HasWeakLineDerivAtOn μ f' g' v U := by
  intro φ hφ hφc hφU
  have e1 : ∫ x, f' x * fderiv ℝ φ x v ∂μ =
      ∫ x, f x * fderiv ℝ φ x v ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change f' x * fderiv ℝ φ x v = f x * fderiv ℝ φ x v
    by_cases hderiv : fderiv ℝ φ x v = 0
    · simp [hderiv]
    · rw [← hf x (hφU (EuclideanClosable.tsupport_fderiv_apply_subset v
        (subset_tsupport _ hderiv)))]
  have e2 : ∫ x, g' x * φ x ∂μ = ∫ x, g x * φ x ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change g' x * φ x = g x * φ x
    by_cases hphi : φ x = 0
    · simp [hphi]
    · rw [← hg x (hφU (subset_tsupport _ hphi))]
  rw [e1, e2]
  exact h φ hφ hφc hφU

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Local weak Leibniz rule against a smooth multiplier.**  The test function is multiplied
by the coefficient before using the local weak identity; `tsupport_mul_subset_right` is the
reason that this remains an admissible test on `U`.  The three pairing-integrability hypotheses
remain explicit, so this theorem does not obtain a second derivative or an `L²` bound merely
from the bare local integral identity. -/
theorem HasWeakLineDerivAtOn.mul_smooth {f g psi : E → ℝ} {v : E} {U : Set E}
    (h : HasWeakLineDerivAtOn μ f g v U) (hpsi : ContDiff ℝ ∞ psi)
    (hint1 : ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x ↦ psi x * f x * fderiv ℝ phi x v) μ)
    (hint2 : ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x ↦ f x * fderiv ℝ psi x v * phi x) μ)
    (hint3 : ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x ↦ psi x * g x * phi x) μ) :
    HasWeakLineDerivAtOn μ (fun x ↦ psi x * f x)
      (fun x ↦ psi x * g x + f x * fderiv ℝ psi x v) v U := by
  intro phi hphi hphic hphiU
  have htest : ContDiff ℝ ∞ (fun x ↦ psi x * phi x) := hpsi.mul hphi
  have htestc : HasCompactSupport (fun x ↦ psi x * phi x) := hphic.mul_left
  have htestU : tsupport (fun x ↦ psi x * phi x) ⊆ U :=
    tsupport_mul_subset_right.trans hphiU
  have hprodDeriv (x : E) :
      fderiv ℝ (fun y ↦ psi y * phi y) x v =
        psi x * fderiv ℝ phi x v + fderiv ℝ psi x v * phi x := by
    have hmul :=
      ((hpsi.differentiable (by simp) x).hasFDerivAt.mul
        (hphi.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (psi * phi) x v = _
    simpa [mul_comm] using congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hmul
  have hleft :
      ∫ x, f x * fderiv ℝ (fun y ↦ psi y * phi y) x v ∂μ =
        ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ := by
    rw [← integral_add (hint1 phi hphi hphic hphiU) (hint2 phi hphi hphic hphiU)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change f x * (fderiv ℝ (fun y ↦ psi y * phi y) x v) = _
    rw [hprodDeriv]
    ring
  have hweak := h (fun x ↦ psi x * phi x) htest htestc htestU
  rw [hleft] at hweak
  have hweak' :
      ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ =
        -∫ x, psi x * g x * phi x ∂μ := by
    calc
      ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ =
          -∫ x, g x * (psi x * phi x) ∂μ := hweak
      _ = -∫ x, psi x * g x * phi x ∂μ := by
        congr 1
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        ring
  have htargetleft :
      ∫ x, (psi x * f x) * fderiv ℝ phi x v ∂μ =
        ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have htargetright :
      ∫ x, (psi x * g x + f x * fderiv ℝ psi x v) * phi x ∂μ =
        ∫ x, psi x * g x * phi x ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ := by
    rw [← integral_add (hint3 phi hphi hphic hphiU) (hint2 phi hphi hphic hphiU)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [htargetleft, htargetright]
  linarith [hweak']

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Local weak derivatives are additive once all four compact-test pairings are genuinely
integrable on the stated domain.  The hypotheses are not redundant: without them Lean's bare
integrals can take their zero junk value, so this does not silently create an identity for an
arbitrary pair of functions. -/
theorem HasWeakLineDerivAtOn.add {f₁ f₂ g₁ g₂ : E → ℝ} {v : E} {U : Set E}
    (h₁ : HasWeakLineDerivAtOn μ f₁ g₁ v U) (h₂ : HasWeakLineDerivAtOn μ f₂ g₂ v U)
    (hf₁ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ f₁ x * (fderiv ℝ φ x v)) μ)
    (hf₂ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ f₂ x * (fderiv ℝ φ x v)) μ)
    (hg₁ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ g₁ x * φ x) μ)
    (hg₂ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ g₂ x * φ x) μ) :
    HasWeakLineDerivAtOn μ (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) v U := by
  intro φ hφ hφc hφU
  have hsplitf : ∫ x, (f₁ x + f₂ x) * (fderiv ℝ φ x v) ∂μ
      = ∫ x, f₁ x * (fderiv ℝ φ x v) ∂μ + ∫ x, f₂ x * (fderiv ℝ φ x v) ∂μ := by
    rw [← integral_add (hf₁ φ hφ hφc hφU) (hf₂ φ hφ hφc hφU)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hsplitg : ∫ x, (g₁ x + g₂ x) * φ x ∂μ
      = ∫ x, g₁ x * φ x ∂μ + ∫ x, g₂ x * φ x ∂μ := by
    rw [← integral_add (hg₁ φ hφ hφc hφU) (hg₂ φ hφ hφc hφU)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [hsplitf, hsplitg, h₁ φ hφ hφc hφU, h₂ φ hφ hφc hφU]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A finite coordinate sum of local weak identities has the summed local weak derivative when
each component has the required compact-test pairings.  This is only the algebraic assembly
needed for a chart-transition coefficient: it makes no claim that a varying-coordinate weak
identity has already been transported through a nonlinear chart map. -/
theorem HasWeakLineDerivAtOn.finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → E → ℝ} {v : E} {U : Set E}
    (h : ∀ i, HasWeakLineDerivAtOn μ (f i) (g i) v U)
    (hf : ∀ i (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ f i x * fderiv ℝ φ x v) μ)
    (hg : ∀ i (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ g i x * φ x) μ) :
    HasWeakLineDerivAtOn μ (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, g i x) v U := by
  induction s using Finset.induction_on with
  | empty =>
      intro φ _ _ _
      simp
  | @insert a s ha ih =>
      have hfSum : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          Integrable (fun x ↦ (∑ i ∈ s, f i x) * fderiv ℝ φ x v) μ := by
        intro φ hφ hφc hφU
        simpa only [Finset.sum_mul] using
          integrable_finsetSum s (fun i _ ↦ hf i φ hφ hφc hφU)
      have hgSum : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          Integrable (fun x ↦ (∑ i ∈ s, g i x) * φ x) μ := by
        intro φ hφ hφc hφU
        simpa only [Finset.sum_mul] using
          integrable_finsetSum s (fun i _ ↦ hg i φ hφ hφc hφU)
      have hsum := (h a).add ih (hf a) hfSum (hg a) hgSum
      simpa [Finset.sum_insert, ha] using hsum

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A function whose topological support lies in a measurable set has the same integral for the
raw measure and for its restriction to that set.  This is the elementary measure seam needed to
compare chart-local weak identities on an overlap; it does not move a derivative through a chart
map or infer integrability. -/
theorem integral_restrict_eq_integral_of_tsupport_subset {F : E → ℝ} {K : Set E}
    (hK : MeasurableSet K) (hFK : tsupport F ⊆ K) :
    ∫ x, F x ∂(μ.restrict K) = ∫ x, F x ∂μ := by
  rw [← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hxK : x ∈ K
  · simp [hxK]
  · have hzero : F x = 0 := by
      by_contra hFx
      exact hxK (hFK (subset_tsupport _ hFx))
    simp [hxK, hzero]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A local weak identity may be read against a measurable restricted measure when its whole
test domain lies in the restriction set.  The proof changes only the two compact-test integrals;
in particular it neither extends the test domain nor supplies a global weak derivative. -/
theorem HasWeakLineDerivAtOn.restrict_measure {f g : E → ℝ} {v : E} {U K : Set E}
    (H : HasWeakLineDerivAtOn μ f g v U) (hK : MeasurableSet K) (hUK : U ⊆ K) :
    HasWeakLineDerivAtOn (μ.restrict K) f g v U := by
  intro φ hφ hφc hφU
  rw [integral_restrict_eq_integral_of_tsupport_subset hK
      ((tsupport_mul_subset_right.trans
        (EuclideanClosable.tsupport_fderiv_apply_subset v)).trans (hφU.trans hUK)),
    integral_restrict_eq_integral_of_tsupport_subset hK
      (tsupport_mul_subset_right.trans (hφU.trans hUK))]
  exact H φ hφ hφc hφU

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A compact-local weak `L²` witness restricts to a smaller explicit test domain.  Both the
weak identity and every compact `L²` pair are reused only through the displayed inclusion; this
does not extend the witness or its estimates beyond the original domain. -/
theorem HasWeakLineDerivAtOnLocallyL2.restrict {f g : E → ℝ} {v : E} {U V : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hVU : V ⊆ U) :
    HasWeakLineDerivAtOnLocallyL2 μ f g v V := by
  refine ⟨?_, ?_⟩
  · intro φ hφ hφc hφV
    exact H.1 φ hφ hφc (hφV.trans hVU)
  · intro K hK hKV
    exact H.2 K hK (hKV.trans hVU)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A compact-local weak `L²` witness may be compared on a measurable restricted measure when
its test domain lies in that set.  Every compact `L²` slot is transferred by the literal iterated
restriction equality, so this makes no weighted estimate or atlas-gluing claim. -/
theorem HasWeakLineDerivAtOnLocallyL2.restrict_measure {f g : E → ℝ} {v : E} {U K : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hK : MeasurableSet K) (hUK : U ⊆ K) :
    HasWeakLineDerivAtOnLocallyL2 (μ.restrict K) f g v U := by
  refine ⟨H.1.restrict_measure hK hUK, ?_⟩
  intro L hL hLU
  rcases H.2 L hL hLU with ⟨hf, hg⟩
  rw [Measure.restrict_restrict_of_subset (hLU.trans hUK)]
  exact ⟨hf, hg⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A compact-local weak directional derivative is linear in a scalar multiple of its direction.
Both the weak identity and its local `L²` derivative slot are rescaled explicitly; this does not
combine distinct directions or introduce any chart-transition statement. -/
theorem HasWeakLineDerivAtOnLocallyL2.const_smul_direction
    {f g : E → ℝ} {v : E} {U : Set E} (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (c : ℝ) :
    HasWeakLineDerivAtOnLocallyL2 μ f (fun x ↦ c * g x) (c • v) U := by
  refine ⟨?_, ?_⟩
  · intro φ hφ hφc hφU
    have h := H.1 φ hφ hφc hφU
    calc
      ∫ x, f x * fderiv ℝ φ x (c • v) ∂μ = c * ∫ x, f x * fderiv ℝ φ x v ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change f x * (fderiv ℝ φ x) (c • v) = c * (f x * (fderiv ℝ φ x) v)
        rw [(fderiv ℝ φ x).map_smul]
        ring
      _ = c * (- ∫ x, g x * φ x ∂μ) := by rw [h]
      _ = - ∫ x, (c * g x) * φ x ∂μ := by
        rw [mul_neg, ← integral_const_mul]
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        ring
  · intro K hK hKU
    rcases H.2 K hK hKU with ⟨hf, hg⟩
    exact ⟨hf, hg.const_mul c⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The compact-local `L²` interface is stable under pointwise replacement on its test domain.
The restrictions in the conclusion are essential: no equality or integrability is claimed outside
the displayed domain. -/
theorem HasWeakLineDerivAtOnLocallyL2.congr_on {f f' g g' : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U)
    (hf : ∀ x ∈ U, f x = f' x) (hg : ∀ x ∈ U, g x = g' x) :
    HasWeakLineDerivAtOnLocallyL2 μ f' g' v U := by
  refine ⟨H.1.congr_on hf hg, ?_⟩
  intro K hK hKU
  rcases H.2 K hK hKU with ⟨hfK, hgK⟩
  refine ⟨hfK.ae_eq ?_, hgK.ae_eq ?_⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hf x (hKU hx)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hg x (hKU hx)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A global weak derivative restricts to every explicit local test domain. -/
theorem HasWeakLineDerivAt.toOn {f g : E → ℝ} {v : E} {U : Set E}
    (h : HasWeakLineDerivAt μ f g v) : HasWeakLineDerivAtOn μ f g v U := by
  intro φ hφ hφc _
  exact h φ hφ hφc

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- A cutoff-localized `L²` function is `L²` on every set where the cutoff is identically one.
This is a measure restriction statement, not a global integrability upgrade. -/
theorem memLp_restrict_of_memLp_mul_eq_one_on {q χ : E → ℝ} {K : Set E}
    (hK : MeasurableSet K) (hqχ : MemLp (fun x ↦ q x * χ x) 2 μ)
    (hχK : ∀ x ∈ K, χ x = 1) :
    MemLp q 2 (μ.restrict K) := by
  apply hqχ.restrict K |>.ae_eq
  filter_upwards [ae_restrict_mem hK] with x hx
  rw [hχK x hx, mul_one]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- A cutoff-localized `L²` function on a restricted measure is `L²` on any smaller measurable
restriction where the cutoff is one.  The explicit inclusion is what turns the iterated
restriction back into the literal smaller restriction; no global integrability is asserted. -/
theorem memLp_restrict_of_memLp_mul_eq_one_on_restrict {q χ : E → ℝ} {U K : Set E}
    (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hqχ : MemLp (fun x ↦ q x * χ x) 2 (μ.restrict U))
    (hχK : ∀ x ∈ K, χ x = 1) :
    MemLp q 2 (μ.restrict K) := by
  have hlocal := memLp_restrict_of_memLp_mul_eq_one_on (μ := μ.restrict U) hK hqχ hχK
  rw [Measure.restrict_restrict_of_subset hKU] at hlocal
  exact hlocal

/-- `h` is the weak second directional derivative of `f`, obtained by first differentiating along
`v` to `g` and then along `w` to `h`.  Both weak identities are retained explicitly, so no
integrability information is hidden in the bare integral equations. -/
def HasWeakSecondLineDerivAt (μ : Measure E) (f g h : E → ℝ) (v w : E) : Prop :=
  HasWeakLineDerivAt μ f g v ∧ HasWeakLineDerivAt μ g h w

/-- A weak second directional derivative tested only against compact smooth functions supported
in `U`.  Both integration-by-parts identities are localized to the same explicit test domain;
this does not assert a global second weak derivative. -/
def HasWeakSecondLineDerivAtOn (μ : Measure E) (f g h : E → ℝ) (v w : E) (U : Set E) : Prop :=
  HasWeakLineDerivAtOn μ f g v U ∧ HasWeakLineDerivAtOn μ g h w U

/-- A local second weak derivative whose base, first-, and second-derivative representatives are
all `L²` on every compact subset of the displayed test domain.  The three slots retain the raw
measure used in the weak identities; no weighted or overlap transport is implicit. -/
def HasWeakSecondLineDerivAtOnLocallyL2
    (μ : Measure E) (f g h : E → ℝ) (v w : E) (U : Set E) : Prop :=
  HasWeakSecondLineDerivAtOn μ f g h v w U ∧
    ∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp f 2 (μ.restrict K) ∧ MemLp g 2 (μ.restrict K) ∧ MemLp h 2 (μ.restrict K)

/-- A compact-local second weak identity together with three explicitly supplied `L²` slots.
The weak identity and its raw compact-local `L²` control remain tied to `weakMu`; `mu0`, `mu1`,
and `mu2` record the separate zeroth, first, and second slots used by a weighted Sobolev norm.
This definition makes no relation among those measures and does not upgrade a local witness to a
global derivative. -/
def HasWeightedSecondLineDerivAtOnLocallyL2
    (weakMu mu0 mu1 mu2 : Measure E) (f g h : E → ℝ) (v w : E) (U : Set E) : Prop :=
  HasWeakSecondLineDerivAtOnLocallyL2 weakMu f g h v w U ∧
    MemLp f 2 mu0 ∧ MemLp g 2 mu1 ∧ MemLp h 2 mu2

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Package a genuine compact-local weak witness with independently established three-slot
`L²` estimates.  The estimates are hypotheses rather than inferred from the weak identity, so
this cannot hide a weighted measure comparison or a chart-transition rule. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.withWeightedSlots
    {mu0 mu1 mu2 : Measure E} {f g h : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U)
    (hf : MemLp f 2 mu0) (hg : MemLp g 2 mu1) (hh : MemLp h 2 mu2) :
    HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g h v w U :=
  ⟨H, hf, hg, hh⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Two first weak derivatives on the same local test domain assemble into the corresponding
ordered second weak derivative.  The compact-local `L²` slots are obtained from the two supplied
local witnesses only; no commutation of directions or new regularity is asserted. -/
theorem HasWeakLineDerivAtOnLocallyL2.second
    {f g h : E → ℝ} {v w : E} {U : Set E}
    (Hfg : HasWeakLineDerivAtOnLocallyL2 μ f g v U)
    (Hgh : HasWeakLineDerivAtOnLocallyL2 μ g h w U) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U := by
  refine ⟨⟨Hfg.1, Hgh.1⟩, ?_⟩
  intro K hK hKU
  rcases Hfg.2 K hK hKU with ⟨hfK, hgK⟩
  rcases Hgh.2 K hK hKU with ⟨_, hhK⟩
  exact ⟨hfK, hgK, hhK⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A compact-local ordered second weak derivative restricts to a smaller explicit test domain.
Both first-order pieces are restricted before recomposition, so no weak identity or `L²` slot is
extended beyond the smaller domain. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.restrict
    {f g h : E → ℝ} {v w : E} {U V : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U) (hVU : V ⊆ U) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w V := by
  have Hfg : HasWeakLineDerivAtOnLocallyL2 μ f g v U := by
    refine ⟨H.1.1, ?_⟩
    intro K hK hKU
    rcases H.2 K hK hKU with ⟨hf, hg, _⟩
    exact ⟨hf, hg⟩
  have Hgh : HasWeakLineDerivAtOnLocallyL2 μ g h w U := by
    refine ⟨H.1.2, ?_⟩
    intro K hK hKU
    rcases H.2 K hK hKU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  exact (Hfg.restrict hVU).second (Hgh.restrict hVU)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A compact-local ordered second weak witness may be read on a measurable restricted measure
when the full test domain lies in that set.  This is obtained by applying the first-order
restricted-measure transport twice and then recomposing; it neither identifies atlas charts nor
claims an atlas-wide Sobolev completion. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.restrict_measure
    {f g h : E → ℝ} {v w : E} {U K : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U)
    (hK : MeasurableSet K) (hUK : U ⊆ K) :
    HasWeakSecondLineDerivAtOnLocallyL2 (μ.restrict K) f g h v w U := by
  have Hfg : HasWeakLineDerivAtOnLocallyL2 μ f g v U := by
    refine ⟨H.1.1, ?_⟩
    intro L hL hLU
    rcases H.2 L hL hLU with ⟨hf, hg, _⟩
    exact ⟨hf, hg⟩
  have Hgh : HasWeakLineDerivAtOnLocallyL2 μ g h w U := by
    refine ⟨H.1.2, ?_⟩
    intro L hL hLU
    rcases H.2 L hL hLU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  exact (Hfg.restrict_measure hK hUK).second (Hgh.restrict_measure hK hUK)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A compact-local second weak derivative is linear in a scalar multiple of its second
direction.  The first weak identity is unchanged, while the second representative and its local
`L²` slot are rescaled explicitly.  This does not exchange the ordered directions. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.const_smul_second_direction
    {f g h : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U) (c : ℝ) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f g (fun x ↦ c * h x) v (c • w) U := by
  have Hgh : HasWeakLineDerivAtOnLocallyL2 μ g h w U := by
    refine ⟨H.1.2, ?_⟩
    intro K hK hKU
    rcases H.2 K hK hKU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  refine ⟨⟨H.1.1, (Hgh.const_smul_direction c).1⟩, ?_⟩
  intro K hK hKU
  rcases H.2 K hK hKU with ⟨hf, hg, hh⟩
  exact ⟨hf, hg, hh.const_mul c⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A pointwise replacement of the middle representative on the local test domain may be made
before composing two first weak derivatives.  This is only representative congruence followed by
ordered composition, so it neither identifies derivatives outside the domain nor swaps them. -/
theorem HasWeakLineDerivAtOnLocallyL2.second_congr_on
    {f g g' h : E → ℝ} {v w : E} {U : Set E}
    (Hfg : HasWeakLineDerivAtOnLocallyL2 μ f g v U)
    (Hgh : HasWeakLineDerivAtOnLocallyL2 μ g' h w U)
    (hg : ∀ x ∈ U, g x = g' x) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f g' h v w U :=
  (Hfg.congr_on (fun _ _ ↦ rfl) hg).second Hgh

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- For a finite family of first representatives, pointwise existence of the second local weak
witnesses can be assembled into one indexed family of second representatives.  This is classical
choice over the displayed finite directions only; it asserts neither cross-direction equality nor
global compatibility. -/
theorem exists_second_family_of_forall {ι : Type*} [Fintype ι]
    {f : E → ℝ} {L : ι → E → ℝ} {v : ι → E} {U : Set E}
    (H : ∀ i j, ∃ D : E → ℝ,
      HasWeakSecondLineDerivAtOnLocallyL2 μ f (L i) D (v i) (v j) U) :
    ∃ D : ι → ι → E → ℝ, ∀ i j,
      HasWeakSecondLineDerivAtOnLocallyL2 μ f (L i) (D i j) (v i) (v j) U := by
  classical
  choose D hD using H
  exact ⟨D, hD⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A global weak second derivative restricts to every explicit local test domain. -/
theorem HasWeakSecondLineDerivAt.toOn {f g h : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAt μ f g h v w) :
    HasWeakSecondLineDerivAtOn μ f g h v w U :=
  ⟨H.1.toOn, H.2.toOn⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A global iterated weak derivative with all three genuine `L²` slots gives the compact-local
second weak interface on every explicit test domain.  The conclusion is obtained only by
restricting the existing slots, so it supplies no new global estimate and no chart transport. -/
theorem HasWeakSecondLineDerivAt.toOnLocallyL2 {f g h : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAt μ f g h v w)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U := by
  refine ⟨H.toOn, ?_⟩
  intro K _ _
  exact ⟨hf.restrict K, hg.restrict K, hh.restrict K⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A local iterated weak identity is unchanged when all three representatives agree on its
test domain.  This is the second-order counterpart of `HasWeakLineDerivAtOn.congr_on`; it does
not transform derivative witnesses through a chart transition. -/
theorem HasWeakSecondLineDerivAtOn.congr_on
    {f f' g g' h h' : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAtOn μ f g h v w U)
    (hf : ∀ x ∈ U, f x = f' x) (hg : ∀ x ∈ U, g x = g' x)
    (hh : ∀ x ∈ U, h x = h' x) :
    HasWeakSecondLineDerivAtOn μ f' g' h' v w U :=
  ⟨H.1.congr_on hf hg, H.2.congr_on hg hh⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The compact-local second weak interface is stable under pointwise replacement of all three
representatives on its test domain.  Every `L²` equality is restricted to the chosen compact
subset first, so no integrability claim escapes the displayed local domain. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.congr_on
    {f f' g g' h h' : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U)
    (hf : ∀ x ∈ U, f x = f' x) (hg : ∀ x ∈ U, g x = g' x)
    (hh : ∀ x ∈ U, h x = h' x) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f' g' h' v w U := by
  refine ⟨H.1.congr_on hf hg hh, ?_⟩
  intro K hK hKU
  rcases H.2 K hK hKU with ⟨hfK, hgK, hhK⟩
  refine ⟨hfK.ae_eq ?_, hgK.ae_eq ?_, hhK.ae_eq ?_⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hf x (hKU hx)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hg x (hKU hx)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hh x (hKU hx)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A weighted compact-local second witness may replace all three representatives on its test
domain when each weighted slot is explicitly restricted to that domain.  The restriction
hypothesis is essential: pointwise equality on `U` is not treated as a global weighted AE
equality outside `U`. -/
theorem HasWeightedSecondLineDerivAtOnLocallyL2.congr_on_restrict
    {ν0 ν1 ν2 : Measure E} {f f' g g' h h' : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeightedSecondLineDerivAtOnLocallyL2 μ (ν0.restrict U) (ν1.restrict U)
      (ν2.restrict U) f g h v w U)
    (hU : MeasurableSet U) (hf : ∀ x ∈ U, f x = f' x) (hg : ∀ x ∈ U, g x = g' x)
    (hh : ∀ x ∈ U, h x = h' x) :
    HasWeightedSecondLineDerivAtOnLocallyL2 μ (ν0.restrict U) (ν1.restrict U)
      (ν2.restrict U) f' g' h' v w U := by
  refine ⟨H.1.congr_on hf hg hh, H.2.1.ae_eq ?_, H.2.2.1.ae_eq ?_, H.2.2.2.ae_eq ?_⟩
  · exact ae_restrict_of_forall_mem hU hf
  · exact ae_restrict_of_forall_mem hU hg
  · exact ae_restrict_of_forall_mem hU hh

/-! ## 0. Compact local `L²` pairings -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A raw-Haar `L²` bound on a compact piece makes its product with a continuous compactly
supported test globally integrable whenever the test support lies in that piece.  The conclusion
is deliberately about the pairing only: it neither restricts nor transports a weak-derivative
identity. -/
theorem integrable_mul_test_of_memLp_restrict [IsFiniteMeasureOnCompacts μ]
    {f φ : E → ℝ} {K : Set E}
    (hf : MemLp f 2 (μ.restrict K)) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφK : tsupport φ ⊆ K) :
    Integrable (fun x ↦ f x * φ x) μ := by
  have hφlp : MemLp φ 2 (μ.restrict K) :=
    (hφ.memLp_of_hasCompactSupport hφc).restrict K
  have hprod : Integrable (fun x ↦ f x * φ x) (μ.restrict K) :=
    MemLp.integrable_mul (p := 2) (q := 2) hf hφlp
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp
  · exact hprod
  · intro x hx
    by_contra hxK
    have hφzero : φ x = 0 := by
      by_contra hφx
      exact hxK (hφK (subset_tsupport _ hφx))
    exact hx (mul_eq_zero_of_right _ hφzero)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The derivative side of the compact test pairing is integrable as well.  Its support stays
inside the original test support, so this applies the preceding local `L²` pairing lemma without
assuming any global `L²` bound on `f`. -/
theorem integrable_mul_fderiv_test_of_memLp_restrict [IsFiniteMeasureOnCompacts μ]
    {f φ : E → ℝ} {K : Set E} (v : E)
    (hf : MemLp f 2 (μ.restrict K)) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφK : tsupport φ ⊆ K) :
    Integrable (fun x ↦ f x * (fderiv ℝ φ x v)) μ := by
  apply integrable_mul_test_of_memLp_restrict hf
  · exact (EuclideanClosable.contDiff_fderiv_apply hφ v).continuous
  · exact EuclideanClosable.hasCompactSupport_fderiv_apply hφc v
  · exact (EuclideanClosable.tsupport_fderiv_apply_subset v).trans hφK

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Compact-local weak directional derivatives add in their directions when compact test
pairings are genuinely integrable.  The finite-on-compacts assumption is used only to obtain
those pairings from the recorded local `L²` slots; no bare-integral convention is used to infer
the identity. -/
theorem HasWeakLineDerivAtOnLocallyL2.add_direction [IsFiniteMeasureOnCompacts μ]
    {f g₁ g₂ : E → ℝ} {v₁ v₂ : E} {U : Set E}
    (H₁ : HasWeakLineDerivAtOnLocallyL2 μ f g₁ v₁ U)
    (H₂ : HasWeakLineDerivAtOnLocallyL2 μ f g₂ v₂ U) :
    HasWeakLineDerivAtOnLocallyL2 μ f (fun x ↦ g₁ x + g₂ x) (v₁ + v₂) U := by
  refine ⟨?_, ?_⟩
  · intro φ hφ hφc hφU
    have h1 := H₁.1 φ hφ hφc hφU
    have h2 := H₂.1 φ hφ hφc hφU
    have hi1 := integrable_mul_fderiv_test_of_memLp_restrict v₁
      (H₁.2 (tsupport φ) hφc hφU).1 hφ hφc Subset.rfl
    have hi2 := integrable_mul_fderiv_test_of_memLp_restrict v₂
      (H₂.2 (tsupport φ) hφc hφU).1 hφ hφc Subset.rfl
    have hg1 := integrable_mul_test_of_memLp_restrict
      (H₁.2 (tsupport φ) hφc hφU).2 hφ.continuous hφc Subset.rfl
    have hg2 := integrable_mul_test_of_memLp_restrict
      (H₂.2 (tsupport φ) hφc hφU).2 hφ.continuous hφc Subset.rfl
    calc
      ∫ x, f x * fderiv ℝ φ x (v₁ + v₂) ∂μ =
          ∫ x, f x * fderiv ℝ φ x v₁ + f x * fderiv ℝ φ x v₂ ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [(fderiv ℝ φ x).map_add]
        ring
      _ = (∫ x, f x * fderiv ℝ φ x v₁ ∂μ) +
          ∫ x, f x * fderiv ℝ φ x v₂ ∂μ := integral_add hi1 hi2
      _ = - ∫ x, g₁ x * φ x ∂μ + - ∫ x, g₂ x * φ x ∂μ := by rw [h1, h2]
      _ = - ∫ x, (g₁ x + g₂ x) * φ x ∂μ := by
        rw [← neg_add, ← integral_add hg1 hg2]
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        ring
  · intro K hK hKU
    rcases H₁.2 K hK hKU with ⟨hf, hg₁⟩
    rcases H₂.2 K hK hKU with ⟨_, hg₂⟩
    exact ⟨hf, hg₁.add hg₂⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A finite linear combination of compact-local weak directional derivatives is again a
compact-local weak derivative in the corresponding finite sum of directions.  A supplied
reference witness furnishes the zero-sum case by scalar rescaling; this is still only a finite
algebraic closure operation and does not assert a derivative in arbitrary directions. -/
theorem HasWeakLineDerivAtOnLocallyL2.finset_sum_direction [IsFiniteMeasureOnCompacts μ]
    {ι : Type*} (s : Finset ι) {f g₀ : E → ℝ} {v₀ : E} {g : ι → E → ℝ} {v : ι → E}
    {U : Set E} (H₀ : HasWeakLineDerivAtOnLocallyL2 μ f g₀ v₀ U)
    (H : ∀ i ∈ s, HasWeakLineDerivAtOnLocallyL2 μ f (g i) (v i) U) :
    HasWeakLineDerivAtOnLocallyL2 μ f (fun x ↦ ∑ i ∈ s, g i x) (∑ i ∈ s, v i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H₀.const_smul_direction 0
  | @insert a s ha ih =>
      have hrest : ∀ i ∈ s, HasWeakLineDerivAtOnLocallyL2 μ f (g i) (v i) U := by
        intro i hi
        exact H i (Finset.mem_insert_of_mem hi)
      have hsum := (H a (Finset.mem_insert_self a s)).add_direction (ih hrest)
      simpa [Finset.sum_insert, ha] using hsum

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- For a fixed first weak direction and representative, compact-local second weak derivatives
add in their second directions.  Pairing integrability is supplied by the existing first-order
local `L²` closure theorem; no mixed-direction commutation is claimed. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.add_second_direction [IsFiniteMeasureOnCompacts μ]
    {f g h₁ h₂ : E → ℝ} {v w₁ w₂ : E} {U : Set E}
    (H₁ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h₁ v w₁ U)
    (H₂ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h₂ v w₂ U) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f g (fun x ↦ h₁ x + h₂ x) v (w₁ + w₂) U := by
  have H₁gh : HasWeakLineDerivAtOnLocallyL2 μ g h₁ w₁ U := by
    refine ⟨H₁.1.2, ?_⟩
    intro K hK hKU
    rcases H₁.2 K hK hKU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  have H₂gh : HasWeakLineDerivAtOnLocallyL2 μ g h₂ w₂ U := by
    refine ⟨H₂.1.2, ?_⟩
    intro K hK hKU
    rcases H₂.2 K hK hKU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  refine ⟨⟨H₁.1.1, (H₁gh.add_direction H₂gh).1⟩, ?_⟩
  intro K hK hKU
  rcases H₁.2 K hK hKU with ⟨hf, hg, hh₁⟩
  rcases H₂.2 K hK hKU with ⟨_, _, hh₂⟩
  exact ⟨hf, hg, hh₁.add hh₂⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A finite sum of compact-local second weak derivatives is available in the corresponding
finite sum of second directions when their first direction and first representative are fixed.
A reference witness supplies only the zero-sum case by rescaling; the theorem remains finite and
ordered, and does not create arbitrary-direction or global `H²` data. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.finset_sum_second_direction
    [IsFiniteMeasureOnCompacts μ] {ι : Type*} (s : Finset ι)
    {f g h₀ : E → ℝ} {v w₀ : E} {h : ι → E → ℝ} {w : ι → E} {U : Set E}
    (H₀ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h₀ v w₀ U)
    (H : ∀ i ∈ s, HasWeakSecondLineDerivAtOnLocallyL2 μ f g (h i) v (w i) U) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f g (fun x ↦ ∑ i ∈ s, h i x) v (∑ i ∈ s, w i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H₀.const_smul_second_direction 0
  | @insert a s ha ih =>
      have hrest : ∀ i ∈ s, HasWeakSecondLineDerivAtOnLocallyL2 μ f g (h i) v (w i) U := by
        intro i hi
        exact H i (Finset.mem_insert_of_mem hi)
      have hsum := (H a (Finset.mem_insert_self a s)).add_second_direction (ih hrest)
      simpa [Finset.sum_insert, ha] using hsum

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Rescaling the second direction of a weighted compact-local second witness preserves its
three explicitly displayed slots.  Only the second representative and its `mu2` slot change;
the weak measure and the zeroth and first weights are retained literally. -/
theorem HasWeightedSecondLineDerivAtOnLocallyL2.const_smul_second_direction
    {mu0 mu1 mu2 : Measure E} {f g h : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g h v w U) (c : ℝ) :
    HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g (fun x ↦ c * h x) v (c • w) U := by
  rcases H with ⟨H, hf, hg, hh⟩
  exact ⟨H.const_smul_second_direction c, hf, hg, hh.const_mul c⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Weighted compact-local second witnesses with the same base and first representative add in
their second directions.  The `mu0` and `mu1` slots are reused, while the `mu2` slot is combined
by `MemLp.add`; no relation between the three measures is inferred. -/
theorem HasWeightedSecondLineDerivAtOnLocallyL2.add_second_direction
    [IsFiniteMeasureOnCompacts μ] {mu0 mu1 mu2 : Measure E} {f g h₁ h₂ : E → ℝ}
    {v w₁ w₂ : E} {U : Set E}
    (H₁ : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g h₁ v w₁ U)
    (H₂ : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g h₂ v w₂ U) :
    HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g (fun x ↦ h₁ x + h₂ x)
      v (w₁ + w₂) U := by
  rcases H₁ with ⟨H₁, hf, hg, hh₁⟩
  rcases H₂ with ⟨H₂, _, _, hh₂⟩
  exact ⟨H₁.add_second_direction H₂, hf, hg, hh₁.add hh₂⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Finite sums in the second direction preserve all explicit weighted slots when the first
direction and first representative are fixed.  The reference witness is used solely for the
empty sum; this is a finite local closure theorem, not a weighted `H²` completion. -/
theorem HasWeightedSecondLineDerivAtOnLocallyL2.finset_sum_second_direction
    [IsFiniteMeasureOnCompacts μ] {ι : Type*} (s : Finset ι)
    {mu0 mu1 mu2 : Measure E} {f g h₀ : E → ℝ} {v w₀ : E}
    {h : ι → E → ℝ} {w : ι → E} {U : Set E}
    (H₀ : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g h₀ v w₀ U)
    (H : ∀ i ∈ s,
      HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g (h i) v (w i) U) :
    HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g
      (fun x ↦ ∑ i ∈ s, h i x) v (∑ i ∈ s, w i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H₀.const_smul_second_direction 0
  | @insert a s ha ih =>
      have hrest : ∀ i ∈ s,
          HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g (h i) v (w i) U := by
        intro i hi
        exact H i (Finset.mem_insert_of_mem hi)
      have hsum := (H a (Finset.mem_insert_self a s)).add_second_direction (ih hrest)
      simpa [Finset.sum_insert, ha] using hsum

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Multiplication by a continuous scalar preserves `L²` on a compact restriction.  The scalar
is bounded only on `K` and is therefore placed in `L∞(μ|K)` before applying Hölder; no compact
support or global bound on that scalar is assumed. -/
theorem memLp_mul_continuous_restrict_compact {f psi : E → ℝ} {K : Set E}
    (hf : MemLp f 2 (μ.restrict K)) (hK : IsCompact K) (hpsi : Continuous psi) :
    MemLp (fun x ↦ psi x * f x) 2 (μ.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hpsi.continuousOn
  have hpsiTop : MemLp psi (⊤ : ℝ≥0∞) (μ.restrict K) :=
    memLp_top_of_bound hpsi.aestronglyMeasurable.restrict C (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hC x hx)
  have hmul := hpsiTop.mul hf (p := (⊤ : ℝ≥0∞)) (q := 2) (r := 2)
  exact hmul

omit [FiniteDimensional ℝ E] in
/-- A local weak derivative with compact-local `L²` slots has genuine compact-test pairings
when its base measure is dominated by a raw Haar measure and agrees with it after restricting to
the compact test support.  Both measure comparisons are explicit: this does not turn a local
restricted-measure identity into a global raw-Haar weak derivative. -/
theorem HasWeakLineDerivAtOnLocallyL2.integrable_pairings_of_restrict_eq
    {ν : Measure E} {f g φ : E → ℝ} {v : E} {U K : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 ν f g v U)
    (hνμ : ν ≤ μ) (hνK : ν.restrict K = μ.restrict K)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφK : tsupport φ ⊆ K) :
    Integrable (fun x ↦ f x * fderiv ℝ φ x v) ν ∧
      Integrable (fun x ↦ g x * φ x) ν ∧
      ∫ x, f x * fderiv ℝ φ x v ∂ν = - ∫ x, g x * φ x ∂ν := by
  rcases H.2 K hK hKU with ⟨hfK, hgK⟩
  have hfK' : MemLp f 2 (μ.restrict K) := by
    rw [← hνK]
    exact hfK
  have hgK' : MemLp g 2 (μ.restrict K) := by
    rw [← hνK]
    exact hgK
  refine ⟨(integrable_mul_fderiv_test_of_memLp_restrict v hfK' hφ hφc hφK).mono_measure hνμ,
    (integrable_mul_test_of_memLp_restrict hgK' hφ.continuous hφc hφK).mono_measure hνμ,
    H.1 φ hφ hφc (hφK.trans hKU)⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A compact-local `L²` weak derivative satisfies the three genuine pairing hypotheses of the
local weak Leibniz rule for every smooth multiplier.  Each is proved on the actual compact
support of the test, so no global `L²` control of either factor is introduced.  The conclusion
is only the localized weak identity; local `L²` stability of the product is a separate estimate.
-/
theorem HasWeakLineDerivAtOnLocallyL2.mul_smooth [IsFiniteMeasureOnCompacts μ]
    {f g psi : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hpsi : ContDiff ℝ ∞ psi) :
    HasWeakLineDerivAtOn μ (fun x ↦ psi x * f x)
      (fun x ↦ psi x * g x + f x * fderiv ℝ psi x v) v U := by
  apply H.1.mul_smooth hpsi
  · intro phi hphi hphic hphiU
    rcases H.2 (tsupport phi) hphic hphiU with ⟨hfK, _⟩
    have hI := integrable_mul_test_of_memLp_restrict hfK
      (hpsi.continuous.mul (EuclideanClosable.contDiff_fderiv_apply hphi v).continuous)
      (EuclideanClosable.hasCompactSupport_fderiv_apply hphic v).mul_left
      (tsupport_mul_subset_right.trans (EuclideanClosable.tsupport_fderiv_apply_subset v))
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro phi hphi hphic hphiU
    rcases H.2 (tsupport phi) hphic hphiU with ⟨hfK, _⟩
    let dpsi : E → ℝ := fun x ↦ fderiv ℝ psi x v
    have hdpsi : Continuous dpsi := by
      simpa only [dpsi] using
        ((hpsi.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hI := integrable_mul_test_of_memLp_restrict hfK (hdpsi.mul hphi.continuous)
      hphic.mul_left tsupport_mul_subset_right
    simpa only [dpsi, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro phi hphi hphic hphiU
    rcases H.2 (tsupport phi) hphic hphiU with ⟨_, hgK⟩
    have hI := integrable_mul_test_of_memLp_restrict hgK
      (hpsi.continuous.mul hphi.continuous) hphic.mul_left tsupport_mul_subset_right
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The local weak Leibniz construction preserves both compact-local `L²` slots.  On every
compact `K ⊆ U`, the smooth coefficient and its directional derivative are only bounded on
`K`; `memLp_mul_continuous_restrict_compact` records precisely that local estimate.  This is
still Euclidean local calculus and does not identify the resulting witness across chart maps.
-/
theorem HasWeakLineDerivAtOnLocallyL2.mul_smooth_locallyL2 [IsFiniteMeasureOnCompacts μ]
    {f g psi : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hpsi : ContDiff ℝ ∞ psi) :
    HasWeakLineDerivAtOnLocallyL2 μ (fun x ↦ psi x * f x)
      (fun x ↦ psi x * g x + f x * fderiv ℝ psi x v) v U := by
  refine ⟨H.mul_smooth hpsi, ?_⟩
  intro K hK hKU
  rcases H.2 K hK hKU with ⟨hfK, hgK⟩
  refine ⟨memLp_mul_continuous_restrict_compact hfK hK hpsi.continuous, ?_⟩
  have hdpsi : Continuous (fun x ↦ fderiv ℝ psi x v) :=
    (hpsi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hleft := memLp_mul_continuous_restrict_compact hgK hK hpsi.continuous
  have hright := memLp_mul_continuous_restrict_compact hfK hK hdpsi
  refine hleft.add ?_
  simpa only [mul_comm] using hright

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Compact-local weak `L²` derivatives are additive.  The four pairings needed to combine the
two local weak identities are recovered separately from the corresponding compact `L²` slots,
and the conclusion keeps the same explicit test domain `U`. -/
theorem HasWeakLineDerivAtOnLocallyL2.add [IsFiniteMeasureOnCompacts μ]
    {f₁ f₂ g₁ g₂ : E → ℝ} {v : E} {U : Set E}
    (H₁ : HasWeakLineDerivAtOnLocallyL2 μ f₁ g₁ v U)
    (H₂ : HasWeakLineDerivAtOnLocallyL2 μ f₂ g₂ v U) :
    HasWeakLineDerivAtOnLocallyL2 μ (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) v U := by
  refine ⟨?_, ?_⟩
  · apply H₁.1.add H₂.1
    · intro phi hphi hphic hphiU
      exact integrable_mul_fderiv_test_of_memLp_restrict v
        (H₁.2 (tsupport phi) hphic hphiU).1 hphi hphic Subset.rfl
    · intro phi hphi hphic hphiU
      exact integrable_mul_fderiv_test_of_memLp_restrict v
        (H₂.2 (tsupport phi) hphic hphiU).1 hphi hphic Subset.rfl
    · intro phi hphi hphic hphiU
      exact integrable_mul_test_of_memLp_restrict
        (H₁.2 (tsupport phi) hphic hphiU).2 hphi.continuous hphic Subset.rfl
    · intro phi hphi hphic hphiU
      exact integrable_mul_test_of_memLp_restrict
        (H₂.2 (tsupport phi) hphic hphiU).2 hphi.continuous hphic Subset.rfl
  · intro K hK hKU
    rcases H₁.2 K hK hKU with ⟨hf₁, hg₁⟩
    rcases H₂.2 K hK hKU with ⟨hf₂, hg₂⟩
    exact ⟨hf₁.add hf₂, hg₁.add hg₂⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A compact-local weak derivative is linear in its function and representative at a fixed
direction.  This is the constant-multiplier specialization of the proved compact smooth product
rule, so the local `L²` slots are rescaled rather than inferred from bare integrals. -/
theorem HasWeakLineDerivAtOnLocallyL2.const_smul [IsFiniteMeasureOnCompacts μ]
    {f g : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (c : ℝ) :
    HasWeakLineDerivAtOnLocallyL2 μ (fun x ↦ c * f x) (fun x ↦ c * g x) v U := by
  simpa using H.mul_smooth_locallyL2 (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ c))

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Compact-local ordered second weak derivatives add componentwise when their directions are
fixed.  Both first-order identities are combined with explicit local `L²` pairings; this is
linearity in the functions, not a statement about changing or commuting directions. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.add [IsFiniteMeasureOnCompacts μ]
    {f₁ f₂ g₁ g₂ h₁ h₂ : E → ℝ} {v w : E} {U : Set E}
    (H₁ : HasWeakSecondLineDerivAtOnLocallyL2 μ f₁ g₁ h₁ v w U)
    (H₂ : HasWeakSecondLineDerivAtOnLocallyL2 μ f₂ g₂ h₂ v w U) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ (fun x ↦ f₁ x + f₂ x)
      (fun x ↦ g₁ x + g₂ x) (fun x ↦ h₁ x + h₂ x) v w U := by
  have H₁fg : HasWeakLineDerivAtOnLocallyL2 μ f₁ g₁ v U := by
    refine ⟨H₁.1.1, ?_⟩
    intro K hK hKU
    rcases H₁.2 K hK hKU with ⟨hf, hg, _⟩
    exact ⟨hf, hg⟩
  have H₂fg : HasWeakLineDerivAtOnLocallyL2 μ f₂ g₂ v U := by
    refine ⟨H₂.1.1, ?_⟩
    intro K hK hKU
    rcases H₂.2 K hK hKU with ⟨hf, hg, _⟩
    exact ⟨hf, hg⟩
  have H₁gh : HasWeakLineDerivAtOnLocallyL2 μ g₁ h₁ w U := by
    refine ⟨H₁.1.2, ?_⟩
    intro K hK hKU
    rcases H₁.2 K hK hKU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  have H₂gh : HasWeakLineDerivAtOnLocallyL2 μ g₂ h₂ w U := by
    refine ⟨H₂.1.2, ?_⟩
    intro K hK hKU
    rcases H₂.2 K hK hKU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  exact (H₁fg.add H₂fg).second (H₁gh.add H₂gh)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A compact-local ordered second weak derivative is linear in all three representatives at
fixed directions.  It is obtained by scalar linearity of both first-order pieces, with all local
`L²` slots rescaled explicitly. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.const_smul [IsFiniteMeasureOnCompacts μ]
    {f g h : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U) (c : ℝ) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ (fun x ↦ c * f x)
      (fun x ↦ c * g x) (fun x ↦ c * h x) v w U := by
  have Hfg : HasWeakLineDerivAtOnLocallyL2 μ f g v U := by
    refine ⟨H.1.1, ?_⟩
    intro K hK hKU
    rcases H.2 K hK hKU with ⟨hf, hg, _⟩
    exact ⟨hf, hg⟩
  have Hgh : HasWeakLineDerivAtOnLocallyL2 μ g h w U := by
    refine ⟨H.1.2, ?_⟩
    intro K hK hKU
    rcases H.2 K hK hKU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  exact (Hfg.const_smul c).second (Hgh.const_smul c)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Weighted compact-local second witnesses are additive in all three representatives at fixed
directions.  Every slot is combined in its own displayed measure; no measure identification is
assumed. -/
theorem HasWeightedSecondLineDerivAtOnLocallyL2.add [IsFiniteMeasureOnCompacts μ]
    {mu0 mu1 mu2 : Measure E} {f₁ f₂ g₁ g₂ h₁ h₂ : E → ℝ} {v w : E} {U : Set E}
    (H₁ : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f₁ g₁ h₁ v w U)
    (H₂ : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f₂ g₂ h₂ v w U) :
    HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 (fun x ↦ f₁ x + f₂ x)
      (fun x ↦ g₁ x + g₂ x) (fun x ↦ h₁ x + h₂ x) v w U := by
  rcases H₁ with ⟨H₁, hf₁, hg₁, hh₁⟩
  rcases H₂ with ⟨H₂, hf₂, hg₂, hh₂⟩
  exact ⟨H₁.add H₂, hf₁.add hf₂, hg₁.add hg₂, hh₁.add hh₂⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Weighted compact-local second witnesses are closed under simultaneous scalar multiplication
of their three representatives at fixed directions. -/
theorem HasWeightedSecondLineDerivAtOnLocallyL2.const_smul [IsFiniteMeasureOnCompacts μ]
    {mu0 mu1 mu2 : Measure E} {f g h : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g h v w U) (c : ℝ) :
    HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 (fun x ↦ c * f x)
      (fun x ↦ c * g x) (fun x ↦ c * h x) v w U := by
  rcases H with ⟨H, hf, hg, hh⟩
  exact ⟨H.const_smul c, hf.const_mul c, hg.const_mul c, hh.const_mul c⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Rescaling the first direction of a compact-local second weak derivative rescales both its
first and second representatives.  The second direction is unchanged, so this preserves the
ordered derivative structure rather than commuting directions. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.const_smul_first_direction
    [IsFiniteMeasureOnCompacts μ] {f g h : E → ℝ} {v w : E} {U : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w U) (c : ℝ) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f (fun x ↦ c * g x) (fun x ↦ c * h x)
      (c • v) w U := by
  have Hfg : HasWeakLineDerivAtOnLocallyL2 μ f g v U := by
    refine ⟨H.1.1, ?_⟩
    intro K hK hKU
    rcases H.2 K hK hKU with ⟨hf, hg, _⟩
    exact ⟨hf, hg⟩
  have Hgh : HasWeakLineDerivAtOnLocallyL2 μ g h w U := by
    refine ⟨H.1.2, ?_⟩
    intro K hK hKU
    rcases H.2 K hK hKU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  exact (Hfg.const_smul_direction c).second (Hgh.const_smul c)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- With a fixed second direction, compact-local second weak derivatives add in their first
directions.  Their first representatives are combined by direction linearity and the second
representatives by function linearity; no mixed-direction symmetry is asserted. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.add_first_direction
    [IsFiniteMeasureOnCompacts μ] {f g₁ g₂ h₁ h₂ : E → ℝ} {v₁ v₂ w : E} {U : Set E}
    (H₁ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g₁ h₁ v₁ w U)
    (H₂ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g₂ h₂ v₂ w U) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f (fun x ↦ g₁ x + g₂ x) (fun x ↦ h₁ x + h₂ x)
      (v₁ + v₂) w U := by
  have H₁fg : HasWeakLineDerivAtOnLocallyL2 μ f g₁ v₁ U := by
    refine ⟨H₁.1.1, ?_⟩
    intro K hK hKU
    rcases H₁.2 K hK hKU with ⟨hf, hg, _⟩
    exact ⟨hf, hg⟩
  have H₂fg : HasWeakLineDerivAtOnLocallyL2 μ f g₂ v₂ U := by
    refine ⟨H₂.1.1, ?_⟩
    intro K hK hKU
    rcases H₂.2 K hK hKU with ⟨hf, hg, _⟩
    exact ⟨hf, hg⟩
  have H₁gh : HasWeakLineDerivAtOnLocallyL2 μ g₁ h₁ w U := by
    refine ⟨H₁.1.2, ?_⟩
    intro K hK hKU
    rcases H₁.2 K hK hKU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  have H₂gh : HasWeakLineDerivAtOnLocallyL2 μ g₂ h₂ w U := by
    refine ⟨H₂.1.2, ?_⟩
    intro K hK hKU
    rcases H₂.2 K hK hKU with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  exact (H₁fg.add_direction H₂fg).second (H₁gh.add H₂gh)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Finite linear combinations in the first direction preserve compact-local ordered second
weak derivatives when the second direction is fixed.  The reference witness supplies only the
literal zero-sum case; no arbitrary-direction or global Sobolev conclusion is introduced. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.finset_sum_first_direction
    [IsFiniteMeasureOnCompacts μ] {ι : Type*} (s : Finset ι)
    {f g₀ h₀ : E → ℝ} {v₀ w : E} {g h : ι → E → ℝ} {v : ι → E} {U : Set E}
    (H₀ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g₀ h₀ v₀ w U)
    (H : ∀ i ∈ s, HasWeakSecondLineDerivAtOnLocallyL2 μ f (g i) (h i) (v i) w U)
    (c : ι → ℝ) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f
      (fun x ↦ ∑ i ∈ s, c i * g i x) (fun x ↦ ∑ i ∈ s, c i * h i x)
      (∑ i ∈ s, c i • v i) w U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H₀.const_smul_first_direction 0
  | @insert a s ha ih =>
      have hrest : ∀ i ∈ s,
          HasWeakSecondLineDerivAtOnLocallyL2 μ f (g i) (h i) (v i) w U := by
        intro i hi
        exact H i (Finset.mem_insert_of_mem hi)
      have hsum := ((H a (Finset.mem_insert_self a s)).const_smul_first_direction (c a)).add_first_direction
        (ih hrest)
      simpa [Finset.sum_insert, ha] using hsum

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Rescaling the first direction of a weighted compact-local second witness rescales exactly
its first and second weighted representatives, leaving the zeroth slot and all measures fixed. -/
theorem HasWeightedSecondLineDerivAtOnLocallyL2.const_smul_first_direction
    [IsFiniteMeasureOnCompacts μ] {mu0 mu1 mu2 : Measure E} {f g h : E → ℝ}
    {v w : E} {U : Set E}
    (H : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g h v w U) (c : ℝ) :
    HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f
      (fun x ↦ c * g x) (fun x ↦ c * h x) (c • v) w U := by
  rcases H with ⟨H, hf, hg, hh⟩
  exact ⟨H.const_smul_first_direction c, hf, hg.const_mul c, hh.const_mul c⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Weighted compact-local second witnesses with a fixed second direction add in their first
directions.  Only the first and second weighted slots are summed; the shared base slot is reused
and no equality between slot measures is assumed. -/
theorem HasWeightedSecondLineDerivAtOnLocallyL2.add_first_direction
    [IsFiniteMeasureOnCompacts μ] {mu0 mu1 mu2 : Measure E} {f g₁ g₂ h₁ h₂ : E → ℝ}
    {v₁ v₂ w : E} {U : Set E}
    (H₁ : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g₁ h₁ v₁ w U)
    (H₂ : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g₂ h₂ v₂ w U) :
    HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f
      (fun x ↦ g₁ x + g₂ x) (fun x ↦ h₁ x + h₂ x) (v₁ + v₂) w U := by
  rcases H₁ with ⟨H₁, hf, hg₁, hh₁⟩
  rcases H₂ with ⟨H₂, _, hg₂, hh₂⟩
  exact ⟨H₁.add_first_direction H₂, hf, hg₁.add hg₂, hh₁.add hh₂⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Finite first-direction combinations preserve all three explicit weighted slots for a fixed
second direction.  This is finite local coordinate algebra, not a completion or a claim for all
directions of the model space. -/
theorem HasWeightedSecondLineDerivAtOnLocallyL2.finset_sum_first_direction
    [IsFiniteMeasureOnCompacts μ] {ι : Type*} (s : Finset ι)
    {mu0 mu1 mu2 : Measure E} {f g₀ h₀ : E → ℝ} {v₀ w : E}
    {g h : ι → E → ℝ} {v : ι → E} {U : Set E}
    (H₀ : HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f g₀ h₀ v₀ w U)
    (H : ∀ i ∈ s,
      HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f (g i) (h i) (v i) w U)
    (c : ι → ℝ) :
    HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f
      (fun x ↦ ∑ i ∈ s, c i * g i x) (fun x ↦ ∑ i ∈ s, c i * h i x)
      (∑ i ∈ s, c i • v i) w U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H₀.const_smul_first_direction 0
  | @insert a s ha ih =>
      have hrest : ∀ i ∈ s,
          HasWeightedSecondLineDerivAtOnLocallyL2 μ mu0 mu1 mu2 f (g i) (h i) (v i) w U := by
        intro i hi
        exact H i (Finset.mem_insert_of_mem hi)
      have hsum := ((H a (Finset.mem_insert_self a s)).const_smul_first_direction (c a)).add_first_direction
        (ih hrest)
      simpa [Finset.sum_insert, ha] using hsum

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Finite coordinate sums preserve the full compact-local weak `L²` interface.  The empty
sum is proved as the literal zero weak identity and the successor step uses the preceding
two-slot additivity theorem; no global summability or chart-transition statement is hidden here.
-/
theorem HasWeakLineDerivAtOnLocallyL2.finset_sum [IsFiniteMeasureOnCompacts μ]
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → E → ℝ} {v : E} {U : Set E}
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 μ (f i) (g i) v U) :
    HasWeakLineDerivAtOnLocallyL2 μ (fun x ↦ ∑ i ∈ s, f i x)
      (fun x ↦ ∑ i ∈ s, g i x) v U := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨?_, ?_⟩
      · intro phi _ _ _
        simp
      · intro K _ _
        exact ⟨MemLp.zero', MemLp.zero'⟩
  | @insert a s ha ih =>
      simpa [Finset.sum_insert, ha] using (H a).add ih

omit [FiniteDimensional ℝ E] in
/-- **Ordered local second weak Leibniz rule.**  Differentiating `f · D_v ψ` along `w` genuinely
needs the separately supplied `w`-derivative of `f`; it is not inferred from the ordered
`v`-then-`w` witness.  Under that explicit extra local `L²` witness, a smooth scalar multiplier
preserves all three compact-local slots and produces the displayed four-term second witness.
No equality of mixed weak derivatives and no chart-transition statement is asserted. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.mul_smooth_locallyL2
    {f gv gw h psi : E → ℝ} {v w : E} {U : Set E}
    (Hvw : HasWeakSecondLineDerivAtOnLocallyL2 μ f gv h v w U)
    (Hwv : HasWeakLineDerivAtOnLocallyL2 μ f gw w U) (hpsi : ContDiff ℝ ∞ psi) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ (fun x ↦ psi x * f x)
      (fun x ↦ psi x * gv x + f x * fderiv ℝ psi x v)
      (fun x ↦ psi x * h x + gv x * fderiv ℝ psi x w +
        gw x * fderiv ℝ psi x v + f x * fderiv ℝ (fun y ↦ fderiv ℝ psi y v) x w) v w U := by
  have Hfv : HasWeakLineDerivAtOnLocallyL2 μ f gv v U := by
    refine ⟨Hvw.1.1, ?_⟩
    intro K hK hKU
    rcases Hvw.2 K hK hKU with ⟨hf, hgv, _⟩
    exact ⟨hf, hgv⟩
  have Hgvh : HasWeakLineDerivAtOnLocallyL2 μ gv h w U := by
    refine ⟨Hvw.1.2, ?_⟩
    intro K hK hKU
    rcases Hvw.2 K hK hKU with ⟨_, hgv, hh⟩
    exact ⟨hgv, hh⟩
  let dpsiV : E → ℝ := fun x ↦ fderiv ℝ psi x v
  have hdpsiV : ContDiff ℝ ∞ dpsiV := by
    simpa only [dpsiV] using (hpsi.fderiv_right (by simp)).clm_apply contDiff_const
  have Hfirst := Hfv.mul_smooth_locallyL2 hpsi
  have Hleft := Hgvh.mul_smooth_locallyL2 hpsi
  have Hright := Hwv.mul_smooth_locallyL2 hdpsiV
  have Hsecond := Hleft.add Hright
  refine ⟨?_, ?_⟩
  · refine ⟨Hfirst.1, ?_⟩
    simpa only [dpsiV, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]
      using Hsecond.1
  · intro K hK hKU
    rcases Hfirst.2 K hK hKU with ⟨h0, h1⟩
    rcases Hsecond.2 K hK hKU with ⟨_, h2⟩
    refine ⟨h0, h1, ?_⟩
    simpa only [dpsiV, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]
      using h2

omit [FiniteDimensional ℝ E] in
/-- All four pairings in a compactly supported second weak directional identity are genuinely
integrable when the three local `L²` slots are available.  The comparison hypotheses keep the
weak measure `ν` explicit and only use raw Haar measure `μ` to obtain the support-local pairing
bounds; no unproved weighted restriction or chart-overlap statement is being used. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.integrable_pairings_of_restrict_eq
    {ν : Measure E} {f g h φ : E → ℝ} {v w : E} {U K : Set E}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 ν f g h v w U)
    (hνμ : ν ≤ μ) (hνK : ν.restrict K = μ.restrict K)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφK : tsupport φ ⊆ K) :
    Integrable (fun x ↦ f x * fderiv ℝ φ x v) ν ∧
      Integrable (fun x ↦ g x * φ x) ν ∧
      Integrable (fun x ↦ g x * fderiv ℝ φ x w) ν ∧
      Integrable (fun x ↦ h x * φ x) ν ∧
      (∫ x, f x * fderiv ℝ φ x v ∂ν = - ∫ x, g x * φ x ∂ν) ∧
      (∫ x, g x * fderiv ℝ φ x w ∂ν = - ∫ x, h x * φ x ∂ν) := by
  rcases H.2 K hK hKU with ⟨hfK, hgK, hhK⟩
  have hfK' : MemLp f 2 (μ.restrict K) := by rw [← hνK]; exact hfK
  have hgK' : MemLp g 2 (μ.restrict K) := by rw [← hνK]; exact hgK
  have hhK' : MemLp h 2 (μ.restrict K) := by rw [← hνK]; exact hhK
  refine ⟨(integrable_mul_fderiv_test_of_memLp_restrict v hfK' hφ hφc hφK).mono_measure hνμ,
    (integrable_mul_test_of_memLp_restrict hgK' hφ.continuous hφc hφK).mono_measure hνμ,
    (integrable_mul_fderiv_test_of_memLp_restrict w hgK' hφ hφc hφK).mono_measure hνμ,
    (integrable_mul_test_of_memLp_restrict hhK' hφ.continuous hφc hφK).mono_measure hνμ,
    H.1.1 φ hφ hφc (hφK.trans hKU), H.1.2 φ hφ hφc (hφK.trans hKU)⟩

/-! ## 1. A `C¹` function is weakly differentiable -/

/-- **The classical derivative is a weak derivative.**  This is `integral_fderiv_mul_test` read in
the other direction. -/
theorem hasWeakLineDerivAt_of_differentiable {f : E → ℝ} (v : E) (hfd : Differentiable ℝ f)
    (hfc : Continuous f) (hdfc : Continuous (fun x ↦ fderiv ℝ f x v)) :
    HasWeakLineDerivAt μ f (fun x ↦ fderiv ℝ f x v) v := by
  intro φ hφ hφc
  have h := EuclideanClosable.integral_fderiv_mul_test (μ := μ) v isOpen_univ
    (fun x _ ↦ hfd.differentiableAt) hfc.continuousOn hdfc.continuousOn hφ hφc (subset_univ _)
  linarith [h]

/-- **A classical derivative is a local weak derivative on an open Euclidean domain.**
The regularity assumptions are made only on `U`, and the conclusion tests only functions whose
topological support is contained in `U`.  Thus this is suitable for a chart-local representative,
but does not identify derivatives across charts or supply any local `L²` bounds. -/
theorem hasWeakLineDerivAtOn_of_differentiableOn {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (v : E) (hfd : ∀ x ∈ U, DifferentiableAt ℝ f x) (hfc : ContinuousOn f U)
    (hdfc : ContinuousOn (fun x ↦ fderiv ℝ f x v) U) :
    HasWeakLineDerivAtOn μ f (fun x ↦ fderiv ℝ f x v) v U := by
  intro φ hφ hφc hφU
  have h := EuclideanClosable.integral_fderiv_mul_test (μ := μ) v hU hfd hfc hdfc hφ hφc hφU
  linarith [h]

/-- A classical C2 function has the expected iterated weak directional derivative. -/
theorem hasWeakSecondLineDerivAt_of_contDiff {f : E → ℝ} (v w : E) (hf : ContDiff ℝ 2 f) :
    HasWeakSecondLineDerivAt μ f (fun x ↦ fderiv ℝ f x v)
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w) v w := by
  refine ⟨?_, ?_⟩
  · apply hasWeakLineDerivAt_of_differentiable v
    · exact hf.differentiable (by norm_num)
    · exact hf.continuous
    · exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  · have hgrad : ContDiff ℝ 1 (fun x ↦ fderiv ℝ f x v) := by
      exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    apply hasWeakLineDerivAt_of_differentiable w
    · exact hgrad.differentiable (by norm_num)
    · exact hgrad.continuous
    · exact (hgrad.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- constants are weakly differentiable with derivative zero -/
theorem hasWeakLineDerivAt_const (c : ℝ) (v : E) :
    HasWeakLineDerivAt μ (fun _ ↦ c) (fun _ ↦ (0:ℝ)) v := by
  have hz : (fun x ↦ fderiv ℝ (fun _ : E ↦ c) x v) = fun _ ↦ (0:ℝ) := by
    funext x
    have h0 : fderiv ℝ (fun _ : E ↦ c) x = 0 := fderiv_const_apply c
    rw [h0]
    rfl
  have h := hasWeakLineDerivAt_of_differentiable (μ := μ) v (differentiable_const c)
    continuous_const (by rw [hz]; exact continuous_const)
  rwa [hz] at h

/-! ## 2. Uniqueness -/

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The derivative slot in a compact-local `L²` weak identity is locally integrable on an open
test domain.  Compact-set finiteness is an explicit hypothesis: this is the precise bridge from
the local `L²` interface to the fundamental lemma, not a claim of global integrability. -/
theorem HasWeakLineDerivAtOnLocallyL2.locallyIntegrableOn [IsFiniteMeasureOnCompacts μ]
    {f g : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hU : IsOpen U) :
    LocallyIntegrableOn g U μ := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  let hfinite : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact @MemLp.integrable E ℝ _ (μ.restrict K) _ _ 2 (by norm_num) g hfinite
    (H.2 K hK hKU).2

omit [μ.IsAddHaarMeasure] in
/-- On an open test domain, two compact-local `L²` weak directional witnesses for the same
function coincide almost everywhere on that domain.  This is only local uniqueness on the stated
domain; it neither identifies representatives outside it nor performs chart-overlap gluing. -/
theorem HasWeakLineDerivAtOnLocallyL2.unique_on [IsFiniteMeasureOnCompacts μ]
    {f g₁ g₂ : E → ℝ} {v : E} {U : Set E} (hU : IsOpen U)
    (H₁ : HasWeakLineDerivAtOnLocallyL2 μ f g₁ v U)
    (H₂ : HasWeakLineDerivAtOnLocallyL2 μ f g₂ v U) :
    ∀ᵐ x ∂μ, x ∈ U → g₁ x = g₂ x := by
  have hzero : ∀ᵐ x ∂μ, x ∈ U → g₁ x - g₂ x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((H₁.locallyIntegrableOn hU).sub (H₂.locallyIntegrableOn hU))
      (fun φ hφ hφc hφU ↦ ?_)
    have h₁ := H₁.1 φ hφ hφc hφU
    have h₂ := H₂.1 φ hφ hφc hφU
    have hEq : ∫ x, g₁ x * φ x ∂μ = ∫ x, g₂ x * φ x ∂μ := by
      have hneg : -∫ x, g₁ x * φ x ∂μ = -∫ x, g₂ x * φ x ∂μ := by
        rw [← h₁, ← h₂]
      linarith
    have hi₁ : Integrable (fun x ↦ g₁ x * φ x) μ :=
      integrable_mul_test_of_memLp_restrict
        (H₁.2 (tsupport φ) hφc hφU).2 hφ.continuous hφc Subset.rfl
    have hi₂ : Integrable (fun x ↦ g₂ x * φ x) μ :=
      integrable_mul_test_of_memLp_restrict
        (H₂.2 (tsupport φ) hφc hφU).2 hφ.continuous hφc Subset.rfl
    calc
      ∫ x, φ x • (g₁ x - g₂ x) ∂μ =
          ∫ x, (g₁ x * φ x - g₂ x * φ x) ∂μ := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            ring
      _ = ∫ x, g₁ x * φ x ∂μ - ∫ x, g₂ x * φ x ∂μ := integral_sub hi₁ hi₂
      _ = 0 := by rw [hEq]; ring
  filter_upwards [hzero] with x hx hxin
  exact sub_eq_zero.mp (hx hxin)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A local weak identity is unchanged by almost-everywhere replacement on its explicit test
domain.  The domain implication is essential: the supplied a.e. equality is used only where the
test or its derivative can be nonzero. -/
theorem HasWeakLineDerivAtOn.congr_ae_on {f f' g g' : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOn μ f g v U)
    (hf : ∀ᵐ x ∂μ, x ∈ U → f x = f' x)
    (hg : ∀ᵐ x ∂μ, x ∈ U → g x = g' x) :
    HasWeakLineDerivAtOn μ f' g' v U := by
  intro φ hφ hφc hφU
  have e₁ : ∫ x, f' x * fderiv ℝ φ x v ∂μ =
      ∫ x, f x * fderiv ℝ φ x v ∂μ := by
    refine integral_congr_ae (hf.mono fun x hx ↦ ?_)
    change f' x * fderiv ℝ φ x v = f x * fderiv ℝ φ x v
    by_cases hderiv : fderiv ℝ φ x v = 0
    · simp [hderiv]
    · rw [← hx (hφU (EuclideanClosable.tsupport_fderiv_apply_subset v
        (subset_tsupport _ hderiv)))]
  have e₂ : ∫ x, g' x * φ x ∂μ = ∫ x, g x * φ x ∂μ := by
    refine integral_congr_ae (hg.mono fun x hx ↦ ?_)
    change g' x * φ x = g x * φ x
    by_cases hphi : φ x = 0
    · simp [hphi]
    · rw [← hx (hφU (subset_tsupport _ hphi))]
  rw [e₁, e₂]
  exact H φ hφ hφc hφU

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The compact-local `L²` interface is stable under the preceding almost-everywhere replacement
on its explicit test domain.  Each `L²` slot is changed only after restricting to a compact
subset of that domain. -/
theorem HasWeakLineDerivAtOnLocallyL2.congr_ae_on {f f' g g' : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U)
    (hf : ∀ᵐ x ∂μ, x ∈ U → f x = f' x)
    (hg : ∀ᵐ x ∂μ, x ∈ U → g x = g' x) :
    HasWeakLineDerivAtOnLocallyL2 μ f' g' v U := by
  refine ⟨H.1.congr_ae_on hf hg, ?_⟩
  intro K hK hKU
  rcases H.2 K hK hKU with ⟨hfK, hgK⟩
  refine ⟨hfK.ae_eq ?_, hgK.ae_eq ?_⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hf] with x hxK hx
    exact hx (hKU hxK)
  · filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hg] with x hxK hx
    exact hx (hKU hxK)

omit [μ.IsAddHaarMeasure] in
/-- Ordered compact-local second weak witnesses for the same function have equal first and
second representatives almost everywhere on an open test domain.  The conclusion preserves the
order `v` then `w`; it neither asserts equality outside the domain nor commutation of mixed
derivatives. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.unique_on [IsFiniteMeasureOnCompacts μ]
    {f g₁ g₂ h₁ h₂ : E → ℝ} {v w : E} {U : Set E} (hU : IsOpen U)
    (H₁ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g₁ h₁ v w U)
    (H₂ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g₂ h₂ v w U) :
    (∀ᵐ x ∂μ, x ∈ U → g₁ x = g₂ x) ∧ (∀ᵐ x ∂μ, x ∈ U → h₁ x = h₂ x) := by
  have Hfg₁ : HasWeakLineDerivAtOnLocallyL2 μ f g₁ v U := by
    refine ⟨H₁.1.1, ?_⟩
    intro K hK hKU
    rcases H₁.2 K hK hKU with ⟨hfK, hgK, _⟩
    exact ⟨hfK, hgK⟩
  have Hfg₂ : HasWeakLineDerivAtOnLocallyL2 μ f g₂ v U := by
    refine ⟨H₂.1.1, ?_⟩
    intro K hK hKU
    rcases H₂.2 K hK hKU with ⟨hfK, hgK, _⟩
    exact ⟨hfK, hgK⟩
  have hgrad := Hfg₁.unique_on hU Hfg₂
  have Hgh₁ : HasWeakLineDerivAtOnLocallyL2 μ g₁ h₁ w U := by
    refine ⟨H₁.1.2, ?_⟩
    intro K hK hKU
    rcases H₁.2 K hK hKU with ⟨_, hgK, hhK⟩
    exact ⟨hgK, hhK⟩
  have Hgh₂ : HasWeakLineDerivAtOnLocallyL2 μ g₂ h₂ w U := by
    refine ⟨H₂.1.2, ?_⟩
    intro K hK hKU
    rcases H₂.2 K hK hKU with ⟨_, hgK, hhK⟩
    exact ⟨hgK, hhK⟩
  refine ⟨hgrad, ?_⟩
  exact (Hgh₁.congr_ae_on hgrad (.of_forall fun _ _ ↦ rfl)).unique_on hU Hgh₂

omit [μ.IsAddHaarMeasure] in
/-- Two compact-domain ordered weak second witnesses agree almost everywhere on the interior of
that compact domain.  This is the form usable by compact chart-overlap data: it is deliberately
silent on the boundary of `K`, where the local fundamental lemma has no open test domain. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.unique_on_interior [IsFiniteMeasureOnCompacts μ]
    {f g₁ g₂ h₁ h₂ : E → ℝ} {v w : E} {K : Set E}
    (H₁ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g₁ h₁ v w K)
    (H₂ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g₂ h₂ v w K) :
    (∀ᵐ x ∂μ, x ∈ interior K → g₁ x = g₂ x) ∧
      (∀ᵐ x ∂μ, x ∈ interior K → h₁ x = h₂ x) :=
  (H₁.restrict interior_subset).unique_on isOpen_interior (H₂.restrict interior_subset)

/-- An almost-everywhere implication known on the interior of a compact set extends to the whole
compact set when its boundary part has zero measure.  The boundary-null hypothesis is explicit;
this helper does not silently turn local weak uniqueness into a statement on arbitrary compact
sets. -/
theorem ae_imp_of_ae_imp_interior_of_measure_diff_zero {μ : Measure E} {K : Set E} {P : E → Prop}
    (hinter : ∀ᵐ x ∂μ, x ∈ interior K → P x)
    (hboundary : μ (K \ interior K) = 0) :
    ∀ᵐ x ∂μ, x ∈ K → P x := by
  have hboundary' : ∀ᵐ x ∂μ, x ∉ K \ interior K := by
    apply ae_iff.mpr
    have hset : {x : E | ¬ x ∉ K \ interior K} = K \ interior K := by
      ext x
      simp
    rw [hset]
    exact hboundary
  filter_upwards [hinter, hboundary'] with x hx hxboundary hxK
  by_cases hxinterior : x ∈ interior K
  · exact hx hxinterior
  · exact (hxboundary ⟨hxK, hxinterior⟩).elim

omit [μ.IsAddHaarMeasure] in
/-- If two compact-local ordered second weak witnesses use measures `μ` and `μ.restrict L`, and
their displayed test piece lies in measurable `L`, then their representatives agree almost
everywhere on the interior under the common restricted measure.  This is the exact canonicality
seam for one overlap measure; it does not transform a representative through a chart map, compare
different chart readings, or glue an atlas. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.unique_on_interior_restrict_measure
    [IsFiniteMeasureOnCompacts μ] {f g₁ g₂ h₁ h₂ : E → ℝ} {v w : E} {K L : Set E}
    (H₁ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g₁ h₁ v w K)
    (H₂ : HasWeakSecondLineDerivAtOnLocallyL2 (μ.restrict L) f g₂ h₂ v w K)
    (hL : MeasurableSet L) (hKL : K ⊆ L) :
    (∀ᵐ x ∂(μ.restrict L), x ∈ interior K → g₁ x = g₂ x) ∧
      (∀ᵐ x ∂(μ.restrict L), x ∈ interior K → h₁ x = h₂ x) :=
  (H₁.restrict_measure hL hKL).unique_on_interior H₂

omit [μ.IsAddHaarMeasure] in
/-- Ordered compact-local second weak witnesses on two possibly different displayed pieces agree
almost everywhere on the interior of their intersection.  This is the compatibility statement
available for overlapping compact atlas pieces: it intentionally gives no boundary equality and
does not glue the two witnesses into a global representative. -/
theorem HasWeakSecondLineDerivAtOnLocallyL2.unique_on_interior_inter
    [IsFiniteMeasureOnCompacts μ] {f g₁ g₂ h₁ h₂ : E → ℝ} {v w : E} {K L : Set E}
    (H₁ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g₁ h₁ v w K)
    (H₂ : HasWeakSecondLineDerivAtOnLocallyL2 μ f g₂ h₂ v w L) :
    (∀ᵐ x ∂μ, x ∈ interior (K ∩ L) → g₁ x = g₂ x) ∧
      (∀ᵐ x ∂μ, x ∈ interior (K ∩ L) → h₁ x = h₂ x) := by
  exact (H₁.restrict (interior_subset.trans inter_subset_left)).unique_on isOpen_interior
    (H₂.restrict (interior_subset.trans inter_subset_right))

omit [μ.IsAddHaarMeasure] in
/-- **The weak derivative is unique almost everywhere.**  Two locally integrable functions that
both play the role of `∂ᵥ f` agree off a null set — the fundamental lemma of the calculus of
variations. -/
theorem HasWeakLineDerivAt.unique {f g₁ g₂ : E → ℝ} {v : E}
    (h₁ : HasWeakLineDerivAt μ f g₁ v) (h₂ : HasWeakLineDerivAt μ f g₂ v)
    (hg₁ : LocallyIntegrable g₁ μ) (hg₂ : LocallyIntegrable g₂ μ) :
    g₁ =ᵐ[μ] g₂ := by
  refine ae_eq_of_integral_contDiff_smul_eq hg₁ hg₂ (fun φ hφ hφc ↦ ?_)
  have hEq : ∫ x, g₁ x * φ x ∂μ = ∫ x, g₂ x * φ x ∂μ := by
    have e₁ := h₁ φ hφ hφc
    have e₂ := h₂ φ hφ hφc
    have e : -∫ x, g₁ x * φ x ∂μ = -∫ x, g₂ x * φ x ∂μ := by rw [← e₁, ← e₂]
    linarith [e]
  calc ∫ x, φ x • g₁ x ∂μ = ∫ x, g₁ x * φ x ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [mul_comm]
    _ = ∫ x, g₂ x * φ x ∂μ := hEq
    _ = ∫ x, φ x • g₂ x ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [mul_comm]

/-- **A vanishing weak derivative really vanishes.**  The special case of uniqueness one uses. -/
theorem HasWeakLineDerivAt.eq_zero {f g : E → ℝ} {v : E}
    (h : HasWeakLineDerivAt μ f g v) (h0 : HasWeakLineDerivAt μ f (fun _ ↦ (0:ℝ)) v)
    (hg : LocallyIntegrable g μ) :
    g =ᵐ[μ] 0 :=
  h.unique h0 hg (locallyIntegrable_const 0)

omit [μ.IsAddHaarMeasure] in
/-- A weak second directional derivative is unique almost everywhere, including its intermediate
first derivative.  Local integrability is explicit at both orders, preventing the junk-value
interpretation of bare integrals. -/
theorem HasWeakSecondLineDerivAt.unique
    {f g₁ g₂ h₁ h₂ : E → ℝ} {v w : E}
    (H₁ : HasWeakSecondLineDerivAt μ f g₁ h₁ v w)
    (H₂ : HasWeakSecondLineDerivAt μ f g₂ h₂ v w)
    (hg₁ : LocallyIntegrable g₁ μ) (hg₂ : LocallyIntegrable g₂ μ)
    (hh₁ : LocallyIntegrable h₁ μ) (hh₂ : LocallyIntegrable h₂ μ) :
    g₁ =ᵐ[μ] g₂ ∧ h₁ =ᵐ[μ] h₂ := by
  have hgrad : g₁ =ᵐ[μ] g₂ := H₁.1.unique H₂.1 hg₁ hg₂
  refine ⟨hgrad, ?_⟩
  apply H₁.2.unique
  · intro φ hφ hφc
    calc
      ∫ x, g₁ x * (fderiv ℝ φ x w) ∂μ
          = ∫ x, g₂ x * (fderiv ℝ φ x w) ∂μ := by
              refine integral_congr_ae (hgrad.mono fun x hx ↦ ?_)
              change g₁ x * (fderiv ℝ φ x w) = g₂ x * (fderiv ℝ φ x w)
              rw [hx]
      _ = - ∫ x, h₂ x * φ x ∂μ := H₂.2 φ hφ hφc
  · exact hh₁
  · exact hh₂

/-! ## 3. The calculus -/

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem HasWeakLineDerivAt.add {f₁ f₂ g₁ g₂ : E → ℝ} {v : E}
    (h₁ : HasWeakLineDerivAt μ f₁ g₁ v) (h₂ : HasWeakLineDerivAt μ f₂ g₂ v)
    (hf₁ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x ↦ f₁ x * (fderiv ℝ φ x v)) μ)
    (hf₂ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x ↦ f₂ x * (fderiv ℝ φ x v)) μ)
    (hg₁ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x ↦ g₁ x * φ x) μ)
    (hg₂ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x ↦ g₂ x * φ x) μ) :
    HasWeakLineDerivAt μ (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) v := by
  intro φ hφ hφc
  have hsplitf : ∫ x, (f₁ x + f₂ x) * (fderiv ℝ φ x v) ∂μ
      = ∫ x, f₁ x * (fderiv ℝ φ x v) ∂μ + ∫ x, f₂ x * (fderiv ℝ φ x v) ∂μ := by
    rw [← integral_add (hf₁ φ hφ hφc) (hf₂ φ hφ hφc)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hsplitg : ∫ x, (g₁ x + g₂ x) * φ x ∂μ
      = ∫ x, g₁ x * φ x ∂μ + ∫ x, g₂ x * φ x ∂μ := by
    rw [← integral_add (hg₁ φ hφ hφc) (hg₂ φ hφ hφc)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [hsplitf, hsplitg, h₁ φ hφ hφc, h₂ φ hφ hφc]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem HasWeakLineDerivAt.const_mul {f g : E → ℝ} {v : E} (c : ℝ)
    (h : HasWeakLineDerivAt μ f g v) :
    HasWeakLineDerivAt μ (fun x ↦ c * f x) (fun x ↦ c * g x) v := by
  intro φ hφ hφc
  have h1 : ∫ x, (c * f x) * (fderiv ℝ φ x v) ∂μ = c * ∫ x, f x * (fderiv ℝ φ x v) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have h2 : ∫ x, (c * g x) * φ x ∂μ = c * ∫ x, g x * φ x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [h1, h2, h φ hφ hφc]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Weak Leibniz rule against a smooth multiplier.**  The three displayed integrability
premises make every splitting of an integral legitimate; they are deliberately explicit because
the bare weak-derivative predicate uses Lean integrals, which otherwise have junk values on
non-integrable functions.  Local `L²` hypotheses will later discharge these premises for compact
test functions. -/
theorem HasWeakLineDerivAt.mul_smooth {f g psi : E → ℝ} {v : E}
    (h : HasWeakLineDerivAt μ f g v) (hpsi : ContDiff ℝ ∞ psi)
    (hint1 : ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      Integrable (fun x ↦ psi x * f x * fderiv ℝ phi x v) μ)
    (hint2 : ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      Integrable (fun x ↦ f x * fderiv ℝ psi x v * phi x) μ)
    (hint3 : ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      Integrable (fun x ↦ psi x * g x * phi x) μ) :
    HasWeakLineDerivAt μ (fun x ↦ psi x * f x)
      (fun x ↦ psi x * g x + f x * fderiv ℝ psi x v) v := by
  intro phi hphi hphic
  have htest : ContDiff ℝ ∞ (fun x ↦ psi x * phi x) := hpsi.mul hphi
  have htestc : HasCompactSupport (fun x ↦ psi x * phi x) := hphic.mul_left
  have hprodDeriv (x : E) :
      fderiv ℝ (fun y ↦ psi y * phi y) x v =
        psi x * fderiv ℝ phi x v + fderiv ℝ psi x v * phi x := by
    have hmul :=
      ((hpsi.differentiable (by simp) x).hasFDerivAt.mul
        (hphi.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (psi * phi) x v = _
    simpa [mul_comm] using congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hmul
  have hleft :
      ∫ x, f x * fderiv ℝ (fun y ↦ psi y * phi y) x v ∂μ =
        ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ := by
    rw [← integral_add (hint1 phi hphi hphic) (hint2 phi hphi hphic)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change f x * (fderiv ℝ (fun y ↦ psi y * phi y) x v) = _
    rw [hprodDeriv]
    ring
  have hweak := h (fun x ↦ psi x * phi x) htest htestc
  rw [hleft] at hweak
  have hweak' :
      ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ =
        -∫ x, psi x * g x * phi x ∂μ := by
    calc
      ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ =
          -∫ x, g x * (psi x * phi x) ∂μ := hweak
      _ = -∫ x, psi x * g x * phi x ∂μ := by
        congr 1
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        ring
  have htargetleft :
      ∫ x, (psi x * f x) * fderiv ℝ phi x v ∂μ =
        ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have htargetright :
      ∫ x, (psi x * g x + f x * fderiv ℝ psi x v) * phi x ∂μ =
        ∫ x, psi x * g x * phi x ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ := by
    rw [← integral_add (hint3 phi hphi hphic) (hint2 phi hphi hphic)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [htargetleft, htargetright]
  linarith [hweak']

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A global weak directional identity can be multiplied by a smooth factor using only raw-Haar
`L²` bounds on a displayed set containing that factor's topological support.  Every product paired
against an arbitrary compact test is supported in that same set, so the three integrability
premises are obtained by the compact-restriction pairing lemmas.  The output is a global weak
identity for the cutoff product; it does not globalize either original `L²` witness. -/
theorem HasWeakLineDerivAt.mul_smooth_of_memLp_restrict_of_tsupport_subset
    [IsFiniteMeasureOnCompacts μ] {f g psi : E → ℝ} {v : E} {K : Set E}
    (H : HasWeakLineDerivAt μ f g v) (hf : MemLp f 2 (μ.restrict K))
    (hg : MemLp g 2 (μ.restrict K)) (hpsi : ContDiff ℝ ∞ psi)
    (hpsisub : tsupport psi ⊆ K) :
    HasWeakLineDerivAt μ (fun x ↦ psi x * f x)
      (fun x ↦ psi x * g x + f x * fderiv ℝ psi x v) v := by
  apply H.mul_smooth hpsi
  · intro phi hphi hphic
    have hI := integrable_mul_test_of_memLp_restrict hf
      (hpsi.continuous.mul (EuclideanClosable.contDiff_fderiv_apply hphi v).continuous)
      (EuclideanClosable.hasCompactSupport_fderiv_apply hphic v).mul_left
      (tsupport_mul_subset_left.trans hpsisub)
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro phi hphi hphic
    let dpsi : E → ℝ := fun x ↦ fderiv ℝ psi x v
    have hdpsi : Continuous dpsi := by
      simpa only [dpsi] using
        ((hpsi.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hI := integrable_mul_test_of_memLp_restrict hf (hdpsi.mul hphi.continuous)
      hphic.mul_left
      ((tsupport_mul_subset_left.trans
        (EuclideanClosable.tsupport_fderiv_apply_subset v)).trans hpsisub)
    simpa only [dpsi, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro phi hphi hphic
    have hI := integrable_mul_test_of_memLp_restrict hg
      (hpsi.continuous.mul hphi.continuous) hphic.mul_left
      (tsupport_mul_subset_left.trans hpsisub)
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A weak derivative in a constant direction can be paired with a smooth scalar coefficient.
This is the one-direction integration-by-parts identity for the variable vector field `a • v`:
the divergence correction `f * D_v a` is retained explicitly.  All three integrability
requirements are exposed, so the statement cannot use the zero value of non-integrable
integrals. -/
theorem HasWeakLineDerivAt.integral_mul_fderiv_apply_smooth
    {f g a phi : E → ℝ} {v : E} (h : HasWeakLineDerivAt μ f g v)
    (ha : ContDiff ℝ ∞ a) (hphi : ContDiff ℝ ∞ phi) (hphic : HasCompactSupport phi)
    (hint1 : Integrable (fun x ↦ a x * f x * fderiv ℝ phi x v) μ)
    (hint2 : Integrable (fun x ↦ f x * fderiv ℝ a x v * phi x) μ)
    (hint3 : Integrable (fun x ↦ a x * g x * phi x) μ) :
    ∫ x, f x * (a x * fderiv ℝ phi x v) ∂μ =
      -∫ x, (a x * g x + f x * fderiv ℝ a x v) * phi x ∂μ := by
  have htest := h (fun x ↦ a x * phi x) (ha.mul hphi) hphic.mul_left
  have hprodDeriv (x : E) :
      fderiv ℝ (fun y ↦ a y * phi y) x v =
        a x * fderiv ℝ phi x v + fderiv ℝ a x v * phi x := by
    have hmul :=
      ((ha.differentiable (by simp) x).hasFDerivAt.mul
        (hphi.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (a * phi) x v = _
    simpa [mul_comm] using congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hmul
  have hleft :
      ∫ x, f x * fderiv ℝ (fun y ↦ a y * phi y) x v ∂μ =
        ∫ x, a x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ a x v * phi x ∂μ := by
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change f x * fderiv ℝ (fun y ↦ a y * phi y) x v = _
    rw [hprodDeriv]
    ring
  rw [hleft] at htest
  have hweak :
      ∫ x, a x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ a x v * phi x ∂μ =
        -∫ x, a x * g x * phi x ∂μ := by
    calc
      ∫ x, a x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ a x v * phi x ∂μ =
          -∫ x, g x * (a x * phi x) ∂μ := htest
      _ = -∫ x, a x * g x * phi x ∂μ := by
        congr 1
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        ring
  have hright :
      ∫ x, (a x * g x + f x * fderiv ℝ a x v) * phi x ∂μ =
        ∫ x, a x * g x * phi x ∂μ +
          ∫ x, f x * fderiv ℝ a x v * phi x ∂μ := by
    rw [← integral_add hint3 hint2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [hright]
  have htarget :
      ∫ x, f x * (a x * fderiv ℝ phi x v) ∂μ =
        ∫ x, a x * f x * fderiv ℝ phi x v ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [htarget]
  linarith [hweak]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Finite smooth linear combinations of constant-direction weak identities yield the exact
integration-by-parts formula for the corresponding variable vector field.  The witness contains
both the coefficient-weighted weak derivatives and the divergence correction.  Every summand's
three pairing integrability conditions are hypotheses, so this is an admissible bridge rather
than a formal rearrangement of potentially junk-valued integrals. -/
theorem integral_fderiv_apply_smooth_vectorField
    {ι : Type*} [Fintype ι] {f phi : E → ℝ} {v : ι → E} {g a : ι → E → ℝ}
    (hweak : ∀ i, HasWeakLineDerivAt μ f (g i) (v i))
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hphi : ContDiff ℝ ∞ phi)
    (hphic : HasCompactSupport phi)
    (hint1 : ∀ i, Integrable (fun x ↦ a i x * f x * fderiv ℝ phi x (v i)) μ)
    (hint2 : ∀ i, Integrable (fun x ↦ f x * fderiv ℝ (a i) x (v i) * phi x) μ)
    (hint3 : ∀ i, Integrable (fun x ↦ a i x * g i x * phi x) μ) :
    ∫ x, f x * fderiv ℝ phi x (∑ i, a i x • v i) ∂μ =
      -∫ x, (∑ i, (a i x * g i x + f x * fderiv ℝ (a i) x (v i))) * phi x ∂μ := by
  classical
  have hleftInt (i : ι) : Integrable
      (fun x ↦ f x * (a i x * fderiv ℝ phi x (v i))) μ := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hint1 i
  have hrightInt (i : ι) : Integrable
      (fun x ↦ (a i x * g i x + f x * fderiv ℝ (a i) x (v i)) * phi x) μ := by
    have hsum := (hint3 i).add (hint2 i)
    apply hsum.congr
    filter_upwards [] with x
    change a i x * g i x * phi x + f x * fderiv ℝ (a i) x (v i) * phi x = _
    ring
  have hscalar (i : ι) :
      ∫ x, f x * (a i x * fderiv ℝ phi x (v i)) ∂μ =
        -∫ x, (a i x * g i x + f x * fderiv ℝ (a i) x (v i)) * phi x ∂μ :=
    (hweak i).integral_mul_fderiv_apply_smooth (ha i) hphi hphic
      (hint1 i) (hint2 i) (hint3 i)
  have hderiv (x : E) :
      fderiv ℝ phi x (∑ i, a i x • v i) =
        ∑ i, a i x * fderiv ℝ phi x (v i) := by
    simp only [map_sum, map_smul]
    simp only [smul_eq_mul]
  calc
    ∫ x, f x * fderiv ℝ phi x (∑ i, a i x • v i) ∂μ =
        ∫ x, ∑ i, f x * (a i x * fderiv ℝ phi x (v i)) ∂μ := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          change f x * fderiv ℝ phi x (∑ i, a i x • v i) = _
          rw [hderiv]
          rw [Finset.mul_sum]
    _ = ∑ i, ∫ x, f x * (a i x * fderiv ℝ phi x (v i)) ∂μ := by
      rw [integral_finsetSum Finset.univ (fun i _ ↦ hleftInt i)]
    _ = ∑ i, -∫ x,
        (a i x * g i x + f x * fderiv ℝ (a i) x (v i)) * phi x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact hscalar i
    _ = -∫ x, ∑ i,
        (a i x * g i x + f x * fderiv ℝ (a i) x (v i)) * phi x ∂μ := by
      rw [integral_finsetSum Finset.univ (fun i _ ↦ hrightInt i)]
      rw [Finset.sum_neg_distrib]
    _ = -∫ x, (∑ i, (a i x * g i x + f x * fderiv ℝ (a i) x (v i))) * phi x ∂μ := by
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change (∑ i, (a i x * g i x + f x * fderiv ℝ (a i) x (v i)) * phi x) =
        (∑ i, (a i x * g i x + f x * fderiv ℝ (a i) x (v i))) * phi x
      exact (Finset.sum_mul Finset.univ
        (fun i ↦ a i x * g i x + f x * fderiv ℝ (a i) x (v i)) (phi x)).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_mul_continuous_compact_of_memLp {f ψ : E → ℝ}
    (hf : MemLp f 2 μ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x ↦ f x * ψ x) μ :=
  MemLp.integrable_mul (p := 2) (q := 2) hf (hψ.memLp_of_hasCompactSupport hψc)

omit [FiniteDimensional ℝ E] in
/-- The finite smooth variable-vector formula with every displayed integrability obligation
discharged from global raw-Haar `L²` witnesses.  Compact support of the test and its directional
derivative supplies the second `L²` factor.  This is Euclidean weak calculus only and makes no
chart-transition or weighted-measure assertion. -/
theorem integral_fderiv_apply_smooth_vectorField_of_memLp
    {ι : Type*} [Fintype ι] {f phi : E → ℝ} {v : ι → E} {g a : ι → E → ℝ}
    (hweak : ∀ i, HasWeakLineDerivAt μ f (g i) (v i))
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hphi : ContDiff ℝ ∞ phi)
    (hphic : HasCompactSupport phi) :
    ∫ x, f x * fderiv ℝ phi x (∑ i, a i x • v i) ∂μ =
      -∫ x, (∑ i, (a i x * g i x + f x * fderiv ℝ (a i) x (v i))) * phi x ∂μ := by
  apply integral_fderiv_apply_smooth_vectorField hweak ha hphi hphic
  · intro i
    have hI := integrable_mul_continuous_compact_of_memLp hf
      ((ha i).continuous.mul ((hphi.continuous_fderiv (by simp)).clm_apply continuous_const))
      (hphic.fderiv_apply ℝ (v i)).mul_left
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro i
    let da : E → ℝ := fun x ↦ fderiv ℝ (a i) x (v i)
    have hda : Continuous da := by
      simpa only [da] using
        (((ha i).continuous_fderiv (by simp)).clm_apply continuous_const)
    have hI := integrable_mul_continuous_compact_of_memLp hf (hda.mul hphi.continuous)
      hphic.mul_left
    simpa only [da, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro i
    have hI := integrable_mul_continuous_compact_of_memLp (hg i)
      ((ha i).continuous.mul hphi.continuous) hphic.mul_left
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The finite divergence correction generated by global smooth vector-field coefficients is
a.e.-strongly measurable when its source function and directional weak witnesses are `L²`.
This records measurability separately from the compact-support integrability used in the weak
identity, so later chart transport cannot silently use Lean's zero-integral convention. -/
theorem aestronglyMeasurable_smooth_vectorField_correction_mul
    {ι : Type*} [Fintype ι] {f phi : E → ℝ} {v : ι → E} {g a : ι → E → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hphi : ContDiff ℝ ∞ phi) :
    AEStronglyMeasurable (fun x ↦
      (∑ i, (a i x * g i x + f x * fderiv ℝ (a i) x (v i))) * phi x) μ := by
  have hsum : AEStronglyMeasurable (fun x ↦
      ∑ i, (a i x * g i x + f x * fderiv ℝ (a i) x (v i))) μ := by
    have hterm : ∀ i, AEStronglyMeasurable (fun x ↦
        a i x * g i x + f x * fderiv ℝ (a i) x (v i)) μ := by
      intro i
      exact ((ha i).continuous.aestronglyMeasurable.mul (hg i).aestronglyMeasurable).add
        (hf.aestronglyMeasurable.mul
          (((ha i).continuous_fderiv (by simp)).clm_apply
            (continuous_const : Continuous fun _ : E ↦ v i)).aestronglyMeasurable)
    refine (Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ hterm i).congr
      (.of_forall fun x ↦ ?_)
    simp only [Finset.sum_apply]
  exact hsum.mul hphi.continuous.aestronglyMeasurable

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The complete compact-tested correction in the finite smooth vector-field weak formula is
itself `L²` when the source function and all constant-direction weak witnesses are `L²`.
This is a local test-pairing bound only: it does not make the untested correction globally
square-integrable. -/
theorem memLp_smooth_vectorField_correction_mul
    {ι : Type*} [Fintype ι] {f phi : E → ℝ} {v : ι → E} {g a : ι → E → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hphi : ContDiff ℝ ∞ phi)
    (hphic : HasCompactSupport phi) :
    MemLp (fun x ↦
      (∑ i, (a i x * g i x + f x * fderiv ℝ (a i) x (v i))) * phi x) 2 μ := by
  have hmul : ∀ {u c : E → ℝ}, MemLp u 2 μ → Continuous c → HasCompactSupport c →
      MemLp (fun x ↦ c x * u x) 2 μ := by
    intro u c hu hc hcc
    have htop : MemLp c (⊤ : ℝ≥0∞) μ := hc.memLp_top_of_hasCompactSupport hcc μ
    have hprod := htop.mul hu (p := (⊤ : ℝ≥0∞)) (q := 2) (r := 2)
    exact hprod
  have hterm : ∀ i, MemLp (fun x ↦
      (a i x * g i x + f x * fderiv ℝ (a i) x (v i)) * phi x) 2 μ := by
    intro i
    have hfirst : MemLp (fun x ↦ (a i x * phi x) * g i x) 2 μ :=
      hmul (hg i) ((ha i).continuous.mul hphi.continuous) hphic.mul_left
    let da : E → ℝ := fun x ↦ fderiv ℝ (a i) x (v i)
    have hda : Continuous da := by
      simpa only [da] using
        ((ha i).continuous_fderiv (by simp)).clm_apply (continuous_const : Continuous fun _ : E ↦ v i)
    have hsecond : MemLp (fun x ↦ (da x * phi x) * f x) 2 μ :=
      hmul hf (hda.mul hphi.continuous) hphic.mul_left
    have hsum := hfirst.add hsecond
    convert hsum using 1
    ext x
    change (a i x * g i x + f x * fderiv ℝ (a i) x (v i)) * phi x =
      (a i x * phi x) * g i x + (fderiv ℝ (a i) x (v i) * phi x) * f x
    ring
  convert memLp_finsetSum (p := 2) Finset.univ (fun i _ ↦ hterm i) using 1
  ext x
  exact Finset.sum_mul Finset.univ
    (fun i ↦ a i x * g i x + f x * fderiv ℝ (a i) x (v i)) (phi x)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- the predicate only sees `f` and `g` up to a null set -/
theorem HasWeakLineDerivAt.congr {f f' g g' : E → ℝ} {v : E}
    (h : HasWeakLineDerivAt μ f g v) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    HasWeakLineDerivAt μ f' g' v := by
  intro φ hφ hφc
  have e1 : ∫ x, f' x * (fderiv ℝ φ x v) ∂μ = ∫ x, f x * (fderiv ℝ φ x v) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]
  have e2 : ∫ x, g' x * φ x ∂μ = ∫ x, g x * φ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [e1, e2]
  exact h φ hφ hφc

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The iterated weak-derivative predicate depends only on the almost-everywhere classes of
the function and both derivative witnesses.  This is the quotient-stability needed before the
predicate can be used on `L²` classes. -/
theorem HasWeakSecondLineDerivAt.congr
    {f f' g g' h h' : E → ℝ} {v w : E}
    (H : HasWeakSecondLineDerivAt μ f g h v w)
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') (hh : h =ᵐ[μ] h') :
    HasWeakSecondLineDerivAt μ f' g' h' v w :=
  ⟨H.1.congr hf hg, H.2.congr hg hh⟩

/-! ## 4. The weak derivative commutes with convolution

Mathlib differentiates a convolution by differentiating the *smooth* factor
(`HasCompactSupport.hasFDerivAt_convolution_right`); there is no statement anywhere relating
`f ⋆ ∂φ` to `(∂f) ⋆ φ` for a merely weakly differentiable `f`, because there is no weak derivative
to relate it to.  That identity is the engine of Meyers–Serrin: it is what makes the mollification
of a Sobolev function converge *in the Sobolev norm* and not merely in `L^p`.

It costs nothing beyond the definition: reflecting a test function about a point is again a test
function, and the chain rule contributes the sign. -/

section Reflect

variable (x : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- the reflection `y ↦ φ (x - y)` of a test function is a test function -/
theorem contDiff_reflect {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun y ↦ φ (x - y)) :=
  hφ.comp ((contDiff_const (c := x)).sub contDiff_id)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_reflect {φ : E → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun y ↦ φ (x - y)) :=
  hφc.comp_homeomorph (Homeomorph.subLeft x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- and the chain rule turns the derivative around -/
theorem fderiv_reflect {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (y v : E) :
    fderiv ℝ (fun z ↦ φ (x - z)) y v = -(fderiv ℝ φ (x - y) v) := by
  have hinner : HasFDerivAt (fun z : E ↦ x - z) (-ContinuousLinearMap.id ℝ E) y := by
    have h : HasFDerivAt (fun z : E ↦ x - z) (0 - ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
    refine h.congr_fderiv ?_
    rw [zero_sub]
  have houter : HasFDerivAt φ (fderiv ℝ φ (x - y)) (x - y) :=
    (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ φ (x - z))
      ((fderiv ℝ φ (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y := houter.comp y hinner
  rw [hcomp.fderiv]
  simp

end Reflect

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **The weak derivative commutes with convolution.**  In unbundled form: pairing `f` against the
derivative of a reflected test function is pairing its weak derivative against the test function
itself.  The two sides are `(f ⋆ ∂ᵥφ)(x)` and `((∂ᵥf) ⋆ φ)(x)`.

This is the identity Meyers–Serrin runs on, and the one Mathlib cannot state. -/
theorem convolution_comm_weakDeriv {f g : E → ℝ} {v : E} (h : HasWeakLineDerivAt μ f g v)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (x : E) :
    ∫ y, f y * (fderiv ℝ φ (x - y) v) ∂μ = ∫ y, g y * φ (x - y) ∂μ := by
  have hkey := h (fun z ↦ φ (x - z)) (contDiff_reflect x hφ) (hasCompactSupport_reflect x hφc)
  have hlhs : ∫ y, f y * (fderiv ℝ (fun z ↦ φ (x - z)) y v) ∂μ
      = -∫ y, f y * (fderiv ℝ φ (x - y) v) ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    show f y * (fderiv ℝ (fun z ↦ φ (x - z)) y v) = -(f y * (fderiv ℝ φ (x - y) v))
    rw [fderiv_reflect x hφ y v]
    ring
  rw [hlhs] at hkey
  linarith [hkey]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **The same, in Mathlib's convolution notation.**  `∂ᵥ` may be moved from the test function to
the weakly differentiable one:

  `f ⋆ (∂ᵥφ) = (∂ᵥf) ⋆ φ`.

Mathlib's own convolution-derivative lemma
(`HasCompactSupport.hasFDerivAt_convolution_right`) differentiates the smooth factor and so gives
the left-hand side; this identifies it with the right-hand side, which is what a Sobolev estimate
needs. -/
theorem convolution_weakDeriv_eq {f g : E → ℝ} {v : E} (h : HasWeakLineDerivAt μ f g v)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    convolution f (fun z ↦ fderiv ℝ φ z v) (ContinuousLinearMap.lsmul ℝ ℝ) μ
      = convolution g φ (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
  funext x
  show ∫ y, f y • (fderiv ℝ φ (x - y) v) ∂μ = ∫ y, g y • φ (x - y) ∂μ
  simpa using convolution_comm_weakDeriv h hφ hφc x

end SteklovLean.WeakDeriv

section AxiomCheck
/-- info: 'SteklovLean.WeakDeriv.integrable_mul_test_of_memLp_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.integrable_mul_test_of_memLp_restrict
/-- info: 'SteklovLean.WeakDeriv.integrable_mul_fderiv_test_of_memLp_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.integrable_mul_fderiv_test_of_memLp_restrict
/-- info: 'SteklovLean.WeakDeriv.memLp_mul_continuous_restrict_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.memLp_mul_continuous_restrict_compact
/-- info: 'SteklovLean.WeakDeriv.hasWeakLineDerivAt_of_differentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.hasWeakLineDerivAt_of_differentiable
/-- info: 'SteklovLean.WeakDeriv.hasWeakLineDerivAtOn_of_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.hasWeakLineDerivAtOn_of_differentiableOn
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAt
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOn
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2
/-- info: 'SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.withWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.withWeightedSlots
/-- info: 'SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.congr_on_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.congr_on_restrict
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAt.toOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAt.toOn

/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAt.toOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAt.toOnLocallyL2

/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOn.congr_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOn.congr_on

/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.congr_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.congr_on

/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.second
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.restrict
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.const_smul_second_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.const_smul_second_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.add_second_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.add_second_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.finset_sum_second_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.finset_sum_second_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.const_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.const_smul
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.const_smul_first_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.const_smul_first_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.add_first_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.add_first_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.finset_sum_first_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.finset_sum_first_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.const_smul_first_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.const_smul_first_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.add_first_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.add_first_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.finset_sum_first_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.finset_sum_first_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.const_smul_second_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.const_smul_second_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.add_second_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.add_second_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.finset_sum_second_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.finset_sum_second_direction

/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.second_congr_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.second_congr_on

/-- info: 'SteklovLean.WeakDeriv.exists_second_family_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.exists_second_family_of_forall

/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.integrable_pairings_of_restrict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.integrable_pairings_of_restrict_eq
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.congr_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.congr_on
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.mul_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.mul_smooth
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.add
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.finset_sum
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.congr_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.congr_on
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.restrict
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.const_smul_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.const_smul_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.add_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.add_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.finset_sum_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.finset_sum_direction
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.integrable_pairings_of_restrict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.integrable_pairings_of_restrict_eq
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.mul_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.mul_smooth
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.mul_smooth_locallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.mul_smooth_locallyL2
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.add
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.finset_sum
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.add
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.const_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.const_smul
/-- info: 'SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.add
/-- info: 'SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.const_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeightedSecondLineDerivAtOnLocallyL2.const_smul
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.mul_smooth_locallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.mul_smooth_locallyL2
/-- info: 'SteklovLean.WeakDeriv.hasWeakSecondLineDerivAt_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.hasWeakSecondLineDerivAt_of_contDiff
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAt.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAt.unique
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.locallyIntegrableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.locallyIntegrableOn
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.unique_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.unique_on
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.congr_ae_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.congr_ae_on
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.congr_ae_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.congr_ae_on
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.unique_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.unique_on
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.unique_on_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.unique_on_interior
/-- info: 'SteklovLean.WeakDeriv.ae_imp_of_ae_imp_interior_of_measure_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.ae_imp_of_ae_imp_interior_of_measure_diff_zero
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.unique_on_interior_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.unique_on_interior_inter
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAt.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAt.unique
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAt.toOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAt.toOn
/-- info: 'SteklovLean.WeakDeriv.memLp_restrict_of_memLp_mul_eq_one_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.memLp_restrict_of_memLp_mul_eq_one_on
/-- info: 'SteklovLean.WeakDeriv.memLp_restrict_of_memLp_mul_eq_one_on_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.memLp_restrict_of_memLp_mul_eq_one_on_restrict
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAt.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAt.add
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAt.mul_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAt.mul_smooth

/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAt.mul_smooth_of_memLp_restrict_of_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAt.mul_smooth_of_memLp_restrict_of_tsupport_subset
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAt.integral_mul_fderiv_apply_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAt.integral_mul_fderiv_apply_smooth
/-- info: 'SteklovLean.WeakDeriv.integral_fderiv_apply_smooth_vectorField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.integral_fderiv_apply_smooth_vectorField
/-- info: 'SteklovLean.WeakDeriv.integral_fderiv_apply_smooth_vectorField_of_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.integral_fderiv_apply_smooth_vectorField_of_memLp
/-- info: 'SteklovLean.WeakDeriv.aestronglyMeasurable_smooth_vectorField_correction_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.aestronglyMeasurable_smooth_vectorField_correction_mul
/-- info: 'SteklovLean.WeakDeriv.memLp_smooth_vectorField_correction_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.memLp_smooth_vectorField_correction_mul
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAt.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAt.congr
/-- info: 'SteklovLean.WeakDeriv.hasWeakLineDerivAt_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.hasWeakLineDerivAt_const
/-- info: 'SteklovLean.WeakDeriv.fderiv_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.fderiv_reflect
/-- info: 'SteklovLean.WeakDeriv.convolution_comm_weakDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.convolution_comm_weakDeriv
/-- info: 'SteklovLean.WeakDeriv.convolution_weakDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.convolution_weakDeriv_eq
/-- info: 'SteklovLean.WeakDeriv.integral_restrict_eq_integral_of_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.integral_restrict_eq_integral_of_tsupport_subset
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.restrict_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOn.restrict_measure
/-- info: 'SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.restrict_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2.restrict_measure
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.restrict_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.restrict_measure
/-- info: 'SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.unique_on_interior_restrict_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2.unique_on_interior_restrict_measure
end AxiomCheck
