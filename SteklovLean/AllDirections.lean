module

/-
Scratch file: one mollified approximant good for EVERY coordinate direction at once.

`SteklovLean.MeyersSerrin.exists_smooth_approx_supported_of_weakDeriv` fixes the direction `v`
*before* producing `w`, so the approximant it returns depends on the direction, and the gluing on
the manifold — which must bound the full gradient by a sum over the basis of the SAME difference —
cannot use it.  Nothing new is proved here: the approximant is the single convolution `u ⋆ φₙ`
whatever the direction is, and the existing proof specialises to `v` only at the very last step.
What is done below is to move the `∀ i` inside the `∃ w`, by choosing the mollification parameter
`n` so that finitely many "eventually" conditions hold at once (`Filter.eventually_all`).
-/
public import SteklovLean.ChartBridge

@[expose] public section

open MeasureTheory Filter Set Function ContinuousLinearMap Bundle
open scoped Convolution ENNReal Topology Manifold ContDiff

noncomputable section

namespace SteklovLean.AllDirections

open SteklovLean SteklovLean.MS SteklovLean.ClosableManifold SteklovLean.ChartPush
open SteklovLean.WeakDeriv SteklovLean.MeyersSerrin

/-! ## 1. The Euclidean theorem, all directions at once -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The mollification parameter can be chosen for all directions at once.**

This is the only real content of the refactoring: the family of bumps `βₙ` is fixed once and for
all, and for finitely many indices `i` the conditions "the mollified error in direction `i` is
`< ε`" are each eventually true along `atTop`, hence simultaneously true at some `n`
(`Filter.eventually_all`).  The first clause, `β.rOut < δ`, is what the caller turns into
"the mollification has not left `Ω`". -/
theorem exists_bump_all {ι : Type*} [Finite ι] {u : E → ℝ} {g : ι → E → ℝ}
    (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ContDiffBump (0 : E), β.rOut < δ ∧
      eLpNorm ((β.normed μ ⋆[lsmul ℝ ℝ, μ] u) - u) 2 μ < ENNReal.ofReal ε ∧
      ∀ i, eLpNorm ((β.normed μ ⋆[lsmul ℝ ℝ, μ] g i) - g i) 2 μ < ENNReal.ofReal ε := by
  obtain ⟨β, hβr⟩ : ∃ β : ℕ → ContDiffBump (0 : E), ∀ n, (β n).rOut = 1 / ((n : ℝ) + 1) :=
    ⟨fun n => Mollify.stdBump ⟨1 / ((n : ℝ) + 1), Set.mem_Ioi.mpr (by positivity)⟩, fun _ => rfl⟩
  have hrout : Tendsto (fun n => (β n).rOut) atTop (𝓝 0) := by
    simp only [hβr]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  -- the function itself
  have e1 : ∀ᶠ n in atTop,
      eLpNorm (((β n).normed μ ⋆[lsmul ℝ ℝ, μ] u) - u) 2 μ < ENNReal.ofReal ε :=
    (Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hu).eventually
      (Iio_mem_nhds hεpos)
  -- every direction at once: a FINITE conjunction of eventually-true properties
  have e2 : ∀ᶠ n in atTop, ∀ i,
      eLpNorm (((β n).normed μ ⋆[lsmul ℝ ℝ, μ] g i) - g i) 2 μ < ENNReal.ofReal ε := by
    rw [Filter.eventually_all]
    intro i
    exact (Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout (hg i)).eventually
      (Iio_mem_nhds hεpos)
  -- the bump is small enough not to leave `Ω`
  have e3 : ∀ᶠ n in atTop, (β n).rOut < δ := hrout.eventually (Iio_mem_nhds hδ)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((e1.and e2).and e3).exists
  exact ⟨β n, hn3, hn1, hn2⟩

/-- **Meyers–Serrin, localised, every direction controlled by ONE approximant** — the conditional
form, with the derivative identity supplied as a hypothesis (one per direction).

Note `∀ i` is *inside* `∃ w`. -/
theorem exists_smooth_approx_supported_forall {ι : Type*} [Finite ι]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} {g : ι → E → ℝ} {v : ι → E}
    (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hderiv : ∀ i, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (fun x => fderiv ℝ (u ⋆[lsmul ℝ ℝ, μ] φ) x (v i)) =ᵐ[μ] (g i ⋆[lsmul ℝ ℝ, μ] φ))
    (hcs : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      ∀ i, eLpNorm ((fun x => fderiv ℝ w x (v i)) - g i) 2 μ < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hδΩ⟩ := hcs.exists_cthickening_subset_open hΩ hsub
  obtain ⟨β, hβδ, hβu, hβg⟩ := exists_bump_all (μ := μ) hu hg hδ hε
  set φ : E → ℝ := β.normed μ with hφdef
  have hφsmooth : ContDiff ℝ ∞ φ := β.contDiff_normed
  have hφcs : HasCompactSupport φ := β.hasCompactSupport_normed
  refine ⟨u ⋆[lsmul ℝ ℝ, μ] φ,
    hφcs.contDiff_convolution_right (lsmul ℝ ℝ) (hu.locallyIntegrable (by norm_num)) hφsmooth,
    HasCompactSupport.convolution (L := lsmul ℝ ℝ) (μ := μ) hcs hφcs, ?_, ?_, ?_⟩
  · -- the support has not left `Ω`
    refine (MeyersSerrin.tsupport_convolution_bump_subset (μ := μ) (u := u) β).trans ?_
    exact (Metric.cthickening_mono (le_of_lt hβδ) _).trans hδΩ
  · rw [← convolution_comm_real (μ := μ) u φ]
    exact hβu
  · intro i
    have hcongr : eLpNorm ((fun x => fderiv ℝ (u ⋆[lsmul ℝ ℝ, μ] φ) x (v i)) - g i) 2 μ
        = eLpNorm ((g i ⋆[lsmul ℝ ℝ, μ] φ) - g i) 2 μ :=
      eLpNorm_congr_ae ((hderiv i φ hφsmooth hφcs).sub (EventuallyEq.refl _ (g i)))
    rw [hcongr, ← convolution_comm_real (μ := μ) (g i) φ]
    exact hβg i

/-- **Meyers–Serrin, localised and unconditional, every direction controlled by ONE approximant.**
The form the manifold gluing consumes. -/
theorem exists_smooth_approx_supported_of_weakDeriv_forall {ι : Type*} [Finite ι]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} {g : ι → E → ℝ} {v : ι → E}
    (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hw : ∀ i, HasWeakLineDerivAt μ u (g i) (v i))
    (hcs : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      ∀ i, eLpNorm ((fun y ↦ fderiv ℝ w y (v i)) - g i) 2 μ < ENNReal.ofReal ε :=
  exists_smooth_approx_supported_forall hΩ hu hg
    (fun i _φ hφ hφc ↦ Filter.EventuallyEq.of_eq
      (MeyersSerrin.fderiv_convolution_eq_weakDeriv' (hu.locallyIntegrable one_le_two) (hw i)
        hφ hφc))
    hcs hsub hε

/-! ### The unsupported companion (cheap: same choice of bump, no `Ω` clause) -/

theorem exists_smooth_approx_forall {ι : Type*} [Finite ι]
    {u : E → ℝ} {g : ι → E → ℝ} {v : ι → E}
    (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hderiv : ∀ i, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (fun x => fderiv ℝ (u ⋆[lsmul ℝ ℝ, μ] φ) x (v i)) =ᵐ[μ] (g i ⋆[lsmul ℝ ℝ, μ] φ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      ∀ i, eLpNorm ((fun x => fderiv ℝ w x (v i)) - g i) 2 μ < ENNReal.ofReal ε := by
  obtain ⟨β, -, hβu, hβg⟩ := exists_bump_all (μ := μ) hu hg (δ := 1) one_pos hε
  set φ : E → ℝ := β.normed μ with hφdef
  have hφsmooth : ContDiff ℝ ∞ φ := β.contDiff_normed
  have hφcs : HasCompactSupport φ := β.hasCompactSupport_normed
  refine ⟨u ⋆[lsmul ℝ ℝ, μ] φ,
    hφcs.contDiff_convolution_right (lsmul ℝ ℝ) (hu.locallyIntegrable (by norm_num)) hφsmooth,
    ?_, ?_⟩
  · rw [← convolution_comm_real (μ := μ) u φ]
    exact hβu
  · intro i
    have hcongr : eLpNorm ((fun x => fderiv ℝ (u ⋆[lsmul ℝ ℝ, μ] φ) x (v i)) - g i) 2 μ
        = eLpNorm ((g i ⋆[lsmul ℝ ℝ, μ] φ) - g i) 2 μ :=
      eLpNorm_congr_ae ((hderiv i φ hφsmooth hφcs).sub (EventuallyEq.refl _ (g i)))
    rw [hcongr, ← convolution_comm_real (μ := μ) (g i) φ]
    exact hβg i

theorem exists_smooth_approx_of_weakDeriv_forall {ι : Type*} [Finite ι]
    {u : E → ℝ} {g : ι → E → ℝ} {v : ι → E}
    (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hw : ∀ i, HasWeakLineDerivAt μ u (g i) (v i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      ∀ i, eLpNorm ((fun y ↦ fderiv ℝ w y (v i)) - g i) 2 μ < ENNReal.ofReal ε :=
  exists_smooth_approx_forall hu hg
    (fun i _φ hφ hφc ↦ Filter.EventuallyEq.of_eq
      (MeyersSerrin.fderiv_convolution_eq_weakDeriv' (hu.locallyIntegrable one_le_two) (hw i)
        hφ hφc))
    hε

/-! ### Nothing downstream breaks: the old single-direction statements are the case `ι = Unit` -/

/-- the existing `MeyersSerrin.exists_smooth_approx_supported_of_weakDeriv`, re-derived from the
strengthened version -/
theorem exists_smooth_approx_supported_of_weakDeriv_recovered {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} {v : E} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (hw : HasWeakLineDerivAt μ u g v)
    (hcs : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun y ↦ fderiv ℝ w y v) - g) 2 μ < ENNReal.ofReal ε := by
  obtain ⟨w, h1, h2, h3, h4, h5⟩ :=
    exists_smooth_approx_supported_of_weakDeriv_forall (ι := Unit) (μ := μ) hΩ
      (g := fun _ ↦ g) (v := fun _ ↦ v) hu (fun _ ↦ hg) (fun _ ↦ hw) hcs hsub hε
  exact ⟨w, h1, h2, h3, h4, h5 ()⟩

/-- the existing `MeyersSerrin.exists_smooth_approx_of_weakDeriv`, re-derived -/
theorem exists_smooth_approx_of_weakDeriv_recovered {u g : E → ℝ} {v : E}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (hw : HasWeakLineDerivAt μ u g v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun y ↦ fderiv ℝ w y v) - g) 2 μ < ENNReal.ofReal ε := by
  obtain ⟨w, h1, h2, h3⟩ :=
    exists_smooth_approx_of_weakDeriv_forall (ι := Unit) (μ := μ)
      (g := fun _ ↦ g) (v := fun _ ↦ v) hu (fun _ ↦ hg) (fun _ ↦ hw) hε
  exact ⟨w, h1, h2, h3 ()⟩

/-! ## 1b. One mollifier for the complete finite `W^{2,2}` coordinate graph -/

/-- **One scalar bump controls a finite first/second-order graph.**

The first-order slots are indexed by `i`, and the second-order slots by the ordered pairs
`(i,j)`.  Internally they are one finite sum type, so `exists_bump_all` selects a single bump after
all convergence conditions have been imposed.  In particular, this statement cannot be satisfied
by choosing unrelated smoothings for the different derivative slots. -/
theorem exists_bump_all_second {ι : Type*} [Finite ι]
    {f : E → ℝ} {g : ι → E → ℝ} {h : ι → ι → E → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hh : ∀ i j, MemLp (h i j) 2 μ) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ContDiffBump (0 : E), β.rOut < δ ∧
      eLpNorm ((β.normed μ ⋆[lsmul ℝ ℝ, μ] f) - f) 2 μ < ENNReal.ofReal ε ∧
      (∀ i, eLpNorm ((β.normed μ ⋆[lsmul ℝ ℝ, μ] g i) - g i) 2 μ < ENNReal.ofReal ε) ∧
      ∀ i j, eLpNorm ((β.normed μ ⋆[lsmul ℝ ℝ, μ] h i j) - h i j) 2 μ <
        ENNReal.ofReal ε := by
  let slots : Sum ι (ι × ι) → E → ℝ
    | Sum.inl i => g i
    | Sum.inr ij => h ij.1 ij.2
  have hslots : ∀ s, MemLp (slots s) 2 μ := by
    intro s
    cases s with
    | inl i => exact hg i
    | inr ij => exact hh ij.1 ij.2
  obtain ⟨β, hβδ, hβf, hβslots⟩ :=
    exists_bump_all (μ := μ) (ι := Sum ι (ι × ι)) hf hslots hδ hε
  refine ⟨β, hβδ, hβf, ?_, ?_⟩
  · intro i
    simpa [slots] using hβslots (Sum.inl i)
  · intro i j
    simpa [slots] using hβslots (Sum.inr (i, j))

/-- **Supported finite-family second-order Meyers--Serrin.**

For one finite family of directions, a single scalar convolution simultaneously approximates the
function, every first weak directional derivative, and every ordered second weak directional
derivative.  The support remains in `Ω`, making this the Euclidean analytic input for a finite
atlas or a compact collar.  The two weak-derivative hypotheses are separate: first derivatives do
not arise by projecting a collection of independently chosen second-order approximants.

This theorem deliberately stops before geometric extension, a partition of unity, chart Jacobian
bounds, and connection corrections; those are the explicit residual transport/gluing steps. -/
theorem exists_smooth_approx_supported_of_weakSecondDeriv_forall
    {ι : Type*} [Finite ι] {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} {g : ι → E → ℝ} {h : ι → ι → E → ℝ} {v : ι → E}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hh : ∀ i j, MemLp (h i j) 2 μ)
    (hw₁ : ∀ i, HasWeakLineDerivAt μ f (g i) (v i))
    (hw₂ : ∀ i j, HasWeakLineDerivAt μ (g i) (h i j) (v j))
    (hcs : HasCompactSupport f) (hsub : tsupport f ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧
      eLpNorm (u - f) 2 μ < ENNReal.ofReal ε ∧
      (∀ i, eLpNorm ((fun x ↦ fderiv ℝ u x (v i)) - g i) 2 μ < ENNReal.ofReal ε) ∧
      ∀ i j,
        eLpNorm ((fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (v i)) x (v j)) - h i j)
            2 μ < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hδΩ⟩ := hcs.exists_cthickening_subset_open hΩ hsub
  obtain ⟨β, hβδ, hβf, hβg, hβh⟩ := exists_bump_all_second (μ := μ) hf hg hh hδ hε
  set φ : E → ℝ := β.normed μ with hφdef
  have hφsmooth : ContDiff ℝ ∞ φ := β.contDiff_normed
  have hφcs : HasCompactSupport φ := β.hasCompactSupport_normed
  have hfirst (i : ι) :
      (fun x ↦ fderiv ℝ (convolution f φ (lsmul ℝ ℝ) μ) x (v i)) =
        convolution (g i) φ (lsmul ℝ ℝ) μ := by
    exact MeyersSerrin.fderiv_convolution_eq_weakDeriv'
      (hf.locallyIntegrable one_le_two) (hw₁ i) hφsmooth hφcs
  have hsecond (i j : ι) :
      (fun x ↦ fderiv ℝ
        (fun y ↦ fderiv ℝ (convolution f φ (lsmul ℝ ℝ) μ) y (v i)) x (v j)) =
        convolution (h i j) φ (lsmul ℝ ℝ) μ := by
    rw [hfirst i]
    exact MeyersSerrin.fderiv_convolution_eq_weakDeriv'
      ((hg i).locallyIntegrable one_le_two) (hw₂ i j) hφsmooth hφcs
  refine ⟨convolution f φ (lsmul ℝ ℝ) μ,
    hφcs.contDiff_convolution_right (lsmul ℝ ℝ) (hf.locallyIntegrable one_le_two) hφsmooth,
    HasCompactSupport.convolution (L := lsmul ℝ ℝ) (μ := μ) hcs hφcs, ?_, ?_, ?_, ?_⟩
  · refine (MeyersSerrin.tsupport_convolution_bump_subset (μ := μ) (u := f) β).trans ?_
    exact (Metric.cthickening_mono (le_of_lt hβδ) _).trans hδΩ
  · rw [← convolution_comm_real (μ := μ) f φ]
    exact hβf
  · intro i
    rw [hfirst i, ← convolution_comm_real (μ := μ) (g i) φ]
    exact hβg i
  · intro i j
    rw [hsecond i j, ← convolution_comm_real (μ := μ) (h i j) φ]
    exact hβh i j

/-- **Finite-family supported `W^{2,2}` density in dominated target measures.**

The same supported approximant is read in a value measure, a finite family of first-slot
measures, and a finite family of ordered second-slot measures.  The displayed domination
hypotheses are the precise remaining weight/Jacobian interface for chart and collar consumers;
this theorem supplies no geometric extension, partition of unity, Jacobian estimate, or
connection correction. -/
theorem exists_smooth_approx_supported_of_weakSecondDeriv_forall_of_measure_le_smul
    {ι : Type*} [Finite ι]
    {ν₀ : Measure E} {ν₁ : ι → Measure E} {ν₂ : ι → ι → Measure E}
    {c₀ : ℝ≥0∞} {c₁ : ι → ℝ≥0∞} {c₂ : ι → ι → ℝ≥0∞}
    {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} {g : ι → E → ℝ} {h : ι → ι → E → ℝ} {v : ι → E}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hh : ∀ i j, MemLp (h i j) 2 μ)
    (hw₁ : ∀ i, HasWeakLineDerivAt μ f (g i) (v i))
    (hw₂ : ∀ i j, HasWeakLineDerivAt μ (g i) (h i j) (v j))
    (hcs : HasCompactSupport f) (hsub : tsupport f ⊆ Ω)
    (hν₀ : ν₀ ≤ c₀ • μ) (hν₁ : ∀ i, ν₁ i ≤ c₁ i • μ)
    (hν₂ : ∀ i j, ν₂ i j ≤ c₂ i j • μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧
      eLpNorm (u - f) 2 ν₀ ≤ c₀ ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal ε ∧
      (∀ i, eLpNorm ((fun x ↦ fderiv ℝ u x (v i)) - g i) 2 (ν₁ i) ≤
        c₁ i ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal ε) ∧
      ∀ i j,
        eLpNorm ((fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (v i)) x (v j)) - h i j)
            2 (ν₂ i j) ≤
          c₂ i j ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal ε := by
  rcases exists_smooth_approx_supported_of_weakSecondDeriv_forall hΩ hf hg hh hw₁ hw₂
      hcs hsub hε with ⟨u, hu, hucs, husub, h₀, h₁, h₂⟩
  refine ⟨u, hu, hucs, husub, ?_, ?_, ?_⟩
  · exact (eLpNorm_le_of_measure_le_smul hν₀).trans (by gcongr)
  · intro i
    exact (eLpNorm_le_of_measure_le_smul (hν₁ i)).trans (by gcongr; exact (h₁ i).le)
  · intro i j
    exact (eLpNorm_le_of_measure_le_smul (hν₂ i j)).trans (by gcongr; exact (h₂ i j).le)

end Euclidean


/-! ## 2. The chart bridge, all basis directions at once -/

section Riemannian

open SteklovLean.ChartBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

/-- **The bridge, strengthened: ONE smooth `w` whose derivative approximates the chart reading of
the gradient in EVERY basis direction.**

Same hypotheses as `SteklovLean.ChartBridge.exists_smooth_approx_chartRep`, except that the basis
index `i` is no longer an argument: it is quantified *inside* the existential.  This is what the
gluing needs, because the manifold gradient norm is bounded by a sum over `i` of the differences
for the *same* `w`. -/
theorem exists_smooth_approx_chartRep_forall (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : M)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E) {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ} (hcg : HasContGrad I h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ chartU I x₀ ∧
      eLpNorm (w - chartRep I x₀ h) 2 μ < ENNReal.ofReal ε ∧
      ∀ i : ι', eLpNorm ((fun y ↦ fderiv ℝ w y (eb i)) - compRep I x₀ eb i h) 2 μ
        < ENNReal.ofReal ε :=
  exists_smooth_approx_supported_of_weakDeriv_forall (isOpen_chartU' I x₀)
    (memLp_chartRep_two I μ x₀ hK hKsub hcg.mdifferentiable hsupp)
    (fun i ↦ memLp_compRep_two I μ x₀ eb i hK hKsub hcg hsupp)
    (fun i ↦ hasWeakLineDerivAt_chartRep I μ x₀ eb i hK hKsub hcg hsupp)
    (hasCompactSupport_chartRep I x₀ hK hKsub hsupp)
    ((tsupport_chartRep_subset I x₀ hK hKsub hsupp).trans hKsub) hε

/-- nothing downstream breaks: the existing `ChartBridge.exists_smooth_approx_chartRep` is the
specialisation of the strengthened one at a single index -/
theorem exists_smooth_approx_chartRep_recovered (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : M)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (eb : Module.Basis ι' ℝ E) (i : ι') {K : Set E}
    (hK : IsCompact K) (hKsub : K ⊆ chartU I x₀) {h : M → ℝ} (hcg : HasContGrad I h)
    (hsupp : ∀ p, p ∉ (extChartAt I x₀).symm '' K → h p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ chartU I x₀ ∧
      eLpNorm (w - chartRep I x₀ h) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun y ↦ fderiv ℝ w y (eb i)) - compRep I x₀ eb i h) 2 μ < ENNReal.ofReal ε := by
  obtain ⟨w, h1, h2, h3, h4, h5⟩ :=
    exists_smooth_approx_chartRep_forall I μ x₀ eb hK hKsub hcg hsupp hε
  exact ⟨w, h1, h2, h3, h4, h5 i⟩

end Riemannian


/-! ### Non-vacuity of the strengthened bridge

The heavy typeclass list of part 2 is inhabited — `RiemannianVolume`'s reference manifold
`REF.MI = Icc 0 1` satisfies all of it — so `exists_smooth_approx_chartRep_forall` is not vacuously
true.  (This is the `∀ i` analogue of the witness in `SteklovLean.ChartBridge`.) -/

section HeavyWitness

open REF SteklovLean.ChartBridge

attribute [local instance] REF.RBstd

example (x₀ : REF.MI) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : REF.E1 → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ chartU (𝓡∂ 1) x₀ ∧
      eLpNorm (w - chartRep (𝓡∂ 1) x₀ (0 : REF.MI → ℝ)) 2 (volume : Measure REF.E1)
          < ENNReal.ofReal ε ∧
      ∀ i : Fin 1, eLpNorm ((fun y ↦ fderiv ℝ w y (b1 i))
          - compRep (𝓡∂ 1) x₀ b1 i (0 : REF.MI → ℝ)) 2 (volume : Measure REF.E1)
          < ENNReal.ofReal ε :=
  exists_smooth_approx_chartRep_forall (𝓡∂ 1) (volume : Measure REF.E1) x₀ b1 isCompact_empty
    (Set.empty_subset _) (HasContGrad.zero (𝓡∂ 1)) (fun _ _ ↦ rfl) hε

end HeavyWitness

end SteklovLean.AllDirections

section AxiomCheck
/-- info: 'SteklovLean.AllDirections.exists_bump_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_bump_all
/-- info: 'SteklovLean.AllDirections.exists_smooth_approx_supported_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_smooth_approx_supported_forall
/-- info: 'SteklovLean.AllDirections.exists_smooth_approx_supported_of_weakDeriv_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_smooth_approx_supported_of_weakDeriv_forall
/-- info: 'SteklovLean.AllDirections.exists_smooth_approx_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_smooth_approx_forall
/-- info: 'SteklovLean.AllDirections.exists_smooth_approx_of_weakDeriv_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_smooth_approx_of_weakDeriv_forall
/-- info: 'SteklovLean.AllDirections.exists_smooth_approx_supported_of_weakDeriv_recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_smooth_approx_supported_of_weakDeriv_recovered
/-- info: 'SteklovLean.AllDirections.exists_smooth_approx_of_weakDeriv_recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_smooth_approx_of_weakDeriv_recovered
/-- info: 'SteklovLean.AllDirections.exists_smooth_approx_chartRep_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_smooth_approx_chartRep_forall
/-- info: 'SteklovLean.AllDirections.exists_smooth_approx_chartRep_recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_smooth_approx_chartRep_recovered
/-- info: 'SteklovLean.AllDirections.exists_bump_all_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_bump_all_second
/-- info: 'SteklovLean.AllDirections.exists_smooth_approx_supported_of_weakSecondDeriv_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_smooth_approx_supported_of_weakSecondDeriv_forall
/-- info: 'SteklovLean.AllDirections.exists_smooth_approx_supported_of_weakSecondDeriv_forall_of_measure_le_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AllDirections.exists_smooth_approx_supported_of_weakSecondDeriv_forall_of_measure_le_smul
end AxiomCheck
