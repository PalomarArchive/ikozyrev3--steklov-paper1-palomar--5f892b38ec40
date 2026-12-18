module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import SteklovLean.HuberOssermanWeights
public import SteklovLean.CylinderWeightedFourier

@[expose] public section

/-!
# Scalar intrinsic-regular-end consequences

This file isolates a single consequence of the scalar conformal-factor clause in Paper 1,
Definition 9.1.  It does **not** define a Riemannian surface or an end, construct a conformal
chart, prove Huber uniformization, derive the factor from an exterior graph, or transfer a
measure, Sobolev norm, or Laplace--Beltrami operator.  In particular, the hypotheses below are
only an explicitly supplied coordinate-factor asymptotic.

The point of recording this separately is that the generalized intrinsic statement permits
arbitrary positive end multiplicity `m`: the elementary tail lower bound is uniform in the
angular circle and does not require the multiplicity-one graph specialization.
-/

noncomputable section

open Filter
open MeasureTheory Set
open InnerProductSpace
open Laplacian
open scoped Topology ComplexConjugate ENNReal

namespace SteklovLean.IntrinsicRegularEnd

/-- In the flat cylindrical weighted carrier, the multiplicity-shifted weight has exactly the
admissibility threshold in Definition 9.1: the homogeneous mode `exp (alpha*t)` is integrable
precisely when `alpha < -delta-m`.  This is the flat consequence of the supplied coordinate
weight convention, not a proof that a geometric end volume form pulls back to that carrier. -/
theorem flat_mode_admissible_iff_multiplicity (alpha delta m : ℝ) :
    HalfLine.InWeighted (delta + m) (fun t ↦ Real.exp (alpha * t)) ↔ alpha < -delta - m := by
  rw [CylindricalEnd.CrossSection.inWeighted_exp_iff]
  constructor <;> intro h <;> linarith

/-- The nonnegative coordinate density associated to a displayed conformal factor.  This is a
coordinate measure weight only; it is not declared to be the Riemannian volume density of any
surface. -/
def conformalCylinderCoordinateDensity
    (lam : ℝ × AddCircle (2 * Real.pi) → ℝ) (p : ℝ × AddCircle (2 * Real.pi)) : NNReal :=
  Real.toNNReal (lam p)

/-- The explicit coordinate measure `lambda dt dtheta` on a half-cylinder.  It is deliberately
defined before any geometric pullback claim: a future conformal-chart theorem must separately
identify a surface measure with this object. -/
noncomputable def conformalCylinderCoordinateMeasure (t₀ : ℝ)
    (lam : ℝ × AddCircle (2 * Real.pi) → ℝ) : Measure (ℝ × AddCircle (2 * Real.pi)) :=
  ((volume.restrict (Ioi t₀)).prod AddCircle.haarAddCircle).withDensity
    (fun p ↦ (conformalCylinderCoordinateDensity lam p : ENNReal))

/-- Pointwise domination of two displayed coordinate factors gives domination of their explicit
coordinate `withDensity` measures.  This is a scalar measure-comparison lemma only; it does not
identify either measure with a geometric volume form. -/
theorem conformalCylinderCoordinateMeasure_mono_of_density_le
    (t₀ : ℝ) {lam₁ lam₂ : ℝ × AddCircle (2 * Real.pi) → ℝ}
    (h : ∀ p, conformalCylinderCoordinateDensity lam₁ p ≤
      conformalCylinderCoordinateDensity lam₂ p) :
    conformalCylinderCoordinateMeasure t₀ lam₁ ≤
      conformalCylinderCoordinateMeasure t₀ lam₂ := by
  unfold conformalCylinderCoordinateMeasure
  exact withDensity_mono (Filter.Eventually.of_forall fun p ↦ by
    exact ENNReal.coe_le_coe.mpr (h p))

/-- The same coordinate-measure comparison only needs density domination on the restricted
half-cylinder where the base measure lives. -/
theorem conformalCylinderCoordinateMeasure_mono_of_density_le_on
    (t₀ : ℝ) {lam₁ lam₂ : ℝ × AddCircle (2 * Real.pi) → ℝ}
    (h : ∀ p, p.1 ∈ Set.Ioi t₀ → conformalCylinderCoordinateDensity lam₁ p ≤
      conformalCylinderCoordinateDensity lam₂ p) :
    conformalCylinderCoordinateMeasure t₀ lam₁ ≤
      conformalCylinderCoordinateMeasure t₀ lam₂ := by
  unfold conformalCylinderCoordinateMeasure
  have hhaar : AddCircle.haarAddCircle.restrict
      (Set.univ : Set (AddCircle (2 * Real.pi))) = AddCircle.haarAddCircle :=
    Measure.restrict_univ
  rw [← hhaar, Measure.prod_restrict]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem
    (measurableSet_Ioi.prod (MeasurableSet.univ : MeasurableSet (Set.univ :
      Set (AddCircle (2 * Real.pi)))))] with p hp
  exact ENNReal.coe_le_coe.mpr (h p hp.1)

/-- A continuous displayed conformal factor gives a coordinate measure finite on compact
subsets of its cylinder tail.  This is local finiteness of the explicitly defined `withDensity`
measure, not finite volume of a geometric regular end and not a volume-pullback theorem. -/
theorem measure_conformalCylinderCoordinateMeasure_lt_top_of_isCompact
    (t₀ : ℝ) {lam : ℝ × AddCircle (2 * Real.pi) → ℝ} (hlam : Continuous lam)
    {K : Set (ℝ × AddCircle (2 * Real.pi))} (hK : IsCompact K) :
    conformalCylinderCoordinateMeasure t₀ lam K < ⊤ := by
  let μ : Measure (ℝ × AddCircle (2 * Real.pi)) :=
    (volume.restrict (Ioi t₀)).prod AddCircle.haarAddCircle
  have hμK : μ K ≠ ⊤ := hK.measure_ne_top
  have hdensity : Continuous (conformalCylinderCoordinateDensity lam) :=
    continuous_real_toNNReal.comp hlam
  rw [conformalCylinderCoordinateMeasure, withDensity_apply _ hK.measurableSet]
  exact MeasureTheory.setLIntegral_lt_top_of_bddAbove hμK
    (hK.bddAbove_image hdensity.continuousOn)

/-- The explicit continuous coordinate-density measure is finite on compact subsets.  This makes
the coordinate tail available to APIs which explicitly require `IsFiniteMeasureOnCompacts`; it
does not promote that coordinate measure to the measure of a paper surface. -/
theorem isFiniteMeasureOnCompacts_conformalCylinderCoordinateMeasure
    (t₀ : ℝ) {lam : ℝ × AddCircle (2 * Real.pi) → ℝ} (hlam : Continuous lam) :
    IsFiniteMeasureOnCompacts (conformalCylinderCoordinateMeasure t₀ lam) := by
  constructor
  intro K hK
  exact measure_conformalCylinderCoordinateMeasure_lt_top_of_isCompact t₀ hlam hK

/-- A source-shaped intrinsic regular-end factor asymptotic has an eventual positive lower
comparison, uniformly over the angular circle.  This consumes only the displayed factorization
and its explicit uniform exponentially decaying scalar error majorant; it makes no geometric
claim about the origin of `lam`. -/
theorem eventually_conformal_lower_of_isBigO_exp_neg_multiplicity
    {m c mu : ℝ} (hc : 0 < c) (hmu : 0 < mu)
    {lam eps : ℝ → AddCircle (2 * Real.pi) → ℝ} {E : ℝ → ℝ}
    (hlam : ∀ t theta, lam t theta = c * Real.exp (2 * m * t) * (1 + eps t theta))
    (hE : Asymptotics.IsBigO Filter.atTop E (fun t ↦ Real.exp (-mu * t)))
    (heps : ∀ t theta, |eps t theta| ≤ E t) :
    ∀ᶠ t in Filter.atTop, ∀ theta, (c / 2) * Real.exp (2 * m * t) ≤ lam t theta := by
  have hlinear : Filter.Tendsto (fun t : ℝ ↦ mu * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hmu tendsto_id
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-mu * t)) Filter.atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear).congr fun t ↦ by
      simp only [Function.comp_apply, neg_mul]
  have hzero : Filter.Tendsto E Filter.atTop (𝓝 0) := hE.trans_tendsto hexp
  filter_upwards [hzero.eventually (eventually_lt_nhds (by norm_num : 0 < (1 / 2 : ℝ)))]
    with t ht theta
  have hfac : (1 / 2 : ℝ) ≤ 1 + eps t theta := by
    have hneg : -E t ≤ eps t theta := neg_le_of_abs_le (heps t theta)
    linarith
  rw [hlam t theta]
  calc
    (c / 2) * Real.exp (2 * m * t) =
        (c * Real.exp (2 * m * t)) * (1 / 2) := by ring
    _ ≤ (c * Real.exp (2 * m * t)) * (1 + eps t theta) :=
      mul_le_mul_of_nonneg_left hfac (mul_nonneg hc.le (Real.exp_nonneg _))

/-- The same supplied coordinate-factor asymptotic is eventually positive at every angular
point.  This is the scalar positivity premise available to a future proof that a geometric
Laplacian has the displayed conformal-coordinate formula; this theorem itself does not define
such an operator. -/
theorem eventually_conformal_pos_of_isBigO_exp_neg_multiplicity
    {m c mu : ℝ} (hc : 0 < c) (hmu : 0 < mu)
    {lam eps : ℝ → AddCircle (2 * Real.pi) → ℝ} {E : ℝ → ℝ}
    (hlam : ∀ t theta, lam t theta = c * Real.exp (2 * m * t) * (1 + eps t theta))
    (hE : Asymptotics.IsBigO Filter.atTop E (fun t ↦ Real.exp (-mu * t)))
    (heps : ∀ t theta, |eps t theta| ≤ E t) :
    ∀ᶠ t in Filter.atTop, ∀ theta, 0 < lam t theta := by
  filter_upwards [eventually_conformal_lower_of_isBigO_exp_neg_multiplicity
    hc hmu hlam hE heps] with t ht theta
  exact lt_of_lt_of_le (mul_pos (by linarith) (Real.exp_pos _)) (ht theta)

/-- The same source-shaped asymptotic has the matching eventual upper comparison, uniformly in
the angular circle.  Together with the lower comparison this is only a scalar equivalence of
coordinate factors; it is not a comparison of measures or Sobolev norms. -/
theorem eventually_conformal_upper_of_isBigO_exp_neg_multiplicity
    {m c mu : ℝ} (hc : 0 < c) (hmu : 0 < mu)
    {lam eps : ℝ → AddCircle (2 * Real.pi) → ℝ} {E : ℝ → ℝ}
    (hlam : ∀ t theta, lam t theta = c * Real.exp (2 * m * t) * (1 + eps t theta))
    (hE : Asymptotics.IsBigO Filter.atTop E (fun t ↦ Real.exp (-mu * t)))
    (heps : ∀ t theta, |eps t theta| ≤ E t) :
    ∀ᶠ t in Filter.atTop, ∀ theta, lam t theta ≤ (3 * c / 2) * Real.exp (2 * m * t) := by
  have hlinear : Filter.Tendsto (fun t : ℝ ↦ mu * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hmu tendsto_id
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-mu * t)) Filter.atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear).congr fun t ↦ by
      simp only [Function.comp_apply, neg_mul]
  have hzero : Filter.Tendsto E Filter.atTop (𝓝 0) := hE.trans_tendsto hexp
  filter_upwards [hzero.eventually (eventually_lt_nhds (by norm_num : 0 < (1 / 2 : ℝ)))]
    with t ht theta
  have hfac : 1 + eps t theta ≤ (3 / 2 : ℝ) := by
    have heps_le : eps t theta ≤ E t := le_trans (le_abs_self _) (heps t theta)
    linarith
  rw [hlam t theta]
  calc
    c * Real.exp (2 * m * t) * (1 + eps t theta) ≤
        (c * Real.exp (2 * m * t)) * (3 / 2) :=
      mul_le_mul_of_nonneg_left hfac (mul_nonneg hc.le (Real.exp_nonneg _))
    _ = (3 * c / 2) * Real.exp (2 * m * t) := by ring

/-- The supplied factor asymptotic therefore gives one uniform tail on which `lambda` is
two-sided comparable with its multiplicity-`m` model factor.  The theorem deliberately stops
before any measure pullback or geometric metric conclusion. -/
theorem eventually_conformal_bounds_of_isBigO_exp_neg_multiplicity
    {m c mu : ℝ} (hc : 0 < c) (hmu : 0 < mu)
    {lam eps : ℝ → AddCircle (2 * Real.pi) → ℝ} {E : ℝ → ℝ}
    (hlam : ∀ t theta, lam t theta = c * Real.exp (2 * m * t) * (1 + eps t theta))
    (hE : Asymptotics.IsBigO Filter.atTop E (fun t ↦ Real.exp (-mu * t)))
    (heps : ∀ t theta, |eps t theta| ≤ E t) :
    ∀ᶠ t in Filter.atTop, ∀ theta,
      (c / 2) * Real.exp (2 * m * t) ≤ lam t theta ∧
        lam t theta ≤ (3 * c / 2) * Real.exp (2 * m * t) := by
  filter_upwards [eventually_conformal_lower_of_isBigO_exp_neg_multiplicity hc hmu hlam hE heps,
    eventually_conformal_upper_of_isBigO_exp_neg_multiplicity hc hmu hlam hE heps]
    with t hlow hupp theta
  exact ⟨hlow theta, hupp theta⟩

/-- The scalar two-sided tail comparison gives a genuine order comparison between the explicit
coordinate `withDensity` measure of `lambda` and the corresponding model measures.  This is the
measure-level form of the supplied scalar asymptotic; it still does not identify either measure
with the Riemannian volume of a geometric end. -/
theorem exists_conformalCylinderCoordinateMeasure_mono_model_of_isBigO_exp_neg_multiplicity
    {m c mu : ℝ} (hc : 0 < c) (hmu : 0 < mu)
    {lam eps : ℝ → AddCircle (2 * Real.pi) → ℝ} {E : ℝ → ℝ}
    (hlam : ∀ t theta, lam t theta = c * Real.exp (2 * m * t) * (1 + eps t theta))
    (hE : Asymptotics.IsBigO Filter.atTop E (fun t ↦ Real.exp (-mu * t)))
    (heps : ∀ t theta, |eps t theta| ≤ E t) :
    ∃ T : ℝ,
      conformalCylinderCoordinateMeasure T
          (fun p : ℝ × AddCircle (2 * Real.pi) ↦ (c / 2) * Real.exp (2 * m * p.1)) ≤
        conformalCylinderCoordinateMeasure T (fun p ↦ lam p.1 p.2) ∧
      conformalCylinderCoordinateMeasure T (fun p ↦ lam p.1 p.2) ≤
        conformalCylinderCoordinateMeasure T
          (fun p : ℝ × AddCircle (2 * Real.pi) ↦ (3 * c / 2) * Real.exp (2 * m * p.1)) := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (eventually_conformal_bounds_of_isBigO_exp_neg_multiplicity hc hmu hlam hE heps)
  refine ⟨T, ?_, ?_⟩
  · apply conformalCylinderCoordinateMeasure_mono_of_density_le_on T
    intro p hp
    exact Real.toNNReal_mono (by
      have hbound := (hT p.1 hp.le p.2).1
      simpa [conformalCylinderCoordinateDensity] using hbound)
  · apply conformalCylinderCoordinateMeasure_mono_of_density_le_on T
    intro p hp
    exact Real.toNNReal_mono (by
      have hbound := (hT p.1 hp.le p.2).2
      simpa [conformalCylinderCoordinateDensity] using hbound)

/- The next measure carries the scalar value-slot weight `exp (2 * delta * t)` as well as
the displayed coordinate density.  It is a deliberately explicit coordinate carrier: no
Riemannian volume pullback or paper `W^(0,2)` identification is built into the definition. -/

/-- The scalar weighted coordinate measure associated with a displayed conformal factor.  The
factor `exp (2 * delta * t)` is the model `rho^(2*delta)` for `rho = exp t`; its use here is
only a coordinate-level convention. -/
noncomputable def conformalCylinderWeightedCoordinateMeasure (t₀ δ : ℝ)
    (lam : ℝ × AddCircle (2 * Real.pi) → ℝ) : Measure (ℝ × AddCircle (2 * Real.pi)) :=
  ((volume.restrict (Ioi t₀)).prod AddCircle.haarAddCircle).withDensity
    (fun p ↦ (conformalCylinderCoordinateDensity lam p : ENNReal) *
      ENNReal.ofReal (Real.exp (2 * δ * p.1)))

/-- Pointwise domination of the displayed conformal density transfers to domination of the
explicit weighted coordinate measures.  The exponential weight is retained on both sides and
is not treated as a geometric volume factor. -/
theorem conformalCylinderWeightedCoordinateMeasure_mono_of_density_le_on
    (t₀ δ : ℝ) {lam₁ lam₂ : ℝ × AddCircle (2 * Real.pi) → ℝ}
    (h : ∀ p, p.1 ∈ Set.Ioi t₀ → conformalCylinderCoordinateDensity lam₁ p ≤
      conformalCylinderCoordinateDensity lam₂ p) :
    conformalCylinderWeightedCoordinateMeasure t₀ δ lam₁ ≤
      conformalCylinderWeightedCoordinateMeasure t₀ δ lam₂ := by
  unfold conformalCylinderWeightedCoordinateMeasure
  have hhaar : AddCircle.haarAddCircle.restrict
      (Set.univ : Set (AddCircle (2 * Real.pi))) = AddCircle.haarAddCircle :=
    Measure.restrict_univ
  rw [← hhaar, Measure.prod_restrict]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem
    (measurableSet_Ioi.prod (MeasurableSet.univ : MeasurableSet (Set.univ :
      Set (AddCircle (2 * Real.pi)))))] with p hp
  gcongr
  exact h p hp.1

/-- A supplied scalar regular-end factorization yields the matching two-sided comparison for its
explicit weighted coordinate measure and the multiplicity-`m` model.  This is the first measure
level consumer of the scalar factor bounds; it still does not identify the measure with a
geometric end, a Riemannian volume, or the paper's weighted Sobolev norm. -/
theorem exists_conformalCylinderWeightedCoordinateMeasure_mono_model_of_isBigO_exp_neg_multiplicity
    {m c mu δ : ℝ} (hc : 0 < c) (hmu : 0 < mu)
    {lam eps : ℝ → AddCircle (2 * Real.pi) → ℝ} {E : ℝ → ℝ}
    (hlam : ∀ t theta, lam t theta = c * Real.exp (2 * m * t) * (1 + eps t theta))
    (hE : Asymptotics.IsBigO Filter.atTop E (fun t ↦ Real.exp (-mu * t)))
    (heps : ∀ t theta, |eps t theta| ≤ E t) :
    ∃ T : ℝ,
      conformalCylinderWeightedCoordinateMeasure T δ
          (fun p : ℝ × AddCircle (2 * Real.pi) ↦ (c / 2) * Real.exp (2 * m * p.1)) ≤
        conformalCylinderWeightedCoordinateMeasure T δ (fun p ↦ lam p.1 p.2) ∧
      conformalCylinderWeightedCoordinateMeasure T δ (fun p ↦ lam p.1 p.2) ≤
        conformalCylinderWeightedCoordinateMeasure T δ
          (fun p : ℝ × AddCircle (2 * Real.pi) ↦ (3 * c / 2) * Real.exp (2 * m * p.1)) := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (eventually_conformal_bounds_of_isBigO_exp_neg_multiplicity hc hmu hlam hE heps)
  refine ⟨T, ?_, ?_⟩
  · apply conformalCylinderWeightedCoordinateMeasure_mono_of_density_le_on T δ
    intro p hp
    exact Real.toNNReal_mono (by
      have hbound := (hT p.1 hp.le p.2).1
      simpa [conformalCylinderCoordinateDensity] using hbound)
  · apply conformalCylinderWeightedCoordinateMeasure_mono_of_density_le_on T δ
    intro p hp
    exact Real.toNNReal_mono (by
      have hbound := (hT p.1 hp.le p.2).2
      simpa [conformalCylinderCoordinateDensity] using hbound)

/-- Integrability under the upper model weighted coordinate measure descends to the actual
weighted coordinate measure through the proved measure order.  This is an analytic consumer of
the scalar comparison, with no claim that either measure is geometric. -/
theorem integrable_of_integrable_upper_conformalCylinderWeightedCoordinateMeasure
    {t₀ δ : ℝ} {lam actualUpper : ℝ × AddCircle (2 * Real.pi) → ℝ} {f :
      ℝ × AddCircle (2 * Real.pi) → ℝ}
    (hmeasure : conformalCylinderWeightedCoordinateMeasure t₀ δ lam ≤
      conformalCylinderWeightedCoordinateMeasure t₀ δ actualUpper)
    (hf : Integrable f (conformalCylinderWeightedCoordinateMeasure t₀ δ actualUpper)) :
    Integrable f (conformalCylinderWeightedCoordinateMeasure t₀ δ lam) :=
  hf.mono_measure hmeasure

/-- The same proved measure order acts directly on the `MemLp` interface.  This is the exact
   norm-level form needed by a later weighted slice consumer; it remains a statement about the
   explicit coordinate measures, not about a geometric end or the paper Sobolev space. -/
theorem memLp_of_memLp_upper_conformalCylinderWeightedCoordinateMeasure
    {t₀ δ : ℝ} {lam actualUpper : ℝ × AddCircle (2 * Real.pi) → ℝ}
    {f : ℝ × AddCircle (2 * Real.pi) → ℝ} {p : ℝ≥0∞}
    (hmeasure : conformalCylinderWeightedCoordinateMeasure t₀ δ lam ≤
      conformalCylinderWeightedCoordinateMeasure t₀ δ actualUpper)
    (hf : MemLp f p (conformalCylinderWeightedCoordinateMeasure t₀ δ actualUpper)) :
    MemLp f p (conformalCylinderWeightedCoordinateMeasure t₀ δ lam) :=
  hf.mono_measure hmeasure

/-- The two-sided scalar comparison gives both directions of the available `MemLp` sandwich on
the same tail: an upper model bound descends to the displayed factor, while a displayed-factor
bound descends to the lower model.  This is the exact norm-level consumer of the preceding
measure comparison; it does not identify the coordinate measures with geometric volume, paper
`W^(2,2)_delta`, or the Laplace--Beltrami domain. -/
theorem exists_memLp_sandwich_of_isBigO_exp_neg_multiplicity
    {m c mu δ : ℝ} (hc : 0 < c) (hmu : 0 < mu)
    {lam eps : ℝ → AddCircle (2 * Real.pi) → ℝ} {E : ℝ → ℝ}
    (hlam : ∀ t theta, lam t theta = c * Real.exp (2 * m * t) * (1 + eps t theta))
    (hE : Asymptotics.IsBigO Filter.atTop E (fun t ↦ Real.exp (-mu * t)))
    (heps : ∀ t theta, |eps t theta| ≤ E t)
    {f : ℝ × AddCircle (2 * Real.pi) → ℝ} {p : ℝ≥0∞} :
    ∃ T : ℝ,
      (MemLp f p
          (conformalCylinderWeightedCoordinateMeasure T δ
            (fun q : ℝ × AddCircle (2 * Real.pi) ↦
              (3 * c / 2) * Real.exp (2 * m * q.1)) ) →
        MemLp f p
          (conformalCylinderWeightedCoordinateMeasure T δ (fun q ↦ lam q.1 q.2))) ∧
      (MemLp f p
          (conformalCylinderWeightedCoordinateMeasure T δ (fun q ↦ lam q.1 q.2)) →
        MemLp f p
          (conformalCylinderWeightedCoordinateMeasure T δ
            (fun q : ℝ × AddCircle (2 * Real.pi) ↦
              (c / 2) * Real.exp (2 * m * q.1)))) := by
  obtain ⟨T, hlower, hupper⟩ :=
    exists_conformalCylinderWeightedCoordinateMeasure_mono_model_of_isBigO_exp_neg_multiplicity
      hc hmu hlam hE heps
  refine ⟨T, ?_, ?_⟩
  · intro hf
    exact memLp_of_memLp_upper_conformalCylinderWeightedCoordinateMeasure hupper hf
  · intro hf
    exact memLp_of_memLp_upper_conformalCylinderWeightedCoordinateMeasure hlower hf

/-- A continuous displayed factor gives a weighted coordinate measure finite on compact
subsets.  This is the local-finiteness prerequisite for a future weighted Sobolev construction;
it remains a statement about the explicit coordinate carrier and makes no geometric volume
identification. -/
theorem measure_conformalCylinderWeightedCoordinateMeasure_lt_top_of_isCompact
    (t₀ δ : ℝ) {lam : ℝ × AddCircle (2 * Real.pi) → ℝ} (hlam : Continuous lam)
    {K : Set (ℝ × AddCircle (2 * Real.pi))} (hK : IsCompact K) :
    conformalCylinderWeightedCoordinateMeasure t₀ δ lam K < ⊤ := by
  let μ : Measure (ℝ × AddCircle (2 * Real.pi)) :=
    (volume.restrict (Ioi t₀)).prod AddCircle.haarAddCircle
  have hμK : μ K ≠ ⊤ := hK.measure_ne_top
  have hdensity : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      conformalCylinderCoordinateDensity lam p *
        Real.toNNReal (Real.exp (2 * δ * p.1))) := by
    exact (continuous_real_toNNReal.comp hlam).mul
      (continuous_real_toNNReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))
  rw [conformalCylinderWeightedCoordinateMeasure, withDensity_apply _ hK.measurableSet]
  exact MeasureTheory.setLIntegral_lt_top_of_bddAbove hμK
    (hK.bddAbove_image hdensity.continuousOn)

/-- The weighted coordinate carrier is locally finite under a continuous displayed factor.  This
does not promote it to the measure of a paper surface or to the paper weighted Sobolev measure. -/
theorem isFiniteMeasureOnCompacts_conformalCylinderWeightedCoordinateMeasure
    (t₀ δ : ℝ) {lam : ℝ × AddCircle (2 * Real.pi) → ℝ} (hlam : Continuous lam) :
    IsFiniteMeasureOnCompacts (conformalCylinderWeightedCoordinateMeasure t₀ δ lam) := by
  constructor
  intro K hK
  exact measure_conformalCylinderWeightedCoordinateMeasure_lt_top_of_isCompact t₀ δ hlam hK

/-! ## A flat weighted-coordinate consumer

The following definition and theorem make the preceding measure carrier usable by the already
proved half-line weighted estimates.  The theorem is intentionally stated for a square of a
scalar function, which is the exact scalar integrand in `HalfLine.InWeighted`; it is not an
identification of the paper's geometric Sobolev space with this model carrier.
-/

/-- The flat cylinder carrier with scalar value-slot weight `exp (2 * kappa * t)`. -/
noncomputable def flatCylinderWeightedMeasure (κ : ℝ) :
    Measure (ℝ × AddCircle (2 * Real.pi)) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle).withDensity
    (fun p ↦ ENNReal.ofReal (Real.exp (2 * κ * p.1)))

/-- The flat cylinder carrier is exactly the weighted coordinate carrier for the model factor
`lambda = exp (2t)`, after the scalar shift `kappa = delta + 1`.  This is an equality of the two
explicit model measures, not a geometric volume-pullback statement. -/
theorem conformalCylinderWeightedCoordinateMeasure_model_eq_flat (δ : ℝ) :
    conformalCylinderWeightedCoordinateMeasure 0 δ
        (fun p : ℝ × AddCircle (2 * Real.pi) ↦ Real.exp (2 * p.1)) =
      flatCylinderWeightedMeasure (δ + 1) := by
  unfold conformalCylinderWeightedCoordinateMeasure flatCylinderWeightedMeasure
  apply withDensity_congr_ae
  filter_upwards [] with p
  simp only [conformalCylinderCoordinateDensity, ENNReal.ofNNReal_toNNReal]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← Real.exp_add]
  congr 1
  ring

/-- The same explicit carrier identity keeps both the multiplicity and the leading constant:
the model factor `c * exp (2*m*t)` produces the flat value-slot exponent `delta + m`, up to the
constant measure factor `ofReal c`.  This is a coordinate-model equality only. -/
theorem conformalCylinderWeightedCoordinateMeasure_model_eq_smul_flat
    {c m δ : ℝ} (hc : 0 ≤ c) :
    conformalCylinderWeightedCoordinateMeasure 0 δ
        (fun p : ℝ × AddCircle (2 * Real.pi) ↦
          c * Real.exp (2 * m * p.1)) =
      (ENNReal.ofReal c) • flatCylinderWeightedMeasure (δ + m) := by
  unfold conformalCylinderWeightedCoordinateMeasure flatCylinderWeightedMeasure
  rw [← withDensity_smul' (μ :=
    (volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle)
      (ENNReal.ofReal c)
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ENNReal.ofReal (Real.exp (2 * (δ + m) * p.1)))
      ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  filter_upwards [] with p
  simp only [conformalCylinderCoordinateDensity, ENNReal.ofNNReal_toNNReal,
    Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_mul hc, mul_assoc]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← Real.exp_add]
  congr 1
  ring

/-- The named quotient-cylinder model factor gives the same flat weighted carrier.  This is a
coordinate-measure identity only; it does not identify the carrier with a geometric volume form
or with the paper's weighted Sobolev measure. -/
theorem conformalCylinderWeightedCoordinateMeasure_named_model_eq_flat (δ : ℝ) :
    conformalCylinderWeightedCoordinateMeasure 0 δ
        HuberOssermanConformal.modelConformalCoordinateFactorCircle =
      flatCylinderWeightedMeasure (δ + 1) := by
  change conformalCylinderWeightedCoordinateMeasure 0 δ
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦ Real.exp (2 * p.1)) =
    flatCylinderWeightedMeasure (δ + 1)
  exact conformalCylinderWeightedCoordinateMeasure_model_eq_flat δ

/-- For an arbitrary complex field, integrability of its norm square for the flat carrier is
equivalent to integrability against the corresponding raw product density.  This is the exact
measure conversion used by the already compiled flat Fourier estimates. -/
theorem integrable_norm_sq_flatCylinderWeightedMeasure_iff
    {κ : ℝ} {u : ℝ × AddCircle (2 * Real.pi) → ℂ} :
    Integrable (fun p ↦ ‖u p‖ ^ 2) (flatCylinderWeightedMeasure κ) ↔
      Integrable (fun p ↦ ‖u p‖ ^ 2 * Real.exp (2 * κ * p.1))
        ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle) := by
  unfold flatCylinderWeightedMeasure
  have hmeas : Measurable (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      ENNReal.ofReal (Real.exp (2 * κ * p.1))) := by
    fun_prop
  have hfinite : ∀ᵐ p : ℝ × AddCircle (2 * Real.pi) ∂
      ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle),
      ENNReal.ofReal (Real.exp (2 * κ * p.1)) < ⊤ := by
    filter_upwards [] with p
    exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hmeas hfinite]
  have hdensity_toReal :
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖u p‖ ^ 2 * (ENNReal.ofReal (Real.exp (2 * κ * p.1))).toReal) =
      (fun p ↦ ‖u p‖ ^ 2 * Real.exp (2 * κ * p.1)) := by
    funext p
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [hdensity_toReal]

/-- A half-line weighted square is integrable on the flat cylinder with the corresponding
coordinate density.  This is a genuine product/`withDensity` calculation; no geometric
pullback or paper `W^(2,2)_delta` theorem is used. -/
theorem integrable_sq_flatCylinderWeightedMeasure_of_inWeighted
    {κ : ℝ} {u : ℝ → ℝ} (hu : HalfLine.InWeighted κ u) :
    Integrable (fun p : ℝ × AddCircle (2 * Real.pi) ↦ (u p.1) ^ 2)
      (flatCylinderWeightedMeasure κ) := by
  unfold flatCylinderWeightedMeasure
  have hmeas : Measurable (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      ENNReal.ofReal (Real.exp (2 * κ * p.1))) := by
    fun_prop
  have hfinite : ∀ᵐ p : ℝ × AddCircle (2 * Real.pi) ∂
      ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle),
      ENNReal.ofReal (Real.exp (2 * κ * p.1)) < ⊤ := by
    filter_upwards [] with p
    exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hmeas hfinite]
  let hperiod : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  have hhaar : @AddCircle.haarAddCircle (2 * Real.pi) hperiod ≠ 0 :=
    IsProbabilityMeasure.ne_zero _
  have hprod : Integrable
      ((fun t : ℝ ↦ (u t) ^ 2 * Real.exp (2 * κ * t)) ·.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (@AddCircle.haarAddCircle (2 * Real.pi) hperiod)) := by
    exact (Integrable.comp_fst_iff (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := @AddCircle.haarAddCircle (2 * Real.pi) hperiod)
      (f := fun t : ℝ ↦ (u t) ^ 2 * Real.exp (2 * κ * t)) hhaar).2 hu
  have hdensity_toReal :
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        (u p.1) ^ 2 * (ENNReal.ofReal (Real.exp (2 * κ * p.1))).toReal) =
      (fun p ↦ (u p.1) ^ 2 * Real.exp (2 * κ * p.1)) := by
    funext p
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [hdensity_toReal]
  exact hprod

/-- A half-line weighted square therefore transfers to every nonnegative multiplicity-`m` model
carrier, including its leading constant.  The result is still only a coordinate-model consumer;
it does not provide the tail translation needed to compare an eventual geometric carrier with
the flat half-cylinder. -/
theorem integrable_sq_multiplicity_model_conformalCylinderWeightedCoordinateMeasure_of_inWeighted
    {c m δ : ℝ} (hc : 0 ≤ c) {u : ℝ → ℝ}
    (hu : HalfLine.InWeighted (δ + m) u) :
    Integrable (fun p : ℝ × AddCircle (2 * Real.pi) ↦ (u p.1) ^ 2)
      (conformalCylinderWeightedCoordinateMeasure 0 δ
        (fun p ↦ c * Real.exp (2 * m * p.1))) := by
  rw [conformalCylinderWeightedCoordinateMeasure_model_eq_smul_flat hc]
  exact (integrable_sq_flatCylinderWeightedMeasure_of_inWeighted hu).smul_measure
    ENNReal.ofReal_ne_top

/- A uniform exponential cylinder bound is now consumed by the scalar flat carrier.  The bound is
deliberately global on the model half-cylinder: an eventual meromorphic estimate still needs a
separate finite-initial-strip or shifted-tail argument before it can use this theorem. -/
theorem integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp
    {δ C : ℝ} (hδ : δ < -2) (hC : 0 ≤ C)
    {u : ℝ × AddCircle (2 * Real.pi) → ℂ} (hu : Continuous u)
    (hbound : ∀ p, ‖u p‖ ≤ C * Real.exp p.1) :
    Integrable (fun p ↦ ‖u p‖ ^ 2)
      (flatCylinderWeightedMeasure (δ + 1)) := by
  have hgrow : HalfLine.InWeighted (δ + 1) HalfLine.grow :=
    (HalfLine.inWeighted_grow_iff (δ + 1)).2 (by linarith)
  have hscaled : HalfLine.InWeighted (δ + 1)
      (fun t ↦ C * HalfLine.grow t) := hgrow.smul
  have hmajor := integrable_sq_flatCylinderWeightedMeasure_of_inWeighted hscaled
  have hu_sq : AEStronglyMeasurable (fun p ↦ ‖u p‖ ^ 2)
      (flatCylinderWeightedMeasure (δ + 1)) :=
    ((hu.norm).pow 2).aestronglyMeasurable
  refine Integrable.mono' hmajor hu_sq ?_
  filter_upwards [] with p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖u p‖))]
  have hsq : ‖u p‖ ^ 2 ≤ (C * Real.exp p.1) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.exp_nonneg _))).2 (hbound p)
  simpa [HalfLine.grow] using hsq

/- An eventual exponential bound can be used without pretending that the initial finite strip is
covered: a positive translation moves the whole model carrier into the eventual tail. -/
theorem exists_integrable_norm_sq_flatCylinderWeightedMeasure_of_eventually_norm_le_exp
    {δ C : ℝ} (hδ : δ < -2) (hC : 0 ≤ C)
    {u : ℝ × AddCircle (2 * Real.pi) → ℂ} (hu : Continuous u)
    (hbound : ∀ᶠ t in atTop, ∀ θ, ‖u (t, θ)‖ ≤ C * Real.exp t) :
    ∃ T : ℝ, 0 < T ∧
      Integrable (fun p ↦ ‖u (p.1 + T, p.2)‖ ^ 2)
        (flatCylinderWeightedMeasure (δ + 1)) := by
  obtain ⟨b, hb⟩ := (eventually_atTop.1 hbound)
  let T : ℝ := max b 1
  have hT : 0 < T := by
    dsimp [T]
    exact lt_of_lt_of_le (by norm_num) (le_max_right b 1)
  have hCT : 0 ≤ C * Real.exp T := mul_nonneg hC (Real.exp_nonneg _)
  let uShift : ℝ × AddCircle (2 * Real.pi) → ℂ :=
    fun p ↦ u (p.1 + T, p.2)
  have huShift : Continuous uShift := by
    apply hu.comp
    fun_prop
  have hmajorFlat : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖((C * Real.exp T * Real.exp p.1 : ℝ) : ℂ)‖ ^ 2)
      (flatCylinderWeightedMeasure (δ + 1)) := by
    apply integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp hδ hCT
      (u := fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ((C * Real.exp T * Real.exp p.1 : ℝ) : ℂ))
    · fun_prop
    · intro p
      rw [Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hCT (Real.exp_nonneg _))]
  have hmajorRaw :=
    (integrable_norm_sq_flatCylinderWeightedMeasure_iff
      (κ := δ + 1)
      (u := fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ((C * Real.exp T * Real.exp p.1 : ℝ) : ℂ))).1 hmajorFlat
  have hshiftRaw : Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖uShift p‖ ^ 2 * Real.exp (2 * (δ + 1) * p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle) := by
    have huShiftRaw : Continuous uShift := huShift
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × AddCircle (2 * Real.pi) ↦
          ‖uShift p‖ ^ 2 * Real.exp (2 * (δ + 1) * p.1))
        ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle) := by
      fun_prop
    refine Integrable.mono' hmajorRaw hmeas ?_
    have hmem : ∀ᵐ p : ℝ × AddCircle (2 * Real.pi) ∂
        ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle),
        p ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi))) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact ae_restrict_mem
        (measurableSet_Ioi.prod (MeasurableSet.univ :
          MeasurableSet (Set.univ : Set (AddCircle (2 * Real.pi)))))
    filter_upwards [hmem] with p hp
    have htime : b ≤ p.1 + T := by
      have hp1 : 0 < p.1 := hp.1
      calc
        b ≤ T := le_max_left b 1
        _ ≤ p.1 + T := by linarith
    have hbnd := hb (p.1 + T) htime p.2
    have hsq : ‖uShift p‖ ^ 2 ≤
        ((C * Real.exp T) * Real.exp p.1) ^ 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCT (Real.exp_nonneg _))).2
      calc
        ‖uShift p‖ ≤ C * Real.exp (p.1 + T) := by simpa [uShift] using hbnd
        _ = (C * Real.exp T) * Real.exp p.1 := by rw [Real.exp_add]; ring
    have hnonnegL : 0 ≤ ‖uShift p‖ ^ 2 * Real.exp (2 * (δ + 1) * p.1) :=
      mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
    simp only [Real.norm_of_nonneg hnonnegL]
    calc
      ‖uShift p‖ ^ 2 * Real.exp (2 * (δ + 1) * p.1) ≤
          ((C * Real.exp T) * Real.exp p.1) ^ 2 *
            Real.exp (2 * (δ + 1) * p.1) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      _ = ‖((C * Real.exp T * Real.exp p.1 : ℝ) : ℂ)‖ ^ 2 *
            Real.exp (2 * (δ + 1) * p.1) := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hCT (Real.exp_nonneg _))]
  refine ⟨T, hT, ?_⟩
  rw [integrable_norm_sq_flatCylinderWeightedMeasure_iff]
  exact hshiftRaw

/- The two-branch normal-form field descends by adding the two real-part quotient fields.  Since
Re(conj z) = Re z, this is exactly the real part of f + conj g after the puncture pullback. -/
noncomputable def twoBranchCylinderRealPartPullbackCircle
    (f g : ℂ → ℂ) (t : ℝ) : AddCircle (2 * Real.pi) → ℝ :=
  HuberOssermanHarmonic.cylinderRealPartPullbackCircle f t +
    HuberOssermanHarmonic.cylinderRealPartPullbackCircle g t

theorem twoBranchCylinderRealPartPullbackCircle_coe
    (f g : ℂ → ℂ) (t θ : ℝ) :
    twoBranchCylinderRealPartPullbackCircle f g t (θ : AddCircle (2 * Real.pi)) =
      (f (HuberOssermanBridge.punctureExp ((t : ℂ) + Complex.I * (θ : ℂ))) +
        conj (g (HuberOssermanBridge.punctureExp ((t : ℂ) + Complex.I * (θ : ℂ))))).re := by
  rw [twoBranchCylinderRealPartPullbackCircle, Pi.add_apply,
    HuberOssermanHarmonic.cylinderRealPartPullbackCircle_coe,
    HuberOssermanHarmonic.cylinderRealPartPullbackCircle_coe]
  simp only [HuberOssermanHarmonic.cylinderRealPartPullback, Function.comp_apply,
    Complex.add_re, Complex.conj_re]

/-- A field continuous on the punctured plane gives a jointly continuous descended cylinder field.
This is a quotient-carrier fact; it does not assert a geometric chart or a surface measure. -/
theorem continuous_twoBranchCylinderRealPartPullbackCircleUncurried_of_continuousOn_punctured
    {f g : ℂ → ℂ}
    (hf : ContinuousOn f {z : ℂ | z ≠ 0})
    (hg : ContinuousOn g {z : ℂ | z ≠ 0}) :
    Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      twoBranchCylinderRealPartPullbackCircle f g p.1 p.2) := by
  apply Topology.IsQuotientMap.continuous_lift_prod_right
    (isQuotientMap_quotient_mk' :
      Topology.IsQuotientMap
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))))
  change Continuous (fun p : ℝ × ℝ ↦
    (f (HuberOssermanBridge.punctureExp ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) +
      conj (g (HuberOssermanBridge.punctureExp ((p.1 : ℂ) +
        Complex.I * (p.2 : ℂ))))).re)
  apply continuous_iff_continuousAt.2
  intro p
  have hcoord : ContinuousAt
      (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + Complex.I * (q.2 : ℂ)) p := by
    fun_prop
  have hz : ContinuousAt
      (fun q : ℝ × ℝ ↦ HuberOssermanBridge.punctureExp
        ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) p :=
    ContinuousAt.comp' (f := fun q : ℝ × ℝ ↦
      (q.1 : ℂ) + Complex.I * (q.2 : ℂ))
      (g := HuberOssermanBridge.punctureExp) (x := p)
      (HuberOssermanHarmonic.analyticAt_punctureExp
        ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))).continuousAt hcoord
  have hne : HuberOssermanBridge.punctureExp
      ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ≠ 0 :=
    HuberOssermanHarmonic.punctureExp_ne_zero _
  have hfz : ContinuousAt f
      (HuberOssermanBridge.punctureExp ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) :=
    hf.continuousAt (isOpen_compl_singleton.mem_nhds hne)
  have hgz : ContinuousAt g
      (HuberOssermanBridge.punctureExp ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) :=
    hg.continuousAt (isOpen_compl_singleton.mem_nhds hne)
  have hfc : ContinuousAt
      (fun q : ℝ × ℝ ↦ f (HuberOssermanBridge.punctureExp
        ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))) p :=
    ContinuousAt.comp' (f := fun q : ℝ × ℝ ↦ HuberOssermanBridge.punctureExp
      ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) (g := f) (x := p) hfz hz
  have hgc : ContinuousAt
      (fun q : ℝ × ℝ ↦ g (HuberOssermanBridge.punctureExp
        ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))) p :=
    ContinuousAt.comp' (f := fun q : ℝ × ℝ ↦ HuberOssermanBridge.punctureExp
      ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) (g := g) (x := p) hgz hz
  exact Complex.continuous_re.continuousAt.comp'
    (hfc.add (Complex.continuous_conj.continuousAt.comp' hgc))

/-- A supplied meromorphic simple-pole/analytic two-branch field with punctured-plane continuity
feeds the shifted flat weighted carrier.  The meromorphic estimate is still an explicit complex
analysis consequence; this theorem does not derive either branch from a geometric end. -/
theorem exists_integrable_twoBranchCylinderRealPartPullbackCircle_of_meromorphicAt
    {δ : ℝ} (hδ : δ < -2) {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0)
    (hf_cont : ContinuousOn f {z : ℂ | z ≠ 0})
    (hg_cont : ContinuousOn g {z : ℂ | z ≠ 0}) :
    ∃ T : ℝ, 0 < T ∧
      Integrable
        (fun p : ℝ × AddCircle (2 * Real.pi) ↦
          ‖((twoBranchCylinderRealPartPullbackCircle f g (p.1 + T) p.2 : ℝ) : ℂ)‖ ^ 2)
        (flatCylinderWeightedMeasure (δ + 1)) := by
  let u : ℝ × AddCircle (2 * Real.pi) → ℂ := fun p ↦
    ((twoBranchCylinderRealPartPullbackCircle f g p.1 p.2 : ℝ) : ℂ)
  have hu : Continuous u := by
    exact Complex.continuous_ofReal.comp
      (continuous_twoBranchCylinderRealPartPullbackCircleUncurried_of_continuousOn_punctured
        hf_cont hg_cont)
  obtain ⟨C, hC, hbound⟩ :=
    HuberOssermanHarmonic.exists_cylinderRealPartPullback_le_of_onePole_plus_conj_normalForm
      hf horder hg hg_zero
  have hboundCircle : ∀ᶠ t in Filter.atTop, ∀ θ : AddCircle (2 * Real.pi),
      ‖u (t, θ)‖ ≤ C * Real.exp t := by
    filter_upwards [hbound] with t ht θ
    obtain ⟨φ, rfl⟩ :=
      QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
    have hφ := ht φ
    change ‖((twoBranchCylinderRealPartPullbackCircle f g t
      (φ : AddCircle (2 * Real.pi)) : ℝ) : ℂ)‖ ≤ C * Real.exp t
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [twoBranchCylinderRealPartPullbackCircle_coe]
    simpa [HuberOssermanHarmonic.cylinderRealPartPullback,
      Complex.add_re, Complex.conj_re] using hφ
  obtain ⟨T, hT, hweighted⟩ :=
    exists_integrable_norm_sq_flatCylinderWeightedMeasure_of_eventually_norm_le_exp
      hδ hC hu hboundCircle
  refine ⟨T, hT, ?_⟩
  simpa [u] using hweighted

/-- The already constructed positive Fourier tail satisfies the new flat-carrier value-slot
integrability at the translated paper parameter.  This is a direct consumer of the existing raw
product estimate, not a new harmonic-end or Sobolev theorem. -/
theorem integrable_positiveTailDampedFourierPointwise_flatCylinderWeightedMeasure_shift
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi)
      CircleFourierL2.circleFact)) {s δ : ℝ} (hs : 0 < s) (hδ : δ < 0) :
    Integrable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖CircleFourierL2.positiveTailDampedFourierPointwise f (p.1 + s) p.2‖ ^ 2)
      (flatCylinderWeightedMeasure (δ + 1)) := by
  apply (integrable_norm_sq_flatCylinderWeightedMeasure_iff (κ := δ + 1)
    (u := fun p : ℝ × AddCircle (2 * Real.pi) ↦
      CircleFourierL2.positiveTailDampedFourierPointwise f (p.1 + s) p.2)).2
  exact CircleFourierL2.integrable_weighted_norm_sq_uncurry_positiveTailDampedFourierPointwise_shift
    f hs (by linarith)

/-- The preceding model-measure equality lets a half-line weighted square be consumed directly by
the explicit conformal-coordinate carrier.  The statement remains at the flat model level and
does not promote the supplied coordinate factor to a geometric end theorem. -/
theorem integrable_sq_model_conformalCylinderWeightedCoordinateMeasure_of_inWeighted
    {δ : ℝ} {u : ℝ → ℝ} (hu : HalfLine.InWeighted (δ + 1) u) :
    Integrable (fun p : ℝ × AddCircle (2 * Real.pi) ↦ (u p.1) ^ 2)
      (conformalCylinderWeightedCoordinateMeasure 0 δ
        (fun p : ℝ × AddCircle (2 * Real.pi) ↦ Real.exp (2 * p.1))) := by
  rw [conformalCylinderWeightedCoordinateMeasure_model_eq_flat]
  exact integrable_sq_flatCylinderWeightedMeasure_of_inWeighted hu

/-- A continuous complex flat field whose norm square is integrable for the flat weighted carrier
has the existing weighted circle-`L²` slice carrier.  The proof exposes the exact
`withDensity`-to-product calculation rather than treating the two measures as definitionally
interchangeable; it remains a flat slice statement and is not a geometric Sobolev transfer. -/
theorem hasWeightedCircleL2_of_integrable_flatCylinderWeighted_norm_sq
    {κ : ℝ} {u : ℝ × AddCircle (2 * Real.pi) → ℂ} (hu : Continuous u)
    (hprod : Integrable (fun p ↦ ‖u p‖ ^ 2) (flatCylinderWeightedMeasure κ)) :
    CylinderWeightedFourier.HasWeightedCircleL2 κ (fun t ↦
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
        ⟨fun θ ↦ u (t, θ), hu.comp (Continuous.prodMk_right t)⟩) := by
  unfold flatCylinderWeightedMeasure at hprod
  have hmeas : Measurable (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      ENNReal.ofReal (Real.exp (2 * κ * p.1))) := by
    fun_prop
  have hfinite : ∀ᵐ p : ℝ × AddCircle (2 * Real.pi) ∂
      ((volume.restrict (Ioi (0 : ℝ))).prod AddCircle.haarAddCircle),
      ENNReal.ofReal (Real.exp (2 * κ * p.1)) < ⊤ := by
    filter_upwards [] with p
    exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hmeas hfinite] at hprod
  have hdensity_toReal :
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ‖u p‖ ^ 2 * (ENNReal.ofReal (Real.exp (2 * κ * p.1))).toReal) =
      (fun p ↦ ‖u p‖ ^ 2 * Real.exp (2 * κ * p.1)) := by
    funext p
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [hdensity_toReal] at hprod
  exact CylinderWeightedFourier.hasWeightedCircleL2_toLp_of_integrable_weighted_norm_sq hu hprod

/-- The same flat weighted carrier therefore supplies the weighted hypothesis for every named
full-circle Fourier-tail coefficient.  This is the first direct model consumer linking the
coordinate measure to the coefficient interface; the geometric harmonic expansion and its
regular-end transfer remain entirely outside this theorem. -/
theorem inWeighted_fullCircleTailCoeff_of_integrable_flatCylinderWeighted_norm_sq
    {κ : ℝ} {u : ℝ × AddCircle (2 * Real.pi) → ℂ} (hu : Continuous u)
    (hprod : Integrable (fun p ↦ ‖u p‖ ^ 2) (flatCylinderWeightedMeasure κ))
    (k : ℕ) :
    HalfLine.InWeighted κ (fun t ↦
      EndDecay.fullCircleTailCoeff
        (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          ⟨fun θ ↦ u (t, θ), hu.comp (Continuous.prodMk_right t)⟩) k) := by
  let uC₀ : ℝ → C(AddCircle (2 * Real.pi), ℂ) := fun t ↦
    ⟨fun θ ↦ u (t, θ), hu.comp (Continuous.prodMk_right t)⟩
  let uC : ℝ → CylinderWeightedFourier.CircleL2 := fun t ↦
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (uC₀ t)
  have huC₀ : Continuous uC₀ :=
    ContinuousMap.continuous_of_continuous_uncurry uC₀ hu
  have huSlice : AEStronglyMeasurable uC (volume.restrict (Ioi (0 : ℝ))) :=
    ((ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ).continuous.comp huC₀).aestronglyMeasurable
  have hweighted : CylinderWeightedFourier.HasWeightedCircleL2 κ uC := by
    simpa [uC, uC₀] using
      (hasWeightedCircleL2_of_integrable_flatCylinderWeighted_norm_sq hu hprod)
  simpa [uC] using
    (CylinderWeightedFourier.inWeighted_fullCircleTailCoeff_of_weightedCircleL2
      huSlice hweighted (k := k))

/-- The direct two-branch meromorphic consumer also supplies the named full-circle tail
coefficients after the same positive translation.  This is still a flat quotient-cylinder
statement: it does not identify these coefficients with the paper's graph-polar functionals. -/
theorem exists_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt
    {δ : ℝ} (hδ : δ < -2) {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0)
    (hf_cont : ContinuousOn f {z : ℂ | z ≠ 0})
    (hg_cont : ContinuousOn g {z : ℂ | z ≠ 0}) :
    ∃ T : ℝ, 0 < T ∧ ∀ k : ℕ, HalfLine.InWeighted (δ + 1) (fun t ↦
      EndDecay.fullCircleTailCoeff
        (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          ⟨fun θ ↦
              ((twoBranchCylinderRealPartPullbackCircle f g (t + T) θ : ℝ) : ℂ),
            Complex.continuous_ofReal.comp
              ((continuous_twoBranchCylinderRealPartPullbackCircleUncurried_of_continuousOn_punctured
                hf_cont hg_cont).comp (Continuous.prodMk_right (t + T)))⟩) k) := by
  obtain ⟨T, hT, hweighted⟩ :=
    exists_integrable_twoBranchCylinderRealPartPullbackCircle_of_meromorphicAt
      hδ hf horder hg hg_zero hf_cont hg_cont
  let u : ℝ × AddCircle (2 * Real.pi) → ℂ := fun p ↦
    ((twoBranchCylinderRealPartPullbackCircle f g p.1 p.2 : ℝ) : ℂ)
  have hu : Continuous u := by
    exact Complex.continuous_ofReal.comp
      (continuous_twoBranchCylinderRealPartPullbackCircleUncurried_of_continuousOn_punctured
        hf_cont hg_cont)
  let uShift : ℝ × AddCircle (2 * Real.pi) → ℂ := fun p ↦ u (p.1 + T, p.2)
  have huShift : Continuous uShift := by
    apply hu.comp
    fun_prop
  have hprod : Integrable (fun p ↦ ‖uShift p‖ ^ 2)
      (flatCylinderWeightedMeasure (δ + 1)) := by
    simpa [uShift, u] using hweighted
  refine ⟨T, hT, ?_⟩
  intro k
  have hcoeff :=
    inWeighted_fullCircleTailCoeff_of_integrable_flatCylinderWeighted_norm_sq
      huShift hprod k
  simpa [uShift, u] using hcoeff

/-- The same coefficient consumer in the article's exact window.  The extra inequalities are
recorded explicitly so the translated carrier parameter is not silently confused with a broader
one-sided condition. -/
theorem exists_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt_paperWindow
    {δ : ℝ} (hδ : -3 < δ ∧ δ < -2) {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0)
    (hf_cont : ContinuousOn f {z : ℂ | z ≠ 0})
    (hg_cont : ContinuousOn g {z : ℂ | z ≠ 0}) :
    ∃ T : ℝ, 0 < T ∧ -2 < δ + 1 ∧ δ + 1 < -1 ∧ ∀ k : ℕ, HalfLine.InWeighted (δ + 1) (fun t ↦
      EndDecay.fullCircleTailCoeff
        (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          ⟨fun θ ↦
              ((twoBranchCylinderRealPartPullbackCircle f g (t + T) θ : ℝ) : ℂ),
            Complex.continuous_ofReal.comp
              ((continuous_twoBranchCylinderRealPartPullbackCircleUncurried_of_continuousOn_punctured
                hf_cont hg_cont).comp (Continuous.prodMk_right (t + T)))⟩) k) := by
  obtain ⟨T, hT, hcoeff⟩ :=
    exists_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt
      hδ.2 hf horder hg hg_zero hf_cont hg_cont
  refine ⟨T, hT, ?_, ?_, hcoeff⟩ <;> linarith [hδ.1, hδ.2]

/- The two independently extracted tail thresholds can be packaged without pretending that the
   supplied analytic normal form is a geometric end.  This is the first compact consumer that
   carries both the flat harmonic equation and the paper-window full-circle coefficient slots. -/
theorem exists_harmonic_and_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt_paperWindow
    {δ : ℝ} (hδ : -3 < δ ∧ δ < -2) {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0)
    (hf_cont : ContinuousOn f {z : ℂ | z ≠ 0})
    (hg_cont : ContinuousOn g {z : ℂ | z ≠ 0}) :
    ∃ t₀ : ℝ,
      HarmonicOnNhd
        (fun w : ℂ ↦ (f (HuberOssermanBridge.punctureExp w) +
          conj (g (HuberOssermanBridge.punctureExp w))).re)
        {w : ℂ | t₀ < w.re} ∧
      ∃ T : ℝ, 0 < T ∧ -2 < δ + 1 ∧ δ + 1 < -1 ∧
        ∀ k : ℕ, HalfLine.InWeighted (δ + 1) (fun t ↦
          EndDecay.fullCircleTailCoeff
            (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
              ⟨fun θ ↦
                  ((twoBranchCylinderRealPartPullbackCircle f g (t + T) θ : ℝ) : ℂ),
                Complex.continuous_ofReal.comp
                  ((continuous_twoBranchCylinderRealPartPullbackCircleUncurried_of_continuousOn_punctured
                    hf_cont hg_cont).comp (Continuous.prodMk_right (t + T)))⟩) k) := by
  obtain ⟨t₀, hharmonic⟩ :=
    HuberOssermanHarmonic.exists_harmonicOnNhd_twoBranchCylinderPullback_of_meromorphicAt hf hg
  obtain ⟨T, hT, hδ₁, hδ₂, hcoeff⟩ :=
    exists_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt_paperWindow
      hδ hf horder hg hg_zero hf_cont hg_cont
  exact ⟨t₀, hharmonic, T, hT, hδ₁, hδ₂, hcoeff⟩

end SteklovLean.IntrinsicRegularEnd

section AxiomCheck

/-- info: 'SteklovLean.IntrinsicRegularEnd.flat_mode_admissible_iff_multiplicity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.flat_mode_admissible_iff_multiplicity

/-- info: 'SteklovLean.IntrinsicRegularEnd.measure_conformalCylinderCoordinateMeasure_lt_top_of_isCompact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.measure_conformalCylinderCoordinateMeasure_lt_top_of_isCompact

/-- info: 'SteklovLean.IntrinsicRegularEnd.conformalCylinderCoordinateMeasure_mono_of_density_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.conformalCylinderCoordinateMeasure_mono_of_density_le

/-- info: 'SteklovLean.IntrinsicRegularEnd.conformalCylinderCoordinateMeasure_mono_of_density_le_on'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.conformalCylinderCoordinateMeasure_mono_of_density_le_on

/-- info: 'SteklovLean.IntrinsicRegularEnd.isFiniteMeasureOnCompacts_conformalCylinderCoordinateMeasure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.isFiniteMeasureOnCompacts_conformalCylinderCoordinateMeasure

/-- info: 'SteklovLean.IntrinsicRegularEnd.eventually_conformal_lower_of_isBigO_exp_neg_multiplicity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.eventually_conformal_lower_of_isBigO_exp_neg_multiplicity

/-- info: 'SteklovLean.IntrinsicRegularEnd.eventually_conformal_pos_of_isBigO_exp_neg_multiplicity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.eventually_conformal_pos_of_isBigO_exp_neg_multiplicity

/-- info: 'SteklovLean.IntrinsicRegularEnd.eventually_conformal_upper_of_isBigO_exp_neg_multiplicity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.eventually_conformal_upper_of_isBigO_exp_neg_multiplicity

/-- info: 'SteklovLean.IntrinsicRegularEnd.eventually_conformal_bounds_of_isBigO_exp_neg_multiplicity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.eventually_conformal_bounds_of_isBigO_exp_neg_multiplicity

/-- info: 'SteklovLean.IntrinsicRegularEnd.exists_conformalCylinderCoordinateMeasure_mono_model_of_isBigO_exp_neg_multiplicity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.exists_conformalCylinderCoordinateMeasure_mono_model_of_isBigO_exp_neg_multiplicity

/-- info: 'SteklovLean.IntrinsicRegularEnd.conformalCylinderWeightedCoordinateMeasure_mono_of_density_le_on'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.conformalCylinderWeightedCoordinateMeasure_mono_of_density_le_on

/-- info: 'SteklovLean.IntrinsicRegularEnd.exists_conformalCylinderWeightedCoordinateMeasure_mono_model_of_isBigO_exp_neg_multiplicity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.exists_conformalCylinderWeightedCoordinateMeasure_mono_model_of_isBigO_exp_neg_multiplicity

/-- info: 'SteklovLean.IntrinsicRegularEnd.integrable_of_integrable_upper_conformalCylinderWeightedCoordinateMeasure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.integrable_of_integrable_upper_conformalCylinderWeightedCoordinateMeasure

/-- info: 'SteklovLean.IntrinsicRegularEnd.memLp_of_memLp_upper_conformalCylinderWeightedCoordinateMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.memLp_of_memLp_upper_conformalCylinderWeightedCoordinateMeasure

/-- info: 'SteklovLean.IntrinsicRegularEnd.exists_memLp_sandwich_of_isBigO_exp_neg_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.exists_memLp_sandwich_of_isBigO_exp_neg_multiplicity

/-- info: 'SteklovLean.IntrinsicRegularEnd.measure_conformalCylinderWeightedCoordinateMeasure_lt_top_of_isCompact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.measure_conformalCylinderWeightedCoordinateMeasure_lt_top_of_isCompact

/-- info: 'SteklovLean.IntrinsicRegularEnd.isFiniteMeasureOnCompacts_conformalCylinderWeightedCoordinateMeasure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.isFiniteMeasureOnCompacts_conformalCylinderWeightedCoordinateMeasure

/-- info: 'SteklovLean.IntrinsicRegularEnd.conformalCylinderWeightedCoordinateMeasure_model_eq_smul_flat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.conformalCylinderWeightedCoordinateMeasure_model_eq_smul_flat

/-- info: 'SteklovLean.IntrinsicRegularEnd.integrable_sq_multiplicity_model_conformalCylinderWeightedCoordinateMeasure_of_inWeighted'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.integrable_sq_multiplicity_model_conformalCylinderWeightedCoordinateMeasure_of_inWeighted

/-- info: 'SteklovLean.IntrinsicRegularEnd.conformalCylinderWeightedCoordinateMeasure_model_eq_flat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.conformalCylinderWeightedCoordinateMeasure_model_eq_flat

/-- info: 'SteklovLean.IntrinsicRegularEnd.conformalCylinderWeightedCoordinateMeasure_named_model_eq_flat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.conformalCylinderWeightedCoordinateMeasure_named_model_eq_flat

/-- info: 'SteklovLean.IntrinsicRegularEnd.integrable_sq_model_conformalCylinderWeightedCoordinateMeasure_of_inWeighted'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.integrable_sq_model_conformalCylinderWeightedCoordinateMeasure_of_inWeighted

/-- info: 'SteklovLean.IntrinsicRegularEnd.integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.integrable_norm_sq_flatCylinderWeightedMeasure_of_norm_le_exp

/-- info: 'SteklovLean.IntrinsicRegularEnd.exists_integrable_norm_sq_flatCylinderWeightedMeasure_of_eventually_norm_le_exp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.exists_integrable_norm_sq_flatCylinderWeightedMeasure_of_eventually_norm_le_exp

/-- info: 'SteklovLean.IntrinsicRegularEnd.hasWeightedCircleL2_of_integrable_flatCylinderWeighted_norm_sq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.hasWeightedCircleL2_of_integrable_flatCylinderWeighted_norm_sq

/-- info: 'SteklovLean.IntrinsicRegularEnd.integrable_norm_sq_flatCylinderWeightedMeasure_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.integrable_norm_sq_flatCylinderWeightedMeasure_iff

/-- info: 'SteklovLean.IntrinsicRegularEnd.integrable_positiveTailDampedFourierPointwise_flatCylinderWeightedMeasure_shift'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.integrable_positiveTailDampedFourierPointwise_flatCylinderWeightedMeasure_shift

/-- info: 'SteklovLean.IntrinsicRegularEnd.inWeighted_fullCircleTailCoeff_of_integrable_flatCylinderWeighted_norm_sq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.inWeighted_fullCircleTailCoeff_of_integrable_flatCylinderWeighted_norm_sq

/-- info: 'SteklovLean.IntrinsicRegularEnd.twoBranchCylinderRealPartPullbackCircle_coe'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.twoBranchCylinderRealPartPullbackCircle_coe

/-- info: 'SteklovLean.IntrinsicRegularEnd.continuous_twoBranchCylinderRealPartPullbackCircleUncurried_of_continuousOn_punctured'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.continuous_twoBranchCylinderRealPartPullbackCircleUncurried_of_continuousOn_punctured

/-- info: 'SteklovLean.IntrinsicRegularEnd.exists_integrable_twoBranchCylinderRealPartPullbackCircle_of_meromorphicAt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.exists_integrable_twoBranchCylinderRealPartPullbackCircle_of_meromorphicAt

/-- info: 'SteklovLean.IntrinsicRegularEnd.exists_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.exists_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt

/-- info: 'SteklovLean.IntrinsicRegularEnd.exists_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt_paperWindow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.exists_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt_paperWindow

/-- info: 'SteklovLean.IntrinsicRegularEnd.exists_harmonic_and_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt_paperWindow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicRegularEnd.exists_harmonic_and_inWeighted_twoBranchFullCircleTailCoeff_of_meromorphicAt_paperWindow

end AxiomCheck
