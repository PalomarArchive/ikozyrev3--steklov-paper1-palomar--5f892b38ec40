module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CircleFourierL2
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Longitudinal differentiation of actual circle Fourier coefficients

This is the analytic interchange required before a harmonic function on a flat cylinder can be
turned into its one-dimensional Fourier mode equations. It applies Mathlib's dominated
differentiation-under-the-integral theorem to the genuine Haar integral on AddCircle(2*pi).

The hypotheses deliberately state the local domination and pointwise longitudinal differentiability
that the future Sobolev-to-smooth/elliptic step must establish. No cylinder harmonicity, angular
integration by parts, or W22 regularity is claimed here.
open scoped Topology
-/

open Filter MeasureTheory

noncomputable section

namespace SteklovLean.CylinderFourierDifferentiation

open SteklovLean.CircleFourierL2

/-- A Fourier coefficient may be differentiated in the cylinder direction when its integrand has
a locally uniform integrable derivative bound. -/
theorem hasDerivAt_fourierCoeff
    {f ft : ℝ → AddCircle (2 * Real.pi) → ℂ} {t : ℝ} {s : Set ℝ}
    {n : ℤ} {bound : AddCircle (2 * Real.pi) → ℝ}
    (hs : s ∈ nhds t)
    (hmeas : ∀ᶠ x in nhds t,
      AEStronglyMeasurable (fun θ ↦ fourier (-n) θ • f x θ) AddCircle.haarAddCircle)
    (hint : Integrable (fun θ ↦ fourier (-n) θ • f t θ) AddCircle.haarAddCircle)
    (hft_meas : AEStronglyMeasurable (fun θ ↦ fourier (-n) θ • ft t θ)
      AddCircle.haarAddCircle)
    (hbound : ∀ᵐ θ ∂AddCircle.haarAddCircle, ∀ x ∈ s,
      ‖fourier (-n) θ • ft x θ‖ ≤ bound θ)
    (hbound_int : Integrable bound AddCircle.haarAddCircle)
    (hdiff : ∀ᵐ θ ∂AddCircle.haarAddCircle, ∀ x ∈ s,
      HasDerivAt (fun x ↦ fourier (-n) θ • f x θ)
        (fourier (-n) θ • ft x θ) x) :
    HasDerivAt
      (fun x ↦ fourierCoeff (f x) n)
      (fourierCoeff (ft t) n) t := by
  unfold fourierCoeff
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x θ ↦ fourier (-n) θ • f x θ)
    (F' := fun x θ ↦ fourier (-n) θ • ft x θ)
    (μ := AddCircle.haarAddCircle) (x₀ := t) (s := s)
    hs hmeas hint hft_meas hbound hbound_int hdiff).2

/-- A mode-independent local bound for the longitudinal derivative is enough to differentiate
every actual circle Fourier coefficient: the Fourier character has norm one.  This removes an
otherwise artificial dependence of the domination hypothesis on the integer mode, but does not
derive that raw bound from a cylinder PDE, Sobolev regularity, or an end chart. -/
theorem hasDerivAt_fourierCoeff_of_norm_bound
    {f ft : ℝ → AddCircle (2 * Real.pi) → ℂ} {t : ℝ} {s : Set ℝ}
    {n : ℤ} {bound : AddCircle (2 * Real.pi) → ℝ}
    (hs : s ∈ nhds t)
    (hmeas : ∀ᶠ x in nhds t,
      AEStronglyMeasurable (fun θ ↦ fourier (-n) θ • f x θ) AddCircle.haarAddCircle)
    (hint : Integrable (fun θ ↦ fourier (-n) θ • f t θ) AddCircle.haarAddCircle)
    (hft_meas : AEStronglyMeasurable (fun θ ↦ fourier (-n) θ • ft t θ)
      AddCircle.haarAddCircle)
    (hbound : ∀ᵐ θ ∂AddCircle.haarAddCircle, ∀ x ∈ s,
      ‖ft x θ‖ ≤ bound θ)
    (hbound_int : Integrable bound AddCircle.haarAddCircle)
    (hdiff : ∀ᵐ θ ∂AddCircle.haarAddCircle, ∀ x ∈ s,
      HasDerivAt (fun x ↦ fourier (-n) θ • f x θ)
        (fourier (-n) θ • ft x θ) x) :
    HasDerivAt
      (fun x ↦ fourierCoeff (f x) n)
      (fourierCoeff (ft t) n) t := by
  apply hasDerivAt_fourierCoeff hs hmeas hint hft_meas _ hbound_int hdiff
  filter_upwards [hbound] with θ hθ x hx
  calc
    ‖fourier (-n) θ • ft x θ‖ = ‖fourier (-n) θ‖ * ‖ft x θ‖ := norm_smul _ _
    _ = ‖ft x θ‖ := by rw [fourier_apply, Circle.norm_coe, one_mul]
    _ ≤ bound θ := hθ x hx

/-- Joint continuity of a longitudinal derivative gives the local integrable norm majorant
needed for differentiation of every circle Fourier coefficient.  Compactness is used only on a
unit cylinder strip and on the actual compact circle; this does not obtain continuity from a
weak Sobolev hypothesis or from harmonicity. -/
theorem exists_local_integrable_norm_bound_of_continuous
    {ft : ℝ → AddCircle (2 * Real.pi) → ℂ}
    (hft : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ft p.1 p.2)) (t : ℝ) :
    ∃ (s : Set ℝ) (bound : AddCircle (2 * Real.pi) → ℝ),
      s ∈ nhds t ∧ Integrable bound AddCircle.haarAddCircle ∧
        ∀ θ x, x ∈ s → ‖ft x θ‖ ≤ bound θ := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hft.norm.continuousOn
  refine ⟨Set.Icc (t - 1) (t + 1), fun _ ↦ max C 0, ?_, integrable_const _, ?_⟩
  · exact Icc_mem_nhds (by linarith) (by linarith)
  · intro θ x hx
    have hnorm : ‖ft x θ‖ ≤ C := by
      simpa only [Prod.fst, Prod.snd, norm_norm] using hC (x, θ) ⟨hx, Set.mem_univ θ⟩
    exact hnorm.trans (le_max_left _ _)

/-- The dominated Fourier differentiation step needs no auxiliary measurable, integrable, or
mode-dependent bound witnesses when the cylinder function and its longitudinal derivative are
jointly continuous.  The pointwise derivative identity remains explicit: this theorem is not an
elliptic regularity result and does not infer continuity from `W^{2,2}` or from harmonicity. -/
theorem hasDerivAt_fourierCoeff_of_joint_continuous
    {f ft : ℝ → AddCircle (2 * Real.pi) → ℂ} {t : ℝ} {n : ℤ}
    (hf : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ f p.1 p.2))
    (hft : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ft p.1 p.2))
    (hdiff : ∀ θ x, HasDerivAt (fun y ↦ fourier (-n) θ • f y θ)
      (fourier (-n) θ • ft x θ) x) :
    HasDerivAt (fun x ↦ fourierCoeff (f x) n) (fourierCoeff (ft t) n) t := by
  have hchar : Continuous (fourier (-n) : AddCircle (2 * Real.pi) → ℂ) :=
    (fourier (-n)).continuous
  have hslice : ∀ x, Continuous (fun θ ↦ f x θ) := fun x ↦
    hf.comp (Continuous.prodMk_right x)
  have htslice : Continuous (fun θ ↦ ft t θ) :=
    hft.comp (Continuous.prodMk_right t)
  have hmeas : ∀ᶠ x in nhds t,
      AEStronglyMeasurable (fun θ ↦ fourier (-n) θ • f x θ) AddCircle.haarAddCircle := by
    filter_upwards with x
    exact (hchar.smul (hslice x)).aestronglyMeasurable
  have hint : Integrable (fun θ ↦ fourier (-n) θ • f t θ) AddCircle.haarAddCircle := by
    have hcont : Continuous (fun θ ↦ fourier (-n) θ • f t θ) := hchar.smul (hslice t)
    simpa only [MeasureTheory.IntegrableOn, Measure.restrict_univ] using
      hcont.continuousOn.integrableOn_compact (μ := AddCircle.haarAddCircle) isCompact_univ
  have hft_meas : AEStronglyMeasurable (fun θ ↦ fourier (-n) θ • ft t θ)
      AddCircle.haarAddCircle :=
    (hchar.smul htslice).aestronglyMeasurable
  obtain ⟨s, bound, hs, hbound_int, hbound⟩ :=
    exists_local_integrable_norm_bound_of_continuous hft t
  apply hasDerivAt_fourierCoeff_of_norm_bound hs hmeas hint hft_meas _ hbound_int _
  · filter_upwards with θ
    intro x hx
    exact hbound θ x hx
  · filter_upwards with θ
    intro x hx
    exact hdiff θ x

/-- Two successive jointly continuous longitudinal derivatives supply both coefficient
derivatives needed by the flat Fourier-mode ODE.  This is only dominated differentiation under
the displayed pointwise identities; it does not obtain those identities or joint continuity from
a weak Sobolev representative, harmonicity, or a regular end. -/
theorem hasDerivAt_fourierCoeff_twice_of_joint_continuous
    {f ft ftt : ℝ → AddCircle (2 * Real.pi) → ℂ} {t : ℝ} {n : ℤ}
    (hf : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ f p.1 p.2))
    (hft : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ft p.1 p.2))
    (hftt : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ftt p.1 p.2))
    (hdf : ∀ θ x, HasDerivAt (fun y ↦ fourier (-n) θ • f y θ)
      (fourier (-n) θ • ft x θ) x)
    (hdft : ∀ θ x, HasDerivAt (fun y ↦ fourier (-n) θ • ft y θ)
      (fourier (-n) θ • ftt x θ) x) :
    HasDerivAt (fun x ↦ fourierCoeff (f x) n) (fourierCoeff (ft t) n) t ∧
      HasDerivAt (fun x ↦ fourierCoeff (ft x) n) (fourierCoeff (ftt t) n) t :=
  ⟨hasDerivAt_fourierCoeff_of_joint_continuous hf hft hdf,
    hasDerivAt_fourierCoeff_of_joint_continuous hft hftt hdft⟩

end SteklovLean.CylinderFourierDifferentiation

section AxiomCheck

/-- info: 'SteklovLean.CylinderFourierDifferentiation.hasDerivAt_fourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierDifferentiation.hasDerivAt_fourierCoeff

/-- info: 'SteklovLean.CylinderFourierDifferentiation.hasDerivAt_fourierCoeff_of_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierDifferentiation.hasDerivAt_fourierCoeff_of_norm_bound

/-- info: 'SteklovLean.CylinderFourierDifferentiation.exists_local_integrable_norm_bound_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierDifferentiation.exists_local_integrable_norm_bound_of_continuous

/-- info: 'SteklovLean.CylinderFourierDifferentiation.hasDerivAt_fourierCoeff_of_joint_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierDifferentiation.hasDerivAt_fourierCoeff_of_joint_continuous

/-- info: 'SteklovLean.CylinderFourierDifferentiation.hasDerivAt_fourierCoeff_twice_of_joint_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderFourierDifferentiation.hasDerivAt_fourierCoeff_twice_of_joint_continuous

end AxiomCheck
