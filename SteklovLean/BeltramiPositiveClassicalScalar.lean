module

public import SteklovLean.BeltramiH2PrimitiveH3
public import SteklovLean.ComplexSobolevC1Representative
public import SteklovLean.TemperedLocalWeakScalar
public import SteklovLean.SmoothRepresentativeWeakGradient

@[expose] public section

/-! True C1 scalar derivative is the SAME positive continuous Beltrami field. -/
noncomputable section
open MeasureTheory Filter Set TemperedDistribution
open scoped SchwartzMap ContDiff Topology BoundedContinuousFunction
namespace SteklovLean.BeltramiPositiveClassicalScalar
open BeltramiL2Resolvent BeltramiTemperedPrimitive BeltramiDistributionCompatibility

theorem ae_of_distribution (h : PlaneL2) (g : ℂ →ᵇ ℂ)
    (hg : ∀ φ : 𝓢(ℂ,ℂ), (Lp.toTemperedDistribution h) φ = ∫ z : ℂ, φ z * g z) :
    (h : ℂ → ℂ) =ᵐ[volume] (g : ℂ → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp h).locallyIntegrable one_le_two) g.continuous.locallyIntegrable
  intro η hη hηc
  let φ : 𝓢(ℂ,ℂ) :=
    (hηc.comp_left (g := fun r : ℝ ↦ (r:ℂ)) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hη)
  have H := hg φ
  rw [Lp.toTemperedDistribution_apply] at H
  change (∫ z : ℂ, (η z : ℂ) • h z) = ∫ z : ℂ, (η z : ℂ) • g z at H
  simpa only [Complex.coe_smul] using H

/-- Construct C1 scalar from SAME localized primitive, then identify its TRUE
classical x derivative pointwise with the actual continuous positive field. -/
theorem exists_positive_scalar (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume)
    (g : ℂ →ᵇ ℂ)
    (hg : ∀ φ : 𝓢(ℂ,ℂ), (Lp.toTemperedDistribution (xField h)) φ = ∫ z : ℂ, φ z * g z)
    (hpos : ∀ z : ℂ, 0 < 1+(g z).re)
    (χ : 𝓢(ℂ,ℂ)) (hc : HasCompactSupport (χ : ℂ → ℂ))
    {U : Set ℂ} (hU : IsOpen U) (hχ : ∀ z ∈ U, χ z=1) :
    ∃ (w : PlaneL2) (u : ℂ → ℝ),
      smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h) = Lp.toTemperedDistribution w ∧
      ContDiff ℝ 1 u ∧ (fun z : ℂ ↦ z.re+(w z).re) =ᵐ[volume] u ∧
      (∀ z ∈ U, fderiv ℝ u z (1:ℂ)=1+(g z).re) ∧
      (∀ z ∈ U, 0 < fderiv ℝ u z (1:ℂ)) ∧ (∀ z ∈ U, fderiv ℝ u z ≠ 0) := by
  obtain ⟨w,hw⟩ := BeltramiLocalH1Potential.localized_L2 h χ
  have hs : MemSobolev 3 2 (Lp.toTemperedDistribution w) := by
    rw [←hw]
    exact BeltramiH2PrimitiveH3.localized_H3 h hh χ hc
  obtain ⟨v,hv,haev⟩ := ComplexSobolevC1Representative.exists_contDiff_ae w hs
  let u : ℂ → ℝ := fun z ↦ z.re+(v z).re
  have hu : ContDiff ℝ 1 u := Complex.reCLM.contDiff.add (Complex.reCLM.contDiff.comp hv)
  have hae : (fun z : ℂ ↦ z.re+(w z).re) =ᵐ[volume] u := by
    filter_upwards [haev] with z hz
    change z.re+(w z).re = z.re+(v z).re
    rw [hz]
  have hweak := (TemperedLocalWeakScalar.potential_real_weak h χ w U hχ hw).1
  have hder := SmoothRepresentativeWeakGradient.identify hU hu.contDiffOn hweak (ae_restrict_of_ae hae)
  have hfield : (BeltramiWeakMetricFlux.realField h 0) =ᵐ[volume] (fun z ↦ 1+(g z).re) := by
    filter_upwards [ae_of_distribution (xField h) g hg] with z hz
    change (1+xField h z).re = 1+(g z).re
    rw [hz]
    simp
  have hdu : (fun z : ℂ ↦ fderiv ℝ u z (1:ℂ)) =ᵐ[volume.restrict U] (fun z ↦ 1+(g z).re) :=
    hder.symm.trans (ae_restrict_of_ae hfield)
  have hdc : ContinuousOn (fun z : ℂ ↦ fderiv ℝ u z (1:ℂ)) U :=
    (hu.contDiffOn.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
  have hgc : ContinuousOn (fun z : ℂ ↦ 1+(g z).re) U :=
    (continuous_const.add (Complex.continuous_re.comp g.continuous)).continuousOn
  have hpoint := Measure.eqOn_open_of_ae_eq hdu hU hdc hgc
  have hp : ∀ z ∈ U, 0 < fderiv ℝ u z (1:ℂ) := fun z hz ↦ lt_of_lt_of_eq (hpos z) (hpoint hz).symm
  refine ⟨w,u,hw,hu,hae,(fun z hz ↦ hpoint hz),hp,?_⟩
  intro z hz he
  have h := hp z hz
  rw [he,zero_apply] at h
  exact (lt_irrefl 0) h
end SteklovLean.BeltramiPositiveClassicalScalar
/-- info: 'SteklovLean.BeltramiPositiveClassicalScalar.ae_of_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiPositiveClassicalScalar.ae_of_distribution
/-- info: 'SteklovLean.BeltramiPositiveClassicalScalar.exists_positive_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiPositiveClassicalScalar.exists_positive_scalar
