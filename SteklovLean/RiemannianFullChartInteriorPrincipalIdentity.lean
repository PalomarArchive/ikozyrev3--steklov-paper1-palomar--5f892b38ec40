module

public import SteklovLean.RiemannianFullChartInteriorCoefficientFreezing
public import SteklovLean.RiemannianCompatibleWeakFlux
public import SteklovLean.FullChartAffineCoreJet

@[expose] public section

/-!
# Intrinsic localized principal identity

For an actual intrinsic compatible weak representative, contraction of the
localized raw second derivatives with the genuine Riemannian flux matrix is
the cutoff times the original flux divergence plus an explicit lower-order
commutator.  Weak-derivative uniqueness identifies the stored atlas readings
with the canonical target-chart readings; no immersion or model metric is
used.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianFullChartInteriorPrincipalIdentity

open GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas WeakDeriv
open RiemannianFullChartCoherentWeakJet
open RiemannianCompatibleInteriorCanonicalReadings
open RiemannianChartFlux RiemannianChartArea

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (delta : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho delta hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion
  (Raw I μ b C rho delta hE)

/-- All terms of order at most one created when the intrinsic flux matrix
contracts the second derivatives of `ψ u`. -/
def cutoffCommutator (u : Raw I μ b C rho delta hE) (z : E) : ℝ :=
  let f := (InvariantWeakW22T.raw I μ b u.1).fn
    ((extChartAt I (C.centres n)).symm z)
  let g := RiemannianCompatibleInteriorCanonicalReadings.first
    I μ b rho delta hE C (C.centres n) u
  (∑ i, ∑ j,
      RiemannianChartFlux.fluxCoeff I b (C.centres n) i j
          ((extChartAt I (C.centres n)).symm z) *
        (g j z * fderiv ℝ ψ z (b i) + g i z * fderiv ℝ ψ z (b j) +
          f * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b j)) z (b i))) -
    ψ z * ∑ i, ∑ j,
      g j z * fderiv ℝ
        ((RiemannianChartFlux.fluxCoeff I b (C.centres n) i j) ∘
          (extChartAt I (C.centres n)).symm) z (b i)

/-- On the open target chart, uniqueness of weak first and second
derivatives identifies the stored source-atlas readings with the canonical
intrinsic target-chart readings. -/
theorem stored_eq_canonical_ae
    (hrhoM : Measurable rho) (hpos' : ∀ p, 0 < rho p)
    (u : Raw I μ b C rho delta hE) :
    ∀ᵐ z ∂μ, z ∈ ClosableManifold.chartU I (C.centres n) →
      ∀ i j : Fin 2,
        gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z =
            RiemannianCompatibleInteriorCanonicalReadings.first
              I μ b rho delta hE C (C.centres n) u i z ∧
          rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z =
            RiemannianCompatibleInteriorCanonicalReadings.second
              I μ b rho delta hE C (C.centres n) u i j z := by
  have H : ∀ᵐ z ∂μ, ∀ i j : Fin 2,
      z ∈ ClosableManifold.chartU I (C.centres n) →
        gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z =
            RiemannianCompatibleInteriorCanonicalReadings.first
              I μ b rho delta hE C (C.centres n) u i z ∧
          rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z =
            RiemannianCompatibleInteriorCanonicalReadings.second
              I μ b rho delta hE C (C.centres n) u i j z := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have hraw := (InvariantWeakW22T.data I μ b u.1).weak_reading n i j
    rw [C.testDomain_fullAtlas I n] at hraw
    have hcanonical :=
      RiemannianCompatibleInteriorTargetWeak.weak_second_on_chart
        I μ b rho delta hE C (C.centres n) u hrhoM hpos' i j
    obtain ⟨hfirst, hsecond⟩ :=
      hraw.unique_on (ClosableManifold.isOpen_chartU I (C.centres n)) hcanonical
    filter_upwards [hfirst, hsecond] with z hf hs zU
    exact ⟨hf zU, hs zU⟩
  filter_upwards [H] with z hz zU
  exact fun i j ↦ hz i j zU

/-- The localized variable principal contraction is cutoff times the
unlocalized intrinsic flux divergence plus the explicit lower-order
commutator. -/
theorem principal_eq_cutoff_fluxDerivative_add_commutator
    (u : Raw I μ b C rho delta hE) :
    let v := RiemannianFullChartCoherentWeakJet.coherentJet
      I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
        (u : X I μ b C rho delta hE)
    ∀ᵐ z ∂μ, z ∈ K → z ∈ ClosableManifold.chartU I (C.centres n) →
      (∑ i, ∑ j,
        RiemannianChartFlux.fluxCoeff I b (C.centres n) i j
            ((extChartAt I (C.centres n)).symm z) * v.2.2 j i z) =
        ψ z * (∑ i, RiemannianCompatibleWeakFlux.fluxDerivative
          I μ b rho delta hE C (C.centres n) u i z) +
          cutoffCommutator I μ b C rho delta hE n ψ u z := by
  let v := RiemannianFullChartCoherentWeakJet.coherentJet
    I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
      (u : X I μ b C rho delta hE)
  have hj := RiemannianFullChartCoherentWeakJet.coherentJet_coe_ae
    I μ b C rho delta hE hrho hpos n hK hKT ψ hψ u
  have hc := stored_eq_canonical_ae
    I μ b C rho delta hE n hrho.measurable hpos u
  filter_upwards [hj, hc] with z hz hc zK zU
  have hs (i j : Fin 2) :
      v.2.2 i j z =
        ψ z * RiemannianCompatibleInteriorCanonicalReadings.second
          I μ b rho delta hE C (C.centres n) u i j z +
        RiemannianCompatibleInteriorCanonicalReadings.first
          I μ b rho delta hE C (C.centres n) u i z * fderiv ℝ ψ z (b j) +
        RiemannianCompatibleInteriorCanonicalReadings.first
          I μ b rho delta hE C (C.centres n) u j z * fderiv ℝ ψ z (b i) +
        (InvariantWeakW22T.raw I μ b u.1).fn
            ((extChartAt I (C.centres n)).symm z) *
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) z (b j) := by
    rw [(hz.2.2 i j), indicator_of_mem zK,
      (hc zU i j).1, (hc zU j i).1, (hc zU i j).2]
  simp only [Fin.sum_univ_two]
  rw [hs 0 0, hs 1 0, hs 0 1, hs 1 1]
  simp only [RiemannianCompatibleWeakFlux.fluxDerivative,
    cutoffCommutator, Fin.sum_univ_two]
  ring

/-- The divergence in the localized identity is exactly the Riemannian area
density times the intrinsic weak Hessian trace. -/
theorem principal_eq_cutoff_area_trace_add_commutator
    (u : Raw I μ b C rho delta hE) :
    let v := RiemannianFullChartCoherentWeakJet.coherentJet
      I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
        (u : X I μ b C rho delta hE)
    ∀ᵐ z ∂μ, z ∈ K → z ∈ ClosableManifold.chartU I (C.centres n) →
      (∑ i, ∑ j,
        RiemannianChartFlux.fluxCoeff I b (C.centres n) i j
            ((extChartAt I (C.centres n)).symm z) * v.2.2 j i z) =
        ψ z * RiemannianChartArea.area I b (C.centres n)
            ((extChartAt I (C.centres n)).symm z) *
          IntrinsicHessianTrace.weakIntrinsicHessianTrace I (C.fullAtlas I)
            (InvariantWeakW22T.raw I μ b u.1)
              ((extChartAt I (C.centres n)).symm z) +
          cutoffCommutator I μ b C rho delta hE n ψ u z := by
  have H := principal_eq_cutoff_fluxDerivative_add_commutator
    I μ b C rho delta hE hrho hpos n hK hKT ψ hψ u
  filter_upwards [H] with z hz zK zU
  rw [hz zK zU,
    RiemannianCompatibleWeakFlux.sum_fluxDerivative_eq_area_trace
      I μ b rho delta hE C (C.centres n) u zU]
  ring

/-- For an actual intrinsic compatible representative, every standard-plane
second slot is the corresponding coherent localized Hessian coefficient in
the inverse linear coordinates. -/
theorem standard_second_coe_ae_ofRaw
    (u : Raw I μ b C rho delta hE) (i j : Fin 2) :
    ((RiemannianFullChartInteriorH2Estimate.second
        I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j
          (u : X I μ b C rho delta hE) :
        Lp ℝ 2 (volume : Measure
          RiemannianFullChartInteriorH2Estimate.Plane)) :
        RiemannianFullChartInteriorH2Estimate.Plane → ℝ) =ᵐ[volume]
      (RiemannianFullChartCoherentWeakJet.coherentJet
        I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
          (u : X I μ b C rho delta hE)).2.2 i j ∘
        (RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b).symm := by
  have H := RiemannianFullChartAffineWeakJet.transportedJet_second_coe_ae
    I μ b C rho delta hE hrho hpos n hK hKT ψ hψ volume
      (RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b) 0
      (u : X I μ b C rho delta hE) i j
  have H' :
      ((RiemannianFullChartInteriorH2Estimate.second
          I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j
            (u : X I μ b C rho delta hE) :
          Lp ℝ 2 (volume : Measure
            RiemannianFullChartInteriorH2Estimate.Plane)) :
          RiemannianFullChartInteriorH2Estimate.Plane → ℝ) =ᵐ[volume]
        (RiemannianFullChartCoherentWeakJet.coherentJet
          I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
            (u : X I μ b C rho delta hE)).2.2 i j ∘
          (AffineHaarWeakTransport.affine
            (RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b) 0).symm := by
    simpa [RiemannianFullChartInteriorH2Estimate.second,
      RiemannianFullChartInteriorH2Estimate.standardJet,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using H
  filter_upwards [H'] with y hy
  simpa [Function.comp_apply,
    AffineHaarWeakTransport.affine_symm_apply] using hy

/-- Contracting all standard-plane second slots with the pulled-back
intrinsic flux matrix gives the localized geometric principal contraction in
the inverse linear coordinates.  Flux symmetry reconciles the two ordered
second-slot conventions. -/
theorem standard_principal_coe_ae_ofRaw
    (z : E) (u : Raw I μ b C rho delta hE) :
    ∀ᵐ y ∂(volume : Measure
        RiemannianFullChartInteriorH2Estimate.Plane),
      (∑ i, ∑ j,
        RiemannianFullChartInteriorCoefficientFreezing.standardFluxCoeff
            I b C n (K := K) z i j y *
          RiemannianFullChartInteriorH2Estimate.second
            I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j
              (u : X I μ b C rho delta hE) y) =
      K.indicator (fun w ↦ ∑ i, ∑ j,
        RiemannianChartFlux.fluxCoeff I b (C.centres n) i j
            ((extChartAt I (C.centres n)).symm w) *
          (RiemannianFullChartCoherentWeakJet.coherentJet
            I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
              (u : X I μ b C rho delta hE)).2.2 j i w)
        ((RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b).symm y) := by
  classical
  have hs : ∀ᵐ y ∂(volume : Measure
      RiemannianFullChartInteriorH2Estimate.Plane), ∀ i j : Fin 2,
      RiemannianFullChartInteriorH2Estimate.second
          I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j
            (u : X I μ b C rho delta hE) y =
        (RiemannianFullChartCoherentWeakJet.coherentJet
          I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
            (u : X I μ b C rho delta hE)).2.2 i j
          ((RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b).symm y) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact standard_second_coe_ae_ofRaw I μ b C rho delta hE hrho hpos
      n hK hKT ψ hψ u i j
  have hzero : ∀ᵐ y ∂(volume : Measure
      RiemannianFullChartInteriorH2Estimate.Plane),
      y ∉ AffineHaarWeakTransport.affine
          (RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b) 0 '' K →
        ∀ i j, RiemannianFullChartInteriorH2Estimate.second
          I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j
            (u : X I μ b C rho delta hE) y = 0 := by
    have H := RiemannianFullChartAffineWeakJet.transportedJet_zero_ae_outside
      I μ b C rho hE hrho hpos n hK hKT ψ hψ volume
        (RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b) 0
        (u : X I μ b C rho delta hE)
    filter_upwards [H] with y hy
    intro hyK i j
    have h := (hy hyK).2.2 i j
    simpa [RiemannianFullChartInteriorH2Estimate.second,
      RiemannianFullChartInteriorH2Estimate.standardJet,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using h
  filter_upwards [hs, hzero] with y hsy hzy
  let w :=
    (RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b).symm y
  by_cases hw : w ∈ K
  · have hyK : y ∈
        RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b '' K := by
      exact ⟨w, hw,
        (RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b).apply_symm_apply y⟩
    rw [indicator_of_mem hw]
    calc
      (∑ i, ∑ j,
          RiemannianFullChartInteriorCoefficientFreezing.standardFluxCoeff
              I b C n (K := K) z i j y *
            RiemannianFullChartInteriorH2Estimate.second
              I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j
                (u : X I μ b C rho delta hE) y) =
          ∑ i, ∑ j,
            RiemannianFullChartInteriorCoefficientFreezing.standardFluxCoeff
                I b C n (K := K) z i j y *
              (RiemannianFullChartCoherentWeakJet.coherentJet
                I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
                  (u : X I μ b C rho delta hE)).2.2 i j w := by
            simp_rw [hsy]
            rfl
      _ = ∑ i, ∑ j,
            RiemannianFullChartInteriorCoefficientFreezing.standardFluxCoeff
                I b C n (K := K) z i j y *
              (RiemannianFullChartCoherentWeakJet.coherentJet
                I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
                  (u : X I μ b C rho delta hE)).2.2 j i w :=
          (RiemannianFullChartInteriorCoefficientFreezing.sum_standardFluxCoeff_mul_transpose
            I b C n (K := K) z y
              (fun i j ↦ (RiemannianFullChartCoherentWeakJet.coherentJet
                I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
                  (u : X I μ b C rho delta hE)).2.2 i j w)).symm
      _ = ∑ i, ∑ j,
            RiemannianChartFlux.fluxCoeff I b (C.centres n) i j
                ((extChartAt I (C.centres n)).symm w) *
              (RiemannianFullChartCoherentWeakJet.coherentJet
                I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
                  (u : X I μ b C rho delta hE)).2.2 j i w := by
          simp only [RiemannianFullChartInteriorCoefficientFreezing.standardFluxCoeff,
            Set.piecewise_eq_of_mem _ _ _ hyK]
          simp [w]
  · have hyK : y ∉
        RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b '' K := by
      rintro ⟨q, hq, rfl⟩
      exact hw (by simpa [w])
    have hyA : y ∉ AffineHaarWeakTransport.affine
        (RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b) 0 '' K := by
      simpa [AffineHaarWeakTransport.affine_apply] using hyK
    have hzsecond := hzy hyA
    rw [indicator_of_notMem hw]
    simp_rw [hzsecond]
    simp

/-- On the standard plane, the genuine variable-coefficient principal
contraction of a raw intrinsic representative is exactly the zero extension
of cutoff times the Riemannian Hessian trace plus the explicit commutator. -/
theorem standard_principal_eq_cutoff_area_trace_add_commutator_ae_ofRaw
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (u : Raw I μ b C rho delta hE) :
    ∀ᵐ y ∂(volume : Measure
        RiemannianFullChartInteriorH2Estimate.Plane),
      (∑ i, ∑ j,
        RiemannianFullChartInteriorCoefficientFreezing.standardFluxCoeff
            I b C n (K := K) z i j y *
          RiemannianFullChartInteriorH2Estimate.second
            I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j
              (u : X I μ b C rho delta hE) y) =
      K.indicator (fun w ↦
        ψ w * RiemannianChartArea.area I b (C.centres n)
            ((extChartAt I (C.centres n)).symm w) *
          IntrinsicHessianTrace.weakIntrinsicHessianTrace I (C.fullAtlas I)
            (InvariantWeakW22T.raw I μ b u.1)
              ((extChartAt I (C.centres n)).symm w) +
        cutoffCommutator I μ b C rho delta hE n ψ u w)
        ((RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b).symm y) := by
  let T := RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b
  have hp := standard_principal_coe_ae_ofRaw
    I μ b C rho delta hE hrho hpos n hK hKT ψ hψ z u
  have hg := principal_eq_cutoff_area_trace_add_commutator
    I μ b C rho delta hE hrho hpos n hK hKT ψ hψ u
  have hgK : ∀ᵐ w ∂μ, w ∈ K →
      (∑ i, ∑ j,
        RiemannianChartFlux.fluxCoeff I b (C.centres n) i j
            ((extChartAt I (C.centres n)).symm w) *
          (RiemannianFullChartCoherentWeakJet.coherentJet
            I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
              (u : X I μ b C rho delta hE)).2.2 j i w) =
        ψ w * RiemannianChartArea.area I b (C.centres n)
            ((extChartAt I (C.centres n)).symm w) *
          IntrinsicHessianTrace.weakIntrinsicHessianTrace I (C.fullAtlas I)
            (InvariantWeakW22T.raw I μ b u.1)
              ((extChartAt I (C.centres n)).symm w) +
          cutoffCommutator I μ b C rho delta hE n ψ u w := by
    filter_upwards [hg] with w hw wK
    exact hw wK (hKU wK)
  have hgT := FullChartAffineCoreJet.ae_inverse
    μ (volume : Measure RiemannianFullChartInteriorH2Estimate.Plane) T 0 hgK
  filter_upwards [hp, hgT] with y hpy hgy
  let w := T.symm y
  rw [hpy]
  by_cases hw : w ∈ K
  · rw [indicator_of_mem hw, indicator_of_mem hw]
    have hw' : (AffineHaarWeakTransport.affine T 0).symm y ∈ K := by
      simpa [w, AffineHaarWeakTransport.affine_symm_apply] using hw
    simpa [w, AffineHaarWeakTransport.affine_symm_apply] using hgy hw'
  · rw [indicator_of_notMem hw, indicator_of_notMem hw]

end SteklovLean.RiemannianFullChartInteriorPrincipalIdentity

section AxiomCheck

/-- info: 'SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.stored_eq_canonical_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.stored_eq_canonical_ae

/-- info: 'SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.principal_eq_cutoff_fluxDerivative_add_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.principal_eq_cutoff_fluxDerivative_add_commutator

/-- info: 'SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.principal_eq_cutoff_area_trace_add_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.principal_eq_cutoff_area_trace_add_commutator

/-- info: 'SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.standard_second_coe_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.standard_second_coe_ae_ofRaw

/-- info: 'SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.standard_principal_coe_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.standard_principal_coe_ae_ofRaw

/-- info: 'SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.standard_principal_eq_cutoff_area_trace_add_commutator_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorPrincipalIdentity.standard_principal_eq_cutoff_area_trace_add_commutator_ae_ofRaw

end AxiomCheck
