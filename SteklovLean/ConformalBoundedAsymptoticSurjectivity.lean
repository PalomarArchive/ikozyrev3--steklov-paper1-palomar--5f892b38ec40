module

public import SteklovLean.ConformalHarmonicBoundaryPairing
public import SteklovLean.ConformalPhysicalGram
public import SteklovLean.ConformalHarmonicSelectionParametrization

@[expose] public section

/-!
# Asymptotic data of bounded lifts and surjectivity of q

The mixed Green pairing identifies the regular coefficient vector of the
bounded Dirichlet lift with `-(2π)⁻¹ Ψᵀ f`.  Since the physical transpose is
onto, bounded lifts supply every regular vector; adding corrected modes then
proves that the full asymptotic-data map has range all of `𝒜`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalBoundedAsymptoticSurjectivity

open ConformalArticleAsymptoticExtraction
open ConformalBoundedDirichletOperator
open ConformalGlobalAdmissibleSpace
open ConformalHarmonicBoundaryPairing
open ConformalHarmonicSelectionParametrization
open ConformalPhysicalConormalDecomposition
open ConformalPhysicalGram
open ConformalPhysicalInteractionMap
open ConformalSmoothBoundaryData
open ConformalSmoothBoundaryL2
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- Compactness of the physical boundary, extracted from the stored compact core. -/
theorem boundaryCompact {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) : IsCompact ((𝓡∂ 2).boundary M) :=
  G.standing.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
    G.standing.boundary_subset_core

/-- The geometrically constructed bounded Dirichlet lift, regarded as an
element of the article's full admissible harmonic space. -/
def referenceHarmonicLift
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M) :
    smoothBoundaryData (M := M) →ₗ[ℝ] HarmonicSpace order G :=
  referenceLift order p R G.standing G.chart_smooth G.chart_inverse_smooth
    G.metric G.factor G.conformal G.factor_smooth hcomponent G.factor_pos

theorem principalCoefficient_referenceHarmonicLift_eq_zero
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (f : smoothBoundaryData (M := M)) :
    principalCoefficientMap order G
      (referenceHarmonicLift order G hcomponent f) = 0 := by
  have h := coefficients_reference order p R G.standing G.chart_smooth
    G.chart_inverse_smooth G.metric G.factor G.conformal G.factor_smooth
    hcomponent G.factor_pos f
  change (coefficientLinearEquiv J order).symm
      (principalCoefficientMap order G
        (referenceHarmonicLift order G hcomponent f)) = 0 at h
  apply (coefficientLinearEquiv J order).symm.injective
  simpa only [map_zero] using h

/-- The actual bounded-extension formula from the article:
`d(u_f^0) = -(2π)⁻¹ Ψᵀ f`, in the Euclidean coefficient presentation. -/
theorem regularCoefficient_referenceHarmonicLift
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G)
    (f : smoothBoundaryData (M := M)) :
    (coefficientLinearEquiv J order).symm
        (regularCoefficientMap order G
          (referenceHarmonicLift order G hcomponent f)) =
      (-(2 * Real.pi)⁻¹) •
        ConformalKreinClassification.coreTranspose
          (toL2 (metricAtOne G.metric) (boundaryCompact G))
          (psi G.metric (boundaryCompact G) D) f := by
  classical
  let a := referenceHarmonicLift order G hcomponent f
  let hb := boundaryCompact G
  let T := ConformalKreinClassification.coreTranspose
    (toL2 (metricAtOne G.metric) hb) (psi G.metric hb D)
  have haPrincipal : principalCoefficientMap order G a = 0 :=
    principalCoefficient_referenceHarmonicLift_eq_zero order G hcomponent f
  ext i
  let mode : KernelSpace order G := D.modes (coefficientUnit J order i)
  have homega := omega_eq_boundaryPairing order G horder a mode
  have htrace := trace_reference order p R G.standing G.chart_smooth
    G.chart_inverse_smooth G.metric G.factor G.conformal G.factor_smooth
    hcomponent G.factor_pos f
  have hboundary :
      (∫ q, ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ Model2) G.metric mode.1 q * a.1 q
        ∂ConformalBoundaryMeasure.measure (metricAtOne G.metric) hb) = T f i := by
    rw [ConformalPhysicalGram.transpose_coordinate]
    apply integral_congr_ae
    filter_upwards [ConformalBoundaryMeasure.ae_mem_boundary
      (metricAtOne G.metric) hb] with q hq
    have haq : a.1 q = f.1 ⟨q, hq⟩ := by
      exact congrArg (fun h : smoothBoundaryData (M := M) ↦ h.1 ⟨q, hq⟩) htrace
    have hzf : zeroExtension f.1 q = f.1 ⟨q, hq⟩ :=
      zeroExtension_at_boundary f.1 ⟨q, hq⟩
    have hzn : zeroExtension
        (normalModes G.metric D (coefficientUnit J order i)).1 q =
          (normalModes G.metric D (coefficientUnit J order i)).1 ⟨q, hq⟩ :=
      zeroExtension_at_boundary
        (normalModes G.metric D (coefficientUnit J order i)).1 ⟨q, hq⟩
    rw [hzf, hzn]
    change ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
        (ContinuousLinearEquiv.refl ℝ Model2) G.metric
          (D.raw (coefficientUnit J order i)) q * a.1 q =
      f.1 ⟨q, hq⟩ *
        ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ Model2) G.metric
            (D.raw (coefficientUnit J order i)) q
    rw [haq]
    ring
  have hpairZero : ConformalVariableOrderAsymptoticData.pairing J order
      (0 : Coefficients J order)
      (interactionMap order G D (coefficientUnit J order i)) = 0 := by
    simp [ConformalVariableOrderAsymptoticData.pairing]
  have hcoord :
      -(2 * Real.pi * regularCoefficientMap order G a i.1 i.2) = T f i := by
    change omega J order (asymptoticDataMap order G a)
      (asymptoticDataMap order G
        (kernelToHarmonic order G
          (correctedModeMap order G D (coefficientUnit J order i)))) = _ at homega
    rw [asymptoticDataMap_mode order G D, omega_apply,
      asymptoticDataMap_fst, asymptoticDataMap_snd, haPrincipal,
      hpairZero, pairing_coefficientUnit_right, zero_sub] at homega
    calc
      -(2 * Real.pi * regularCoefficientMap order G a i.1 i.2) =
          2 * Real.pi * (-regularCoefficientMap order G a i.1 i.2) := by ring
      _ = T f i := homega.trans hboundary
  change regularCoefficientMap order G a i.1 i.2 =
    (-(2 * Real.pi)⁻¹) * T f i
  have htwoPi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [htwoPi] at hcoord ⊢
  linarith

/-- The full physical asymptotic-data map is onto: `q(𝓗)=𝒜`. -/
theorem asymptoticDataMap_surjective
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G) :
    Function.Surjective (asymptoticDataMap order G) := by
  classical
  intro x
  let hb := boundaryCompact G
  let T := ConformalKreinClassification.coreTranspose
    (toL2 (metricAtOne G.metric) hb) (psi G.metric hb D)
  let δ : Coefficients J order := x.2 - interactionMap order G D x.1
  let δE : EuclideanCoefficients J order :=
    (coefficientLinearEquiv J order).symm δ
  let y : EuclideanCoefficients J order := (-(2 * Real.pi)) • δE
  obtain ⟨f, hf⟩ := transpose_surjective G.metric hb D hcomponent
    G.standing.radius_pos y
  let a := referenceHarmonicLift order G hcomponent f
  have haPrincipal : principalCoefficientMap order G a = 0 :=
    principalCoefficient_referenceHarmonicLift_eq_zero order G hcomponent f
  have haFormula := regularCoefficient_referenceHarmonicLift
    order G horder hcomponent D f
  change (coefficientLinearEquiv J order).symm
      (regularCoefficientMap order G a) = (-(2 * Real.pi)⁻¹) • T f at haFormula
  rw [hf] at haFormula
  have htwoPi : 2 * Real.pi ≠ 0 := by positivity
  have hscale : (-(2 * Real.pi)⁻¹) * (-(2 * Real.pi)) = (1 : ℝ) := by
    field_simp [htwoPi]
  have haRegular : regularCoefficientMap order G a = δ := by
    apply (coefficientLinearEquiv J order).symm.injective
    simpa only [y, δE, smul_smul, hscale, one_smul] using haFormula
  have haData : asymptoticDataMap order G a = (0, δ) := by
    apply Prod.ext
    · exact haPrincipal
    · exact haRegular
  refine ⟨a + kernelToHarmonic order G (correctedModeMap order G D x.1), ?_⟩
  rw [map_add, haData, asymptoticDataMap_mode order G D]
  apply Prod.ext
  · simp
  · simp [δ]

end SteklovLean.ConformalBoundedAsymptoticSurjectivity

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalBoundedAsymptoticSurjectivity.regularCoefficient_referenceHarmonicLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundedAsymptoticSurjectivity.regularCoefficient_referenceHarmonicLift

/-- info: 'SteklovLean.ConformalBoundedAsymptoticSurjectivity.asymptoticDataMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundedAsymptoticSurjectivity.asymptoticDataMap_surjective
