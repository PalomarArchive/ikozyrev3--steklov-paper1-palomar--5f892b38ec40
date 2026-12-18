module

public import SteklovLean.RiemannianSmoothLaplacian
public import SteklovLean.RiemannianBoundaryConormal
public import SteklovLean.ConformalSmoothBoundaryExtension

@[expose] public section

/-! # Smooth intrinsic conormal traces

The conormal coefficients are smooth on the genuine chart source. Their
pairing with the differential is therefore smooth there. Chart independence
then gives smooth boundary readings of the actual global normal derivative.
-/

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianSmoothConormal

open RiemannianChartConormal ChartDirectionalDerivative
open FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartAffineWeakJet

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

theorem contMDiffAt_correction (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (correction I b c) p :=
  (RiemannianSmoothFluxRegularity.contMDiffAt_gram_top I b c p hp 0 1).div₀
    (RiemannianSmoothFluxRegularity.contMDiffAt_gram_top I b c p hp 1 1) (gram_diag_pos I b c p hp 1).ne'

theorem contMDiffAt_normalEnergy (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (normalEnergy I b c) p := by
  have h01 := RiemannianSmoothFluxRegularity.contMDiffAt_gram_top I b c p hp 0 1
  have h11 := RiemannianSmoothFluxRegularity.contMDiffAt_gram_top I b c p hp 1 1
  have h := (RiemannianSmoothFluxRegularity.contMDiffAt_gram_top I b c p hp 0 0).sub
    ((h01.mul h01).div₀ h11 (gram_diag_pos I b c p hp 1).ne')
  simp only [Pi.div_apply, Pi.mul_apply] at h
  unfold normalEnergy
  simp only [pow_two]
  exact h

theorem contMDiffAt_normalScale (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (normalScale I b c) p := by
  have hE := normalEnergy_pos I b c p hp
  have hs := (Real.contDiffAt_sqrt (n := ∞) hE.ne').contMDiffAt.comp p
    (contMDiffAt_normalEnergy I b c p hp)
  exact hs.inv₀ (Real.sqrt_pos.mpr hE).ne'

/-- Smooth conormal coefficients follow from the actual smooth metric. -/
theorem contMDiffAt_conormalCoeff (p : M) (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (conormalCoeff I b c i) p := by
  fin_cases i
  · change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun q ↦ -normalScale I b c q) p
    exact (contMDiffAt_normalScale I b c p hp).neg
  · change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun q ↦ normalScale I b c q * correction I b c q) p
    exact (contMDiffAt_normalScale I b c p hp).mul (contMDiffAt_correction I b c p hp)

/-- The literal differential in a fixed chart's conormal direction is
smooth on that chart, including at boundary points. -/
theorem contMDiffOn_localNormalDerivative {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun p ↦ mvfderiv I f p (conormal I b c p)) (chartAt H c).source := by
  have hD (i : Fin 2) := RiemannianSmoothLaplacian.contMDiffOn_directional I b c
    (chartAt H c).open_source (Subset.refl _) hf.contMDiffOn i
  intro p hp
  have h := ((contMDiffAt_conormalCoeff I b c p hp 0).contMDiffWithinAt.mul
    (hD 0 p hp)).add ((contMDiffAt_conormalCoeff I b c p hp 1).contMDiffWithinAt.mul
      (hD 1 p hp))
  change ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞
    (fun q ↦ conormalCoeff I b c 0 q * D I b c 0 f q +
      conormalCoeff I b c 1 q * D I b c 1 f q) (chartAt H c).source p at h
  simpa only [conormal_eq_coefficients, map_add, map_smul, smul_eq_mul, D,
    Pi.add_apply, Pi.mul_apply] using h

end SteklovLean.RiemannianSmoothConormal

/-- info: 'SteklovLean.RiemannianSmoothConormal.contMDiffOn_localNormalDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothConormal.contMDiffOn_localNormalDerivative

namespace SteklovLean.RiemannianSmoothConormal

open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open RiemannianBoundaryConormal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Smoothness of the actual global normal derivative in the physical
boundary parameters. Its off-boundary values are immaterial. -/
theorem isSmoothBoundaryData_normalDerivativeRaw {f : M → ℝ}
    (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ f) :
    ConformalSmoothBoundaryExtension.IsSmoothBoundaryData e
      (fun p ↦ mvfderiv 𝓙 f p (globalConormal e p)) := by
  intro c hc
  have hz := coordinates_mem_model_boundary e c (mem_chart_source _ c) hc
  have hlocal : ContDiffOn ℝ ∞
      (fun t ↦ mvfderiv 𝓙 f (physicalPoint e (extChartAt 𝓙 c c) c t)
        (RiemannianChartConormal.conormal 𝓙 (halfSpaceBasis e) c
          (physicalPoint e (extChartAt 𝓙 c c) c t)))
      (parameterDomain e (extChartAt 𝓙 c c) c) := by
    intro t ht
    have hsource := physicalPoint_mem_source e (extChartAt 𝓙 c c) c ht
    have hderiv := (contMDiffOn_localNormalDerivative 𝓙 (halfSpaceBasis e) c hf).contMDiffAt
      ((chartAt (EuclideanHalfSpace 2) c).open_source.mem_nhds hsource)
    exact (hderiv.comp t (contMDiffAt_physicalPoint_smooth e _ c hz ht)).contDiffAt.contDiffWithinAt
  apply hlocal.congr
  intro t ht
  dsimp only
  rw [globalConormal_eq e c _ (physicalPoint_mem_source e _ c ht)
    (physicalPoint_isBoundaryPoint e _ c hz ht)]

end SteklovLean.RiemannianSmoothConormal

/-- info: 'SteklovLean.RiemannianSmoothConormal.isSmoothBoundaryData_normalDerivativeRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothConormal.isSmoothBoundaryData_normalDerivativeRaw
