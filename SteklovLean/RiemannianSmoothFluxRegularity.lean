module

public import SteklovLean.RiemannianFluxRegularity
public import Mathlib.Analysis.Distribution.TemperateGrowth

@[expose] public section

/-! # Smoothness of intrinsic coordinate flux coefficients

For a smooth Riemannian metric, the area-weighted inverse metric
`sqrt(det g) g⁻¹` is smooth in every genuine chart.  The existing
`RiemannianFluxRegularity` API only records the `C¹` consequence needed by
the Rellich estimates; this module retains the full order needed for the
interior elliptic bootstrap.
-/

noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianSmoothFluxRegularity

open ClosableManifold RiemannianChartArea RiemannianChartFlux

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

/-- Every coordinate Gram coefficient of a smooth Riemannian metric is
smooth at every point of the genuine chart source. -/
theorem contMDiffAt_gram_top (p : M) (hp : p ∈ (chartAt H c).source)
    (i j : Fin 2) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun q ↦ chartGram I b c q i j) p := by
  let τ := trivializationAt E (TangentSpace I) c
  have h := RiemannianGradient.contMDiffAt_gram_of_contMDiff_frame
    τ b I i j
    (RiemannianGradient.contMDiffAt_frame_of_mem τ b I (n := ∞) hp i)
    (RiemannianGradient.contMDiffAt_frame_of_mem τ b I (n := ∞) hp j)
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
  exact chartGram_eq_frame_gram I b c q hq i j

/-- The chart area density is smooth wherever the chart frame is valid. -/
theorem contMDiffAt_area_top (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (area I b c) p := by
  have hdet : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun q ↦ (chartGram I b c q).det) p := by
    have h := ((contMDiffAt_gram_top I b c p hp 0 0).mul
      (contMDiffAt_gram_top I b c p hp 1 1)).sub
      ((contMDiffAt_gram_top I b c p hp 0 1).mul
        (contMDiffAt_gram_top I b c p hp 1 0))
    simpa only [Matrix.det_fin_two, Pi.mul_apply] using h
  exact (Real.contDiffAt_sqrt (n := ∞)
    (det_chartGram_pos I b (by simpa only [extChartAt_source] using hp)).ne').contMDiffAt.comp p
      hdet

/-- Every entry of the intrinsic area-weighted inverse metric is smooth on
the chart source. -/
theorem contMDiffAt_fluxCoeff_top (p : M)
    (hp : p ∈ (chartAt H c).source) (i j : Fin 2) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fluxCoeff I b c i j) p := by
  have hadj : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun q ↦ (chartGram I b c q).adjugate i j) p := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two]
    · exact contMDiffAt_gram_top I b c p hp 1 1
    · exact (contMDiffAt_gram_top I b c p hp 0 1).neg
    · exact (contMDiffAt_gram_top I b c p hp 1 0).neg
    · exact contMDiffAt_gram_top I b c p hp 0 0
  apply (hadj.div₀ (contMDiffAt_area_top I b c p hp)
    (area_pos I b c p hp).ne').congr_of_eventuallyEq
  filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
  exact fluxCoeff_eq_adjugate_div I b c q hq i j

/-- In model coordinates the intrinsic flux coefficient is smooth on the
entire genuine chart target. -/
theorem contDiffOn_fluxCoeff_top (i j : Fin 2) :
    ContDiffOn ℝ ∞ ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm)
      (extChartAt I c).target := by
  intro y hy
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  exact ((contMDiffAt_fluxCoeff_top I b c _ hp i j).comp_contMDiffWithinAt y
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) c y hy)).contDiffWithinAt

/-- The chart area density is smooth in model coordinates on the full
genuine target. -/
theorem contDiffOn_area_top :
    ContDiffOn ℝ ∞ ((area I b c) ∘ (extChartAt I c).symm)
      (extChartAt I c).target := by
  intro y hy
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  exact ((contMDiffAt_area_top I b c _ hp).comp_contMDiffWithinAt y
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) c y hy)).contDiffWithinAt

/-- A flux coefficient localized before leaving its genuine coordinate chart. -/
def localizedFluxCoeff (ψ : E → ℝ) (i j : Fin 2) (y : E) : ℝ :=
  ψ y * fluxCoeff I b c i j ((extChartAt I c).symm y)

/-- A smooth compact cutoff supported in the honest chart turns each metric
coefficient into a globally smooth function on the model vector space. -/
theorem contDiff_localizedFluxCoeff_top {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ chartU I c)
    (i j : Fin 2) :
    ContDiff ℝ ∞ (localizedFluxCoeff I b c ψ i j) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport ψ
  · have hyU : y ∈ chartU I c := hψs hy
    have hflux : ContDiffAt ℝ ∞
        ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm) y :=
      ((contDiffOn_fluxCoeff_top I b c i j).mono
        (chartU_subset_target I c)).contDiffAt
          ((isOpen_chartU I c).mem_nhds hyU)
    exact hψ.contDiffAt.mul hflux
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change ψ z = 0 at hz
    simp only [localizedFluxCoeff, hz, zero_mul]

/-- Localization inherits compact support from the cutoff. -/
theorem hasCompactSupport_localizedFluxCoeff {ψ : E → ℝ}
    (hψc : HasCompactSupport ψ) (i j : Fin 2) :
    HasCompactSupport (localizedFluxCoeff I b c ψ i j) :=
  hψc.mul_right

/-- The localized smooth coefficient is an admissible multiplier of tempered
distributions. -/
theorem localizedFluxCoeff_hasTemperateGrowth {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ chartU I c) (i j : Fin 2) :
    (localizedFluxCoeff I b c ψ i j).HasTemperateGrowth :=
  (hasCompactSupport_localizedFluxCoeff I b c hψc i j).hasTemperateGrowth
    (contDiff_localizedFluxCoeff_top I b c hψ hψs i j)

/-- Complexification of the localized coefficient, in the form consumed by
the Fourier--Sobolev multiplier API. -/
theorem localizedFluxCoeff_complex_hasTemperateGrowth {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ chartU I c) (i j : Fin 2) :
    (fun y ↦ (localizedFluxCoeff I b c ψ i j y : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    (localizedFluxCoeff_hasTemperateGrowth I b c hψ hψc hψs i j)

/-- The area density localized inside the same chart. -/
def localizedArea (ψ : E → ℝ) (y : E) : ℝ :=
  ψ y * area I b c ((extChartAt I c).symm y)

theorem contDiff_localizedArea_top {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ chartU I c) :
    ContDiff ℝ ∞ (localizedArea I b c ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport ψ
  · have hyU : y ∈ chartU I c := hψs hy
    have harea : ContDiffAt ℝ ∞
        ((area I b c) ∘ (extChartAt I c).symm) y :=
      ((contDiffOn_area_top I b c).mono
        (chartU_subset_target I c)).contDiffAt
          ((isOpen_chartU I c).mem_nhds hyU)
    exact hψ.contDiffAt.mul harea
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change ψ z = 0 at hz
    simp only [localizedArea, hz, zero_mul]

theorem hasCompactSupport_localizedArea {ψ : E → ℝ}
    (hψc : HasCompactSupport ψ) :
    HasCompactSupport (localizedArea I b c ψ) :=
  hψc.mul_right

theorem localizedArea_complex_hasTemperateGrowth {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ chartU I c) :
    (fun y ↦ (localizedArea I b c ψ y : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    ((hasCompactSupport_localizedArea I b c hψc).hasTemperateGrowth
      (contDiff_localizedArea_top I b c hψ hψs))

end SteklovLean.RiemannianSmoothFluxRegularity

/-- info: 'SteklovLean.RiemannianSmoothFluxRegularity.contDiffOn_fluxCoeff_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothFluxRegularity.contDiffOn_fluxCoeff_top

/-- info: 'SteklovLean.RiemannianSmoothFluxRegularity.localizedFluxCoeff_complex_hasTemperateGrowth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothFluxRegularity.localizedFluxCoeff_complex_hasTemperateGrowth

/-- info: 'SteklovLean.RiemannianSmoothFluxRegularity.localizedArea_complex_hasTemperateGrowth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothFluxRegularity.localizedArea_complex_hasTemperateGrowth
