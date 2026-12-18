module

public import SteklovLean.RiemannianPairSmoothScalarExtension
public import SteklovLean.RiemannianPairSmoothFluxExtension
public import SteklovLean.RiemannianSmoothChartFlux
public import SteklovLean.VariableEllipticSourceCancellation

@[expose] public section

/-!
# Classical intrinsic sources in pair coordinates

This identifies the variable-divergence source of a localized classical
manifold scalar with minus its area-weighted intrinsic Laplacian on a common
cutoff plateau.
-/

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPairClassicalSource

open ClosableManifold VariableEllipticWeakDivergence
open VariableEllipticSourceCancellation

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

local notation "L" => BasisPairJacobian.toPair b
local notation "w" => Basis.finTwoProd ℝ

/-- On a common scalar/coefficient plateau, the classical pair-coordinate
source is minus area times the intrinsic Laplacian. -/
theorem source_eq_neg_area_mul_laplacianField
    {θ : E → ℝ} {ζ : ℝ × ℝ → ℝ} {f : M → ℝ} {y : ℝ × ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hyU : (L).symm y ∈ chartU I c)
    (hθone : θ =ᶠ[𝓝 ((L).symm y)] 1)
    (hζone : ζ =ᶠ[𝓝 y] 1) :
    let p := RiemannianPairSmoothScalarExtension.scalar I b c
      θ f
    let a := RiemannianPairSmoothFluxExtension.coefficient I b c ζ
    source w a (classicalFirst w p) (classicalSecond w p) y =
      -RiemannianPairSmoothFluxExtension.source I b c ζ
        (RiemannianSmoothChartFlux.laplacianField I f) y := by
  dsimp only
  let p := RiemannianPairSmoothScalarExtension.scalar I b c θ f
  let a := RiemannianPairSmoothFluxExtension.coefficient I b c ζ
  have hpchart : p =ᶠ[𝓝 y] (chartRep I c f ∘ (L).symm) := by
    have hp0 := RiemannianPairSmoothScalarExtension.scalar_eventuallyEq
      I b c (u := f) hθone
    have hc0 : (f ∘ (extChartAt I c).symm) =ᶠ[𝓝 ((L).symm y)]
        chartRep I c f := by
      filter_upwards [(isOpen_chartU I c).mem_nhds hyU] with z hz
      rw [ChartBridge.chartRep_eq_of_mem' I c f hz]
      rfl
    have hc := hc0.comp_tendsto (L).symm.continuous.continuousAt
    exact hp0.trans hc
  have hpairU : ∀ᶠ q in 𝓝 y, (L).symm q ∈ chartU I c :=
    (L).symm.continuous.continuousAt.eventually
      ((isOpen_chartU I c).mem_nhds hyU)
  have hpD (j : Fin 2) :
      classicalFirst w p j =ᶠ[𝓝 y]
        (fun q ↦ fderiv ℝ (chartRep I c f) ((L).symm q) (b j)) := by
    filter_upwards [hpchart.fderiv (𝕜 := ℝ), hpairU] with q hq hqU
    unfold classicalFirst
    rw [hq]
    have hchart : DifferentiableAt ℝ (chartRep I c f) ((L).symm q) :=
      (ClassicalWeakSecondChartDerivative.contDiffAt_chartRep I c isOpen_univ
        (fun x _ ↦ (hf x).contMDiffWithinAt) ⟨hqU, mem_univ _⟩).differentiableAt
          (by norm_num)
    rw [fderiv_comp q hchart (L).symm.differentiableAt,
      ContinuousLinearEquiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← BasisPairJacobian.toPair_basis b j]
    simp
  let PF : Fin 2 → ℝ × ℝ → ℝ := fun i q ↦
    flux a (classicalFirst w p) i q
  have hPF (i : Fin 2) : PF i =ᶠ[𝓝 y]
      (RiemannianSmoothChartFlux.flux I b c f i ∘ (L).symm) := by
    filter_upwards [hζone, hpD 0, hpD 1] with q hζq hD0 hD1
    have hζq' : ζ q = 1 := by simpa using hζq
    unfold PF a RiemannianSmoothChartFlux.flux
      RiemannianPairSmoothFluxExtension.coefficient flux
    simp only [Fin.sum_univ_two, hζq', one_mul, hD0, hD1,
      Function.comp_apply]
  have hdiv (i : Fin 2) :
      fderiv ℝ (PF i) y (w i) =
        fderiv ℝ (RiemannianSmoothChartFlux.flux I b c f i)
          ((L).symm y) (b i) := by
    rw [(hPF i).fderiv_eq]
    have hfluxDiff : DifferentiableAt ℝ
        (RiemannianSmoothChartFlux.flux I b c f i) ((L).symm y) := by
      have hreg : ContDiffAt ℝ 1
          (RiemannianSmoothChartFlux.flux I b c f i) ((L).symm y) := by
        unfold RiemannianSmoothChartFlux.flux
        apply ContDiffAt.sum
        intro j _
        have hA := ((RiemannianFluxRegularity.regular I b c i j).mono
          (chartU_subset_target I c)).contDiffAt
            ((isOpen_chartU I c).mem_nhds hyU)
        have hchart :=
          ClassicalWeakSecondChartDerivative.contDiffAt_chartRep I c isOpen_univ
            (fun x _ ↦ (hf x).contMDiffWithinAt) ⟨hyU, mem_univ _⟩
        have hD := (hchart.fderiv_right (m := 1) (by norm_num)).clm_apply
          (contDiffAt_const (c := b j))
        exact hA.mul hD
      exact hreg.differentiableAt (by norm_num)
    rw [fderiv_comp y hfluxDiff (L).symm.differentiableAt,
      ContinuousLinearEquiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← BasisPairJacobian.toPair_basis b i]
    simp
  have hpCont : ContDiffAt ℝ 2 p y := by
    have hc := ClassicalWeakSecondChartDerivative.contDiffAt_chartRep
      I c isOpen_univ (fun x _ ↦ (hf x).contMDiffWithinAt)
        ⟨hyU, mem_univ _⟩
    have hcomp := hc.comp y (L).symm.contDiff.contDiffAt
    exact hcomp.congr_of_eventuallyEq hpchart
  have haCont (i j : Fin 2) : ContDiffAt ℝ 1 (a i j) y := by
    have hE : ContDiffAt ℝ ∞
        ((RiemannianChartFlux.fluxCoeff I b c i j) ∘
          (extChartAt I c).symm) ((L).symm y) :=
      ((RiemannianSmoothFluxRegularity.contDiffOn_fluxCoeff_top I b c i j).mono
        (chartU_subset_target I c)).contDiffAt
          ((isOpen_chartU I c).mem_nhds hyU)
    have hpair := hE.comp y (L).symm.contDiff.contDiffAt
    have heq := RiemannianPairSmoothFluxExtension.coefficient_eventuallyEq
      I b c hζone i j
    exact (hpair.congr_of_eventuallyEq heq).of_le (by norm_num)
  rw [source_classical_eq_neg_divergence w a p y haCont hpCont]
  change -(∑ i, fderiv ℝ (PF i) y (w i)) = _
  simp_rw [hdiv]
  rw [RiemannianSmoothChartFlux.divergence_eq_area_mul_intrinsicTrace
    I b c hf hyU]
  have hζy : ζ y = 1 := by simpa using hζone.eq_of_nhds
  simp only [RiemannianPairSmoothFluxExtension.source, hζy, one_mul]

/-- Vanishing of the classical pair-coordinate divergence on a scalar and
coefficient plateau forces the intrinsic Laplacian of the underlying smooth
physical scalar to vanish at the represented point. -/
theorem laplacianField_eq_zero_of_pair_divergence_eq_zero
    {θ : E → ℝ} {ζ : ℝ × ℝ → ℝ} {f : M → ℝ} {y : ℝ × ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hyU : (L).symm y ∈ chartU I c)
    (hθone : θ =ᶠ[𝓝 ((L).symm y)] 1)
    (hζone : ζ =ᶠ[𝓝 y] 1)
    (hdiv :
      let p := RiemannianPairSmoothScalarExtension.scalar I b c θ f
      let a := RiemannianPairSmoothFluxExtension.coefficient I b c ζ
      ∑ i, fderiv ℝ (flux a (classicalFirst w p) i) y (w i) = 0) :
    RiemannianSmoothChartFlux.laplacianField I f
      ((extChartAt I c).symm ((L).symm y)) = 0 := by
  dsimp only at hdiv
  let p := RiemannianPairSmoothScalarExtension.scalar I b c θ f
  let a := RiemannianPairSmoothFluxExtension.coefficient I b c ζ
  have hpchart : p =ᶠ[𝓝 y] (chartRep I c f ∘ (L).symm) := by
    have hp0 := RiemannianPairSmoothScalarExtension.scalar_eventuallyEq
      I b c (u := f) hθone
    have hc0 : (f ∘ (extChartAt I c).symm) =ᶠ[𝓝 ((L).symm y)]
        chartRep I c f := by
      filter_upwards [(isOpen_chartU I c).mem_nhds hyU] with z hz
      rw [ChartBridge.chartRep_eq_of_mem' I c f hz]
      rfl
    exact hp0.trans
      (hc0.comp_tendsto (L).symm.continuous.continuousAt)
  have hpCont : ContDiffAt ℝ 2 p y := by
    have hc := ClassicalWeakSecondChartDerivative.contDiffAt_chartRep
      I c isOpen_univ (fun x _ ↦ (hf x).contMDiffWithinAt)
        ⟨hyU, mem_univ _⟩
    exact (hc.comp y (L).symm.contDiff.contDiffAt).congr_of_eventuallyEq hpchart
  have haCont (i j : Fin 2) : ContDiffAt ℝ 1 (a i j) y := by
    have hA : ContDiffAt ℝ ∞
        ((RiemannianChartFlux.fluxCoeff I b c i j) ∘
          (extChartAt I c).symm) ((L).symm y) :=
      ((RiemannianSmoothFluxRegularity.contDiffOn_fluxCoeff_top I b c i j).mono
        (chartU_subset_target I c)).contDiffAt
          ((isOpen_chartU I c).mem_nhds hyU)
    have hpair := hA.comp y (L).symm.contDiff.contDiffAt
    exact (hpair.congr_of_eventuallyEq
      (RiemannianPairSmoothFluxExtension.coefficient_eventuallyEq
        I b c hζone i j)).of_le (by norm_num)
  have hs := source_eq_neg_area_mul_laplacianField
    I b c hf hyU hθone hζone
  dsimp only at hs
  rw [source_classical_eq_neg_divergence w a p y haCont hpCont, hdiv] at hs
  have hζy : ζ y = 1 := by simpa using hζone.eq_of_nhds
  simp only [neg_zero, RiemannianPairSmoothFluxExtension.source,
    hζy, one_mul] at hs
  have hprod : RiemannianChartArea.area I b c
      ((extChartAt I c).symm ((L).symm y)) *
        RiemannianSmoothChartFlux.laplacianField I f
          ((extChartAt I c).symm ((L).symm y)) = 0 := by
    linarith
  have hsource : (extChartAt I c).symm ((L).symm y) ∈
      (chartAt H c).source := by
    rw [← extChartAt_source I c]
    exact (extChartAt I c).map_target
      (chartU_subset_target I c hyU)
  exact (mul_eq_zero.mp hprod).resolve_left
    (RiemannianChartArea.area_pos I b c _ hsource).ne'

/-- The localized classical scalar supplies the exact negative geometric
source equation on every common cutoff plateau.  This is the classical half
of the later principal-plus-correction cancellation. -/
theorem equationOn_neg_geometric_source
    {θ : E → ℝ} {ζ : ℝ × ℝ → ℝ} {f : M → ℝ} {U : Set (ℝ × ℝ)}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ chartU I c)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ L '' chartU I c)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hUchart : U ⊆ L '' chartU I c)
    (hθone : ∀ y ∈ U, θ =ᶠ[𝓝 ((L).symm y)] 1)
    (hζone : ∀ y ∈ U, ζ =ᶠ[𝓝 y] 1) :
    let p := RiemannianPairSmoothScalarExtension.scalar I b c θ f
    let a := RiemannianPairSmoothFluxExtension.coefficient I b c ζ
    EquationOn (μ := volume) w a (classicalFirst w p)
      (-RiemannianPairSmoothFluxExtension.source I b c ζ
        (RiemannianSmoothChartFlux.laplacianField I f)) U := by
  dsimp only
  let p := RiemannianPairSmoothScalarExtension.scalar I b c θ f
  let a := RiemannianPairSmoothFluxExtension.coefficient I b c ζ
  have hp : ContDiff ℝ 2 p :=
    RiemannianPairSmoothScalarExtension.contDiff_two_scalar
      I b c hθ hθs hf
  have hpc : HasCompactSupport p :=
    RiemannianPairSmoothScalarExtension.hasCompactSupport_scalar
      I b c hθc f
  have ha (i j : Fin 2) : ContDiff ℝ ∞ (a i j) :=
    RiemannianPairSmoothFluxExtension.contDiff_coefficient
      I b c hζ hζs i j
  have hac (i j : Fin 2) : HasCompactSupport (a i j) :=
    RiemannianPairSmoothFluxExtension.hasCompactSupport_coefficient
      I b c hζc i j
  have hbase := equationOn_classical (μ := volume) w a p hac ha hp hpc
  apply (hbase.mono (subset_univ U)).congr_source_on
  intro y hy
  have hyU : (L).symm y ∈ chartU I c := by
    obtain ⟨z, hz, rfl⟩ := hUchart hy
    simpa using hz
  exact source_eq_neg_area_mul_laplacianField I b c
    (hf.of_le (by norm_num)) hyU (hθone y hy) (hζone y hy)

end SteklovLean.RiemannianPairClassicalSource

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPairClassicalSource.source_eq_neg_area_mul_laplacianField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairClassicalSource.source_eq_neg_area_mul_laplacianField

/-- info: 'SteklovLean.RiemannianPairClassicalSource.laplacianField_eq_zero_of_pair_divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairClassicalSource.laplacianField_eq_zero_of_pair_divergence_eq_zero

/-- info: 'SteklovLean.RiemannianPairClassicalSource.equationOn_neg_geometric_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairClassicalSource.equationOn_neg_geometric_source

end AxiomCheck
