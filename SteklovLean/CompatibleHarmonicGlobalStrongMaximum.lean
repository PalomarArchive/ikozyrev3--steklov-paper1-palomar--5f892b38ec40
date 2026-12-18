module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CompatibleHarmonicChartStrongMaximum
public import SteklovLean.CompatibleHarmonicGlobalC1

@[expose] public section

/-!
# Local constancy of interior extrema of the global harmonic representative

The global C1 representative of a completed harmonic class is compared, chart by chart, with the
literal analytic readings.  Consequently every global maximum or minimum attained at an interior
point makes that same global representative locally constant there.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.CompatibleHarmonicGlobalStrongMaximum

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ClosableManifold BoundaryInteriorAtlas
open EuclideanWeakHarmonic

local notation "P" => EuclideanSpace ℝ (Fin 2)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2)
  (C : CountableChartCover (M := M) I)

/-- Every completed harmonic class has a single global interior-C1 representative whose global
interior extrema are locally constant. -/
theorem exists_global_with_local_strong_extrema
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
      CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE
        (C.fullAtlas I) x = 0 →
      ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M) ∧
        (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
          CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
            =ᵐ[MS.mu0 I μ b rho δ] f ∧
        ∀ q ∈ I.interior M,
          (IsMaxOn f (I.interior M) q → f =ᶠ[𝓝 q] Function.const M (f q)) ∧
          (IsMinOn f (I.interior M) q → f =ᶠ[𝓝 q] Function.const M (f q)) := by
  intro g instMetric instContinuous x hx
  obtain ⟨f, hf, hfx⟩ := CompatibleHarmonicGlobalC1.exists_global
    I μ b F rho δ hE C hrho hpos hminimal x hx
  refine ⟨f, hf, hfx, ?_⟩
  intro q hqI
  obtain ⟨n, hqsource⟩ := C.cover q
  let c : M := C.centres n
  let z : E := extChartAt I c q
  have hz : z ∈ chartU I c :=
    (mem_chartU_iff_isInteriorPoint I c q hqsource).mpr hqI
  obtain ⟨e, hze, hsub, _, _, H⟩ :=
    CompatibleHarmonicPhysicalAnalytic.exists_local I μ b F rho δ hE C c
      hrho hpos hminimal hz
  obtain ⟨u, hu, Hu⟩ := H x hx
  obtain ⟨V, hV, hzV, hVT, r, hr, _, Hphys⟩ := Hu z hze
  dsimp only at Hphys
  obtain ⟨hS, hqS0, hSI, _, _, _, hread⟩ := Hphys
  have hux :
      (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE
          (u : UniformSpace.Completion
            (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)))
        =ᵐ[MS.mu0 I μ b rho δ] f := by
    rw [hu]
    exact hfx
  have hraw : (InvariantWeakW22T.raw I μ b u.1).fn
      =ᵐ[MS.mu0 I μ b rho δ] f :=
    (CompatibleWeakLaplacian.completedValueToW02_coe_ae
      I μ b C F rho δ hE u).symm.trans hux
  have heq := hread f hf hraw
  have hqeq : (extChartAt I c).symm z = q :=
    (extChartAt I c).left_inv hqsource
  have hqS : q ∈ (extChartAt I c).source ∩
      (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V)) := by
    rw [← hqeq]
    exact hqS0
  constructor
  · intro hmax
    have hmaxS : IsMaxOn f
        ((extChartAt I c).source ∩
          (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V))) q := by
      rw [isMaxOn_iff]
      intro y hy
      exact isMaxOn_iff.mp hmax y (hSI hy)
    exact CompatibleHarmonicChartStrongMaximum.eventuallyEq_const_of_isMaxOn_chartReading
      I c e hsub hV hVT hr hS hqS heq hmaxS
  · intro hmin
    have hminS : IsMinOn f
        ((extChartAt I c).source ∩
          (extChartAt I c) ⁻¹' (e.source ∩ e ⁻¹' (fromPair ⁻¹' V))) q := by
      rw [isMinOn_iff]
      intro y hy
      exact isMinOn_iff.mp hmin y (hSI hy)
    exact CompatibleHarmonicChartStrongMaximum.eventuallyEq_const_of_isMinOn_chartReading
      I c e hsub hV hVT hr hS hqS heq hminS

end SteklovLean.CompatibleHarmonicGlobalStrongMaximum

section AxiomCheck

/-- info: 'SteklovLean.CompatibleHarmonicGlobalStrongMaximum.exists_global_with_local_strong_extrema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicGlobalStrongMaximum.exists_global_with_local_strong_extrema

end AxiomCheck
