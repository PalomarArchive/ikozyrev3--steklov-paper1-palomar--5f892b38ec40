module

public import SteklovLean.ConformalPoissonSmoothSolution
public import SteklovLean.RiemannianSmoothLaplacian
public import SteklovLean.ConformalSmoothHarmonicSpace
public import SteklovLean.ExplicitMetricFiniteGreen

@[expose] public section

/-! # Smooth harmonic replacement on a compact intrinsic surface

For any global smooth extension of boundary data, solve the actual Poisson
equation with load equal to its Laplacian and add the zero-boundary
correction. Geometric classical cancellation identifies the sum as harmonic
for the same arbitrary smooth metric.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.ConformalCompactHarmonicReplacement

open BoundaryInteriorAtlas FullChartAffineWeakJet ConformalCutoffPrincipalPoisson
open RiemannianCoordinateLaplacian

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [T2Space X] [CompactSpace X]
  [Nonempty X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Smooth harmonic functions are determined by their physical boundary
values when every connected component meets the boundary. -/
theorem eq_of_boundary
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
    (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
    (hcomponent : ∀ p : X, ∃ q ∈ connectedComponent p,
      q ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary X)
    {u v : X → ℝ}
    (hu : u ∈ ConformalSmoothHarmonicSpace.smoothHarmonicSubmodule
      ((𝓡∂ 2).transContinuousLinearEquiv e) g)
    (hv : v ∈ ConformalSmoothHarmonicSpace.smoothHarmonicSubmodule
      ((𝓡∂ 2).transContinuousLinearEquiv e) g)
    (hboundary : EqOn u v (((𝓡∂ 2).transContinuousLinearEquiv e).boundary X)) :
    u = v := by
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  let D : CountableChartCover (M := X) I :=
    Classical.choice (exists_countableChartCover (M := X) I)
  have hd := (ConformalSmoothHarmonicSpace.smoothHarmonicSubmodule I g).sub_mem hu hv
  have hz : EqOn (u - v) 0 (I.boundary X) := by
    intro p hp
    exact sub_eq_zero.mpr (hboundary hp)
  exact sub_eq_zero.mp (ExplicitMetricFiniteGreen.global_eq_zero_of_boundary_of_harmonic
    e D g hd.1 hcomponent hz hd.2)

/-- Every global smooth scalar has a smooth harmonic replacement with the
same pointwise boundary values. The correction, its smooth representative,
and the physical Laplacian cancellation are constructed internally. -/
theorem exists_harmonic_with_same_boundary
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
    (metric : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
    (hcomponent : ∀ p : X, ∃ q ∈ connectedComponent p,
      q ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary X)
    (F : X → ℝ)
    (hF : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ F) :
    let I := (𝓡∂ 2).transContinuousLinearEquiv e
    let metricOne : ContMDiffRiemannianMetric I 1 (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    ∃ u : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ p, intrinsicLaplacianOf I metricOne u p = 0) ∧
      EqOn u F (I.boundary X) := by
  dsimp only
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  let b := halfSpaceBasis e
  let metricOne : ContMDiffRiemannianMetric I 1 (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let load := RiemannianSmoothChartFlux.laplacianField I F
  have hload : ContMDiff I 𝓘(ℝ, ℝ) ∞ load :=
    RiemannianSmoothLaplacian.contMDiff_laplacianField I b hF
  obtain ⟨f, correction, G, hsol, hcorrection, hfc, hzero⟩ :=
    ConformalPoissonSmoothSolution.exists_smooth_solution e metric hcomponent load hload
  let u : X → ℝ := correction + F
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := hcorrection.add hF
  have hboundary : EqOn u F (I.boundary X) := by
    intro p hp
    change correction p + F p = F p
    rw [hzero p hp, zero_add]
  let dA := Pointwise.riemannianMeasure (M := X) I b.addHaar b
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := X) I b.addHaar b
  have hloadLp : MemLp load 2 dA :=
    hload.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_univ (by simp))
  obtain ⟨D, v, hvf, _hvG, Hweak⟩ := hsol.exists_compatible_equation_carrier I e hloadLp
  have hinterior : ∀ p ∈ I.interior X, intrinsicLaplacianOf I metricOne u p = 0 := by
    intro p hp
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simpa using Module.finrank_eq_card_basis b
    obtain ⟨n, θ, ζ, U, r, hU, hpU, hpSource, hUchart, hyChart,
        hθone, hζone, hr, hfr, hdiv⟩ :=
      RiemannianPairLocalClassicalAssembly.exists_divergence_eq_zero
        I b.addHaar b D (fun _ ↦ (1 : ℝ)) 0 hE load hload
        continuous_const (fun _ ↦ zero_lt_one) v Hweak
        F (hF.of_le (by simp)) p hp Filter.EventuallyEq.rfl
    rw [hvf] at hfr
    have hphysical :=
      RiemannianPairLocalClassicalAssembly.smooth_divergence_eq_zero_of_continuous_physical
        I b.addHaar b (D.centres n) hU hUchart
        hcorrection.continuous.continuousOn hfc hr hfr hdiv
    let L := BasisPairJacobian.toPair b
    let y := L (extChartAt I (D.centres n) p)
    let principalPair := RiemannianPairSmoothScalarExtension.scalar I b (D.centres n) θ F
    let s : ℝ × ℝ → ℝ := fun z ↦
      correction ((extChartAt I (D.centres n)).symm (L.symm z)) + principalPair z
    have hs : s =ᶠ[𝓝 y]
        RiemannianPairSmoothScalarExtension.scalar I b (D.centres n) θ u := by
      have hprincipal := RiemannianPairSmoothScalarExtension.scalar_eventuallyEq
        I b (D.centres n) (u := F) hθone
      have htotal := RiemannianPairSmoothScalarExtension.scalar_eventuallyEq
        I b (D.centres n) (u := u) hθone
      filter_upwards [hprincipal, htotal] with z hpz htz
      dsimp only [s, principalPair, u, L, Function.comp_apply] at hpz htz ⊢
      rw [hpz, htz]
      rfl
    have hlap :=
      RiemannianPairLocalClassicalAssembly.laplacianField_eq_zero_of_pair_germ_cancellation
        I b (D.centres n) (hu.of_le (by simp)) hyChart hθone hζone hs
        (hphysical.2 _ hpU)
    have hreturn : (extChartAt I (D.centres n)).symm (L.symm y) = p := by
      dsimp only [y]
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I (D.centres n)).left_inv hpSource
    rw [hreturn, laplacianField_eq_intrinsicLaplacianOf I metricOne
      (hu.of_le (by simp))] at hlap
    exact hlap
  exact ⟨u, hu, ConformalBoundarySmoothReduction.intrinsicLaplacianOf_eq_zero_of_interior
    I metricOne b.addHaar b (hu.of_le (by simp)) hinterior, hboundary⟩

/-- The compact harmonic replacement exists uniquely. The input is a global
smooth extension, not an assumed solution of the Dirichlet problem. -/
theorem existsUnique_harmonic_with_same_boundary
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
    (metric : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
    (hcomponent : ∀ p : X, ∃ q ∈ connectedComponent p,
      q ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary X)
    (F : X → ℝ)
    (hF : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ F) :
    let I := (𝓡∂ 2).transContinuousLinearEquiv e
    let metricOne : ContMDiffRiemannianMetric I 1 (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    ∃! u : X → ℝ, u ∈ ConformalSmoothHarmonicSpace.smoothHarmonicSubmodule I metricOne ∧
      EqOn u F (I.boundary X) := by
  dsimp only
  obtain ⟨u, hu, hlap, hb⟩ := exists_harmonic_with_same_boundary e metric hcomponent F hF
  refine ⟨u, ⟨⟨hu, hlap⟩, hb⟩, ?_⟩
  intro v hv
  exact eq_of_boundary e _ hcomponent hv.1 ⟨hu, hlap⟩ (hv.2.trans hb.symm)

end SteklovLean.ConformalCompactHarmonicReplacement

/-- info: 'SteklovLean.ConformalCompactHarmonicReplacement.exists_harmonic_with_same_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactHarmonicReplacement.exists_harmonic_with_same_boundary

/-- info: 'SteklovLean.ConformalCompactHarmonicReplacement.eq_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactHarmonicReplacement.eq_of_boundary

/-- info: 'SteklovLean.ConformalCompactHarmonicReplacement.existsUnique_harmonic_with_same_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactHarmonicReplacement.existsUnique_harmonic_with_same_boundary
