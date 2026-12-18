module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CompatibleHarmonicGlobalStrongMaximum
public import SteklovLean.CappedStrongMaximumFromPhysical

@[expose] public section

/-!
# Boundary propagation for a capped representative of a completed harmonic class

This theorem discharges the ordinary-point maximum/minimum hypotheses of the capped weak maximum
principle.  Almost-everywhere agreement between the capped function and the completed harmonic
value is upgraded to pointwise agreement with the global C1 representative on the manifold
interior, using the already-proved full-support property of the physical measure.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.CompatibleHarmonicCappedBoundaryPropagation

open GenuineWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ClosableManifold BoundaryInteriorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2)
  (C : CountableChartCover (M := M) I)

/-- Ordinary extrema of a continuous capped representative of a completed harmonic class attain
the same value on the physical boundary, provided every component meets that boundary and every
off-boundary point is an interior manifold point. -/
theorem ordinary_extrema_share_boundary_value
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {bdry : Set M}, (∀ q : M, ∃ z ∈ connectedComponent q, z ∈ bdry) →
      (∀ q : M, q ∉ bdry → q ∈ I.interior M) →
      ∀ {u : OnePoint M → ℝ}, Continuous u →
      ∀ {x : UniformSpace.Completion
        (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)},
      CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE
        (C.fullAtlas I) x = 0 →
      (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
          =ᵐ[MS.mu0 I μ b rho δ] (fun q : M ↦ u (q : OnePoint M)) →
      (∀ q : M, IsMaxOn u Set.univ (q : OnePoint M) →
        ∃ z ∈ bdry, u (z : OnePoint M) = u (q : OnePoint M)) ∧
      (∀ q : M, IsMinOn u Set.univ (q : OnePoint M) →
        ∃ z ∈ bdry, u (z : OnePoint M) = u (q : OnePoint M)) := by
  intro g instMetric instContinuous bdry hcomponents hinterior u hu x hx hux
  let _ : Measure.IsOpenPosMeasure (MS.mu0 I μ b rho δ) :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_withDensity_wt
      I μ b hrho hpos (2 * δ)
  obtain ⟨f, hf, hxf, hstrong⟩ :=
    CompatibleHarmonicGlobalStrongMaximum.exists_global_with_local_strong_extrema
      I μ b F rho δ hE C hrho hpos hminimal x hx
  have hae : (fun q : M ↦ u (q : OnePoint M))
      =ᵐ[MS.mu0 I μ b rho δ] f := hux.symm.trans hxf
  have hopen : IsOpen (I.interior M) := I.isOpen_interior (n := ∞) (by simp)
  have heq : EqOn (fun q : M ↦ u (q : OnePoint M)) f (I.interior M) := by
    apply Measure.eqOn_open_of_ae_eq (μ := MS.mu0 I μ b rho δ) ?_ hopen
      (hu.comp OnePoint.continuous_coe).continuousOn hf.continuousOn
    apply (ae_restrict_iff' hopen.measurableSet).mpr
    exact hae.mono fun _ h _ ↦ h
  constructor
  · intro q hqmax
    exact CappedStrongMaximumFromPhysical.exists_boundary_value_eq_of_isMaxOn_physical
      hu hopen heq hcomponents hinterior (fun p hp ↦ (hstrong p hp).1) q hqmax
  · intro q hqmin
    exact CappedStrongMaximumFromPhysical.exists_boundary_value_eq_of_isMinOn_physical
      hu hopen heq hcomponents hinterior (fun p hp ↦ (hstrong p hp).2) q hqmin

/-- The capped weak maximum principle for a genuine completed harmonic class, with both ordinary
point hypotheses discharged by local harmonic charts.  Only the two cap-point value-sharing
hypotheses remain to be supplied by the removable-singularity construction at the regular end. -/
theorem eq_zero_of_capped_harmonic_class
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {bdry : Set M}, (∀ q : M, ∃ z ∈ connectedComponent q, z ∈ bdry) →
      (∀ q : M, q ∉ bdry → q ∈ I.interior M) →
      ∀ {u : OnePoint M → ℝ}, Continuous u →
      (∀ z ∈ bdry, u (z : OnePoint M) = 0) →
      (IsMaxOn u Set.univ (OnePoint.infty : OnePoint M) →
        ∃ q : M, u (q : OnePoint M) = u (OnePoint.infty : OnePoint M)) →
      (IsMinOn u Set.univ (OnePoint.infty : OnePoint M) →
        ∃ q : M, u (q : OnePoint M) = u (OnePoint.infty : OnePoint M)) →
      ∀ {x : UniformSpace.Completion
        (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)},
      CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE
        (C.fullAtlas I) x = 0 →
      (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
          =ᵐ[MS.mu0 I μ b rho δ] (fun q : M ↦ u (q : OnePoint M)) →
      u = 0 := by
  intro g instMetric instContinuous bdry hcomponents hinterior u hu hu_bdry
    hpt_max hpt_min x hx hux
  have hord := ordinary_extrema_share_boundary_value
    I μ b F rho δ hE C hrho hpos hminimal hcomponents hinterior hu hx hux
  have hzero := CappedEndMaximumPrinciple.eq_zero_of_capped_weak_maximum_principle
    hu hu_bdry hpt_max hpt_min
      (fun q _ hqmax ↦ hord.1 q hqmax)
      (fun q _ hqmin ↦ hord.2 q hqmin)
  funext y
  exact hzero y

end SteklovLean.CompatibleHarmonicCappedBoundaryPropagation

section AxiomCheck

/-- info: 'SteklovLean.CompatibleHarmonicCappedBoundaryPropagation.ordinary_extrema_share_boundary_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicCappedBoundaryPropagation.ordinary_extrema_share_boundary_value

/-- info: 'SteklovLean.CompatibleHarmonicCappedBoundaryPropagation.eq_zero_of_capped_harmonic_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicCappedBoundaryPropagation.eq_zero_of_capped_harmonic_class

end AxiomCheck
