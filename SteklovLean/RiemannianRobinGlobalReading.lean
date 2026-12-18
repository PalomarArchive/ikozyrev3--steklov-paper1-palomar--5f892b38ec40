module

public import SteklovLean.RiemannianPoissonHarmonicGreen
public import SteklovLean.RiemannianRobinLocalL2

@[expose] public section

/-!
# One global scalar reading for compact Robin energy

On a compact surface the intrinsic Robin energy completion has one canonical
global `L²(M)` reading.  Uniqueness identifies the reading retained by every
harmonic Green package with this fixed operator, so its norm is chosen before
the harmonic datum.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianRobinGlobalReading

open BoundaryInteriorAtlas FullChartAffineWeakJet
open RiemannianGlobalBoundaryMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
abbrev m := (b e).addHaar

set_option maxHeartbeats 3000000 in
/-- One global reading operator, selected from the geometry alone, controls
the full scalar mass of every representative retained by a harmonic global
conormal package. -/
theorem exists_fixed_global_reading_bound
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (m e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (m e) (b e)
    let ds := boundaryMeasure e C g hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C g hb).1
    ∃ L : RobinEnergyCompletion.Space (I e) dA ds →L[ℝ]
        Lp ℝ 2 (dA.restrict Set.univ),
      ∀ {w : RobinEnergyCompletion.Space (I e) dA ds}
        {f : M → ℝ}
        {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {n : Lp ℝ 2 ds},
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n →
        (∫ p in Set.univ, f p ^ 2 ∂dA) ≤ ‖L‖ ^ 2 * ‖w‖ ^ 2 := by
  intro instMetric instContinuous dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  let K : {K : Set M // IsCompact K} := ⟨Set.univ, isCompact_univ⟩
  obtain ⟨L₀, hL₀, hunique⟩ :=
    RiemannianRobinLocalL2.exists_reading
      e g C hb isCompact_univ (fun k _ ↦ hcomponent k)
  refine ⟨L₀, ?_⟩
  intro w f G n hglobal
  obtain ⟨T, hT, hread, _hdiff, _hgradient, _henergy, _hpair, _hgreen⟩ := hglobal
  have hTL₀ : T K = L₀ := hunique (T K) (hT K)
  have hmass := RobinEnergyLocalReading.integral_sq_le
    (I e) dA ds T w f hread K
  simpa only [hTL₀] using hmass

set_option maxHeartbeats 3000000 in
/-- A single geometric constant controls the full physical scalar-plus-gradient
mass of every harmonic Green representative.  Its quantifier precedes the
representative and the boundary datum. -/
theorem exists_fixed_global_scalar_gradient_bound
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (m e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (m e) (b e)
    let ds := boundaryMeasure e C g hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C g hb).1
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {w : RobinEnergyCompletion.Space (I e) dA ds}
        {f : M → ℝ}
        {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {n : Lp ℝ 2 ds},
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n →
        (∫ p in Set.univ, f p ^ 2 ∂dA) +
            (∫ p, ‖G p‖ ^ 2 ∂dA) ≤ B * ‖w‖ ^ 2 := by
  intro instMetric instContinuous dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨L, hL⟩ := exists_fixed_global_reading_bound
    e g C hb hcomponent
  refine ⟨‖L‖ ^ 2 + 1, by positivity, ?_⟩
  intro w f G n hglobal
  have hf := hL hglobal
  have hG :=
    RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal.gradient_energy_le
      e dA ds hglobal
  nlinarith [sq_nonneg ‖w‖]

end SteklovLean.RiemannianRobinGlobalReading

section AxiomCheck

/-- info: 'SteklovLean.RiemannianRobinGlobalReading.exists_fixed_global_reading_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinGlobalReading.exists_fixed_global_reading_bound

/-- info: 'SteklovLean.RiemannianRobinGlobalReading.exists_fixed_global_scalar_gradient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinGlobalReading.exists_fixed_global_scalar_gradient_bound

end AxiomCheck
