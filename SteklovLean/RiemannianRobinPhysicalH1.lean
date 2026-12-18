module

public import SteklovLean.RiemannianRobinC1PhysicalH1
public import SteklovLean.FullChartRobinC1LoadSubspace
public import SteklovLean.DenseBoundedPhysicalLift

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinPhysicalH1
open BoundaryInteriorAtlas
open RiemannianGradient RiemannianGlobalBoundaryMeasure FullChartFiniteBoundaryCover
open FullChartBoundaryPartition RiemannianPhysicalSobolevSpace
open FullChartAffineWeakJet
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e


/-- Full physical L2-to-H1 regularity of the SAME canonical Robin
response. The actual intrinsic geometry constructs the localization and a
bounded linear lift on ALL L2 loads, with its exact physical reading and
uniform squared norm bound. Extension uses density of a linear C1 subspace,
uniqueness through the physical inclusion, and target completeness. -/
theorem exists_uniform_operator
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (b).addHaar b
    let ν := boundaryMeasure e C g hb
    let : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hb).1
    ∃ (N : ℕ) (P : Fin N → Patch I C) (Q : Partition I C P) (scale : ℝ)
      (L : Localization e C g hb P Q scale) (B : ℝ),
      0 ≤ B ∧
      (∀ p ∈ (I).boundary M, ∃ i, p ∈ (P i).region) ∧
      ∃ T : BoundaryL2 e C g hb →L[ℝ] L.Space (s := 1) (by norm_num : (0 : ℝ) ≤ 1),
        (L.physical (s := 1) (by norm_num)).comp T = RobinBoundaryResponse.response I μ ν ∧
        ∀ ρ : BoundaryL2 e C g hb, ‖T ρ‖^2 ≤ B * ‖ρ‖^2 := by
  classical
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨N, P, Q, scale, L, B, hB, hcover, hregular⟩ :=
    RiemannianRobinC1PhysicalH1.exists_uniform_bound e g C hb hcomponent
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  let H1 := L.Space (s := 1) h1
  let physical : H1 →L[ℝ] BoundaryL2 e C g hb := L.physical (s := 1) h1
  have hphysical : Function.Injective physical := L.physical_injective (s := 1) h1
  let S := FullChartRobinC1LoadSubspace.loads e ν
  have hS : Dense (S : Set (Lp ℝ 2 ν)) := FullChartRobinC1LoadSubspace.dense_finite e ν
  have hlift (x : S) : ∃ u : H1,
      physical u = RobinBoundaryResponse.response I μ ν (x : Lp ℝ 2 ν) ∧
      ‖u‖^2 ≤ B * ‖(x : Lp ℝ 2 ν)‖^2 := by
    obtain ⟨ρ, hρ, hρC, he⟩ := x.property
    obtain ⟨u, hu, hn⟩ := hregular ρ hρ hρC
    rw [he] at hu hn
    exact ⟨u, hu, hn⟩
  obtain ⟨T, hT, _⟩ := DenseBoundedPhysicalLift.exists_unique_lift
    (Y := H1) physical hphysical
    (RobinBoundaryResponse.response I μ ν) S hS B hB hlift
  exact ⟨N, P, Q, scale, L, B, hB, hcover, T, hT⟩

end SteklovLean.RiemannianRobinPhysicalH1

/-- info: 'SteklovLean.RiemannianRobinPhysicalH1.exists_uniform_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinPhysicalH1.exists_uniform_operator
