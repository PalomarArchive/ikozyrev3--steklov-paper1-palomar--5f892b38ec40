module

public import SteklovLean.CompactEnergyControl
public import SteklovLean.DirichletEnergyTests
public import SteklovLean.CompactCoverIntegral
public import SteklovLean.BoundaryGlobalEnergyControl
public import SteklovLean.InteriorRectangleNeighborhood
public import Mathlib.Topology.Connected.Clopen
public import SteklovLean.InteriorOpenOverlapEstimate
public import SteklovLean.InteriorPhysicalMeasureOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.DirichletEnergyDefinite
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Zero total original energy forces every original compactly supported
zero-boundary C2 test to vanish identically, provided its components meet the
original boundary. This proves definiteness rather than assuming it. -/
theorem eq_zero (F : C2Immersion (M := M) I)
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hs : HasCompactSupport f)
    (hz : ∀ x ∈ (I).boundary M, f x = 0) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    (∫ x, ‖ContGrad.grad I f x‖^2 ∂μ) = 0 → f = 0 := by
  intro g instMetric instContinuous μ henergy
  letI : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  letI : Measure.IsOpenPosMeasure μ := isOpenPosMeasure_riemannianMeasure_of_manifold (M := M) I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  obtain ⟨C,hC,hbound⟩ := CompactEnergyControl.exists_bound e F hs (fun k _ ↦ hcomponent k)
  have H := hbound f hf hs hz
  rw [henergy,mul_zero] at H
  have houtside : ∀ x, x ∉ tsupport f → (f x)^2 = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport hx]
    norm_num
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero houtside] at H
  have hsupport : HasCompactSupport (fun x ↦ (f x)^2) :=
    hs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx ↦ by
        by_contra hn
        exact hx (houtside x hn)) (isClosed_tsupport f))
  have hi : Integrable (fun x ↦ (f x)^2) μ :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport hsupport
  have hzero : (∫ x, (f x)^2 ∂μ) = 0 := le_antisymm H (integral_nonneg (fun x ↦ sq_nonneg _))
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x)) hi).mp hzero
  apply MeasureTheory.Measure.eq_of_ae_eq (μ := μ) _ hf.continuous continuous_const
  filter_upwards [hae] with x hx
  exact sq_eq_zero_iff.mp hx

/-- Every nonzero original Dirichlet test has strictly positive total energy. -/
theorem energy_pos (F : C2Immersion (M := M) I)
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hs : HasCompactSupport f)
    (hz : ∀ x ∈ (I).boundary M, f x = 0) (hne : f ≠ 0) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    0 < ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ := by
  intro g instMetric instContinuous μ
  have hnonneg : 0 ≤ ∫ x, ‖ContGrad.grad I f x‖^2 ∂μ := integral_nonneg (fun x ↦ sq_nonneg _)
  apply lt_of_le_of_ne hnonneg
  intro he
  exact hne (eq_zero e F hcomponent f hf hs hz he.symm)

end SteklovLean.DirichletEnergyDefinite

/-- info: 'SteklovLean.DirichletEnergyDefinite.eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyDefinite.eq_zero

/-- info: 'SteklovLean.DirichletEnergyDefinite.energy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergyDefinite.energy_pos
