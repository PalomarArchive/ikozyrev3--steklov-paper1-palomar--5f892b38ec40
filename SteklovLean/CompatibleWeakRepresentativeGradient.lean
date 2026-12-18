module

public import SteklovLean.CompatibleWeakLaplacian

@[expose] public section

/-! # Original weak gradients do not depend on the completed representative
Equality in the old completion determines the scalar L2 class. Existing weak
uniqueness then identifies the original covectors almost everywhere. Positive
weights transfer this equality to the original physical Riemannian measure.
The raw seminormed carrier is not claimed to inject into its completion.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.CompatibleWeakRepresentativeGradient
open InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas BoundaryWeakScalarClasses CompatibleWeakLaplacian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)

/-- Representatives of the same completed element have the same original
scalar weighted L2 reading. No pointwise equality of representatives is asserted. -/
theorem scalar_eq_ae_of_coe_eq
    (u v : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)
    (h : (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = v) :
    (InvariantWeakW22T.raw I μ b u.1).fn =ᵐ[MS.mu0 I μ b rho δ]
      (InvariantWeakW22T.raw I μ b v.1).fn := by
  have hu := completedValueToW02_coe_ae I μ b C F rho δ hE u
  have hv := completedValueToW02_coe_ae I μ b C F rho δ hE v
  rw [h] at hu
  exact hu.symm.trans hv

/-- The original physical covector is independent of the completed
representative almost everywhere in the old Riemannian measure itself. -/
theorem gradient_eq_ae_of_coe_eq (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (u v : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)
    (h : (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = v) :
    ∀ᵐ p ∂Pointwise.riemannianMeasure I μ b,
      (InvariantWeakW22T.raw I μ b u.1).gradient p =
        (InvariantWeakW22T.raw I μ b v.1).gradient p := by
  have hg := gradient_eq_ae_of_fn_ae_eq I μ b C hrho hpos
    (InvariantWeakW22T.data I μ b u.1) (InvariantWeakW22T.data I μ b v.1)
    (scalar_eq_ae_of_coe_eq I μ b C F rho δ hE u v h)
  exact (withDensity_absolutelyContinuous'
    (Pointwise.measurable_wt hrho (2 * δ + 2)).aemeasurable
    (Eventually.of_forall fun p ↦ (Pointwise.wt_pos (hpos p) (2 * δ + 2)).ne')).ae_le hg

end SteklovLean.CompatibleWeakRepresentativeGradient

/-- info: 'SteklovLean.CompatibleWeakRepresentativeGradient.scalar_eq_ae_of_coe_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakRepresentativeGradient.scalar_eq_ae_of_coe_eq

/-- info: 'SteklovLean.CompatibleWeakRepresentativeGradient.gradient_eq_ae_of_coe_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakRepresentativeGradient.gradient_eq_ae_of_coe_eq
