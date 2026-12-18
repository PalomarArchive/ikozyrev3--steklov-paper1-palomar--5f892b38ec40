module

public import SteklovLean.CompatibleHarmonicPhysicalC1
public import SteklovLean.PhysicalC1Patching
public import SteklovLean.MeasureFinite
public import SteklovLean.CompatibleWeakClassicalGradient

@[expose] public section

/-! # A global interior C1 representative of each original harmonic class

The physical measure has proved full support. Local representatives therefore
agree on overlaps and glue; the original boundary-null theorem yields scalar
a.e. equality for the full original value measure. No boundary C1 claim is made.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.CompatibleHarmonicGlobalC1
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ClosableManifold BoundaryInteriorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : CountableChartCover (M := M) I)

/-- Every original completed harmonic class has a global scalar representative
which is C1 on the physical interior and agrees in the original full value measure. -/
theorem exists_global (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
      CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x = 0 →
      ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M) ∧
        (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
          CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x) =ᵐ[MS.mu0 I μ b rho δ] f := by
  intro g instMetric instContinuous x hxzero
  let _ : Measure.IsOpenPosMeasure (MS.mu0 I μ b rho δ) :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_withDensity_wt I μ b hrho hpos (2 * δ)
  obtain ⟨f, hf, he⟩ := PhysicalC1Patching.exists_global I (MS.mu0 I μ b rho δ)
    (U := I.interior M)
    (s := (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
      CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)) (by
        intro p hp
        obtain ⟨S, hS, hpS, hSU, hrep⟩ := CompatibleHarmonicPhysicalC1.exists_local
          I μ b F rho δ hE C hrho hpos hminimal hp
        obtain ⟨r, hr, hae⟩ := hrep x hxzero
        exact ⟨S, hS, hpS, hSU, r, hr, (ae_restrict_iff' hS.measurableSet).mpr hae⟩)
  refine ⟨f, hf, ?_⟩
  filter_upwards [ae_imp_of_ae_restrict he,
    BoundaryInteriorAtlas.ae_isInteriorPoint I μ b (Pointwise.wt rho (2 * δ))] with q hq hi
  exact hq hi


/-- The same construction identifies the actual original raw scalar and
intrinsic weak covector with one C1 interior representative, in both original gradient measures. -/
theorem exists_global_raw (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
      CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I)
        (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = 0 →
      ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M) ∧
        (InvariantWeakW22T.raw I μ b u.1).fn =ᵐ[MS.mu0 I μ b rho δ] f ∧
        (∀ᵐ p ∂MS.mu1 I μ b rho δ, (InvariantWeakW22T.raw I μ b u.1).gradient p = mvfderiv I f p) ∧
        ∀ᵐ p ∂Pointwise.riemannianMeasure I μ b,
          (InvariantWeakW22T.raw I μ b u.1).gradient p = mvfderiv I f p := by
  intro g instMetric instContinuous u huzero
  obtain ⟨f, hf, he⟩ := exists_global I μ b F rho δ hE C hrho hpos hminimal u huzero
  have hraw := (CompatibleWeakLaplacian.completedValueToW02_coe_ae I μ b C F rho δ hE u).symm.trans he
  have hfn : ∀ᵐ p ∂MS.mu0 I μ b rho δ,
      p ∈ I.interior M → (InvariantWeakW22T.raw I μ b u.1).fn p = f p :=
    hraw.mono fun _ h _ ↦ h
  have hO : IsOpen (I.interior M) := I.isOpen_interior (n := ∞) (by simp)
  have hw := CompatibleWeakClassicalGradient.gradient_eq_classical_weighted
    I μ b C hrho.measurable hpos (InvariantWeakW22T.data I μ b u.1) hO hf hfn
  have hp := CompatibleWeakClassicalGradient.gradient_eq_classical
    I μ b C hrho.measurable hpos (InvariantWeakW22T.data I μ b u.1) hO hf hfn
  refine ⟨f, hf, hraw, ?_, ?_⟩
  · filter_upwards [hw, BoundaryInteriorAtlas.ae_isInteriorPoint I μ b
      (Pointwise.wt rho (2 * δ + 2))] with p hp hi
    exact hp hi
  · have hi : ∀ᵐ p : M ∂Pointwise.riemannianMeasure I μ b, I.IsInteriorPoint p := by
      simpa only [withDensity_const, one_smul] using
        BoundaryInteriorAtlas.ae_isInteriorPoint I μ b (fun _ : M ↦ (1 : ℝ≥0∞))
    filter_upwards [hp, hi] with p hp hi
    exact hp hi

end SteklovLean.CompatibleHarmonicGlobalC1

/-- info: 'SteklovLean.CompatibleHarmonicGlobalC1.exists_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicGlobalC1.exists_global

/-- info: 'SteklovLean.CompatibleHarmonicGlobalC1.exists_global_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicGlobalC1.exists_global_raw
