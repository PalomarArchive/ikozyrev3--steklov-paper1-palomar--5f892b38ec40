module

public import SteklovLean.SmoothCompactRiemannianHessianFields
public import SteklovLean.RiemannianSmoothChartFlux

@[expose] public section

/-! # Laplacian reading of canonical smooth intrinsic carriers

The choice-free weak trace-Hessian of a canonical smooth carrier is the
classical intrinsic Laplacian of its scalar representative.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.SmoothCompactRiemannianLaplacian

open GenuineWeakW22 InvariantWeakW22 InvariantWeakLaplacian
open IntrinsicHessianTrace SmoothCompactRiemannianHessianFields

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Pointwise, the weak trace stored by the canonical smooth carrier is the
classical metric trace of its covariant Hessian. -/
theorem weakTrace_raw_eq_laplacian
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hfc : HasCompactSupport f) (p : M) :
    weakIntrinsicHessianTrace I A
        (InvariantWeakW22T.raw I mu b
          (ofSmoothCompact I mu b rho delta hE hrho hpos A f hf hfc).1) p =
      RiemannianSmoothChartFlux.laplacianField I f p := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  change intrinsicTrace (intrinsicHessianField I f p) =
    RiemannianSmoothChartFlux.laplacianField I f p
  unfold RiemannianSmoothChartFlux.laplacianField
  rw [congrFun (intrinsicHessianField_eq_chartField I hf) p]

/-- The `L²` trace-Hessian class of a canonical smooth compact carrier has
the literal intrinsic Laplacian as an a.e. representative. -/
theorem traceToW02_ofSmoothCompact_ae
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hfc : HasCompactSupport f) :
    ((show Lp ℝ 2 (MS.mu0 I mu b rho (delta + 2)) from
      RiemannianCompatibleWeakW22.traceToW02 I mu b rho delta hE A
        (ofSmoothCompact I mu b rho delta hE hrho hpos A f hf hfc)) : M → ℝ)
      =ᵐ[MS.mu0 I mu b rho (delta + 2)]
      RiemannianSmoothChartFlux.laplacianField I f := by
  let u := ofSmoothCompact I mu b rho delta hE hrho hpos A f hf hfc
  let t := invariantWeakTrace_memLp_two I mu b rho delta hE A u.1
  have ht : MemLp (weakIntrinsicHessianTrace I A
      (InvariantWeakW22T.raw I mu b u.1)) 2 (MS.mu0 I mu b rho (delta + 2)) := by
    simpa only [MS.mu2_eq_mu0_shift_two I mu b rho delta] using t
  change ((ht.toLp _ : W02 I mu b rho (delta + 2)) : M → ℝ) =ᵐ[_] _
  filter_upwards [ht.coeFn_toLp] with p hp
  rw [hp]
  exact weakTrace_raw_eq_laplacian I mu b rho delta hE hrho hpos A hf hfc p

end SteklovLean.SmoothCompactRiemannianLaplacian

/-- info: 'SteklovLean.SmoothCompactRiemannianLaplacian.weakTrace_raw_eq_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactRiemannianLaplacian.weakTrace_raw_eq_laplacian

/-- info: 'SteklovLean.SmoothCompactRiemannianLaplacian.traceToW02_ofSmoothCompact_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactRiemannianLaplacian.traceToW02_ofSmoothCompact_ae
