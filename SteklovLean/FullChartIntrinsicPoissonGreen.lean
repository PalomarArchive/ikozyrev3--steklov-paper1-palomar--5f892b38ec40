module

public import SteklovLean.FullChartIntrinsicSmoothGreen
public import SteklovLean.FullChartIntrinsicCoreGreen
public import SteklovLean.FullChartH32PoissonPlateauPush

@[expose] public section

/-! # Intrinsic Green identity for the concrete local Poisson fields

This instantiates the one-sided intrinsic Green formula with the actual
plateau-supported finite Poisson field used in the boundary construction.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicPoissonGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartAffineWeakJet AffineHaarWeakTransport
open FullChartBoundaryPartition FullChartH32PoissonApproximation
open FullChartH32PoissonPlateauPush FullChartSmoothBoundaryScalar
open FullChartIntrinsicC1FluxCoefficients FullChartIntrinsicSmoothGreen
open FullChartIntrinsicCoreGreen
open HalfSpaceW22Extension HalfSpaceWithinGreen

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : FullChartBoundaryPartition.Plateau Q)
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- The concrete plateau-supported finite Poisson field satisfies intrinsic
Green against every compactly localized zero-Dirichlet manifold test. -/
theorem green_surfacePlateauLocalPoisson_zeroBoundary
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    {v : M → ℝ}
    (hv : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 v)
    (hvzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → v p = 0) :
    let u := surfacePlateauLocalPoisson e C P Q R ha scale g N i
    let A := coefficient e C (P i)
    (∫ x, ∑ k, ∑ l,
        A k l x * withinPartial (scalar e C (P i) u) l x *
          withinPartial (scalar e C (P i) v) k x
        ∂(volume.restrict upperHalfPlane)) =
      -∫ x, ∑ k, ∑ l,
        (A k l x * withinPartial (withinPartial (scalar e C (P i) u) l) k x +
          withinPartial (A k l) k x * withinPartial (scalar e C (P i) u) l x) *
            scalar e C (P i) v x
        ∂(volume.restrict upperHalfPlane) := by
  dsimp only
  exact green_localized_zeroBoundary e C (P i)
    (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i) hv hvzero

/-- For a zero-boundary test supported in the physical patch core, the
right-hand side of the concrete Poisson Green identity is the area-weighted
intrinsic Laplacian, with no remaining localized coefficient derivatives. -/
theorem green_surfacePlateauLocalPoisson_core
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    {v : M → ℝ}
    (hv : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 v)
    (hvzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → v p = 0)
    (hvS : tsupport v ⊆ (P i).core) :
    let I := (𝓡∂ 2).transContinuousLinearEquiv e
    let b := halfSpaceBasis e
    let c := C.centres (P i).chartIndex
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let u := surfacePlateauLocalPoisson e C P Q R ha scale g N i
    let A := coefficient e C (P i)
    (∫ x, ∑ k, ∑ l,
        A k l x * withinPartial (scalar e C (P i) u) l x *
          withinPartial (scalar e C (P i) v) k x
        ∂(volume.restrict upperHalfPlane)) =
      -∫ x, (RiemannianChartArea.area I b c
          ((extChartAt I c).symm (T.symm x)) *
        RiemannianSmoothChartFlux.laplacianField I u
          ((extChartAt I c).symm (T.symm x))) * scalar e C (P i) v x
        ∂(volume.restrict upperHalfPlane) := by
  dsimp only
  rw [green_surfacePlateauLocalPoisson_zeroBoundary e C P Q R ha scale g N i hv hvzero]
  have hbulk := integral_bulk_mul_scalar_eq_laplacian e C (P i)
    (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i) hvS
  simpa only [Finset.sum_mul] using congrArg Neg.neg hbulk

/-- The concrete local Poisson Green identity with a core-supported test,
now written with the genuine physical Riemannian area measure. -/
theorem green_surfacePlateauLocalPoisson_physical
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    {v : M → ℝ}
    (hv : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 v)
    (hvzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → v p = 0)
    (hvS : tsupport v ⊆ (P i).core) :
    let I := (𝓡∂ 2).transContinuousLinearEquiv e
    let u := surfacePlateauLocalPoisson e C P Q R ha scale g N i
    let A := coefficient e C (P i)
    (∫ x, ∑ k, ∑ l,
        A k l x * withinPartial (scalar e C (P i) u) l x *
          withinPartial (scalar e C (P i) v) k x
        ∂(volume.restrict upperHalfPlane)) =
      -∫ q, RiemannianSmoothChartFlux.laplacianField I u q * v q
        ∂((Pointwise.riemannianMeasure I
          (halfSpaceBasis e).addHaar (halfSpaceBasis e)).restrict
            (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source) := by
  dsimp only
  rw [green_surfacePlateauLocalPoisson_core e C P Q R ha scale g N i
    hv hvzero hvS]
  rw [integral_laplacian_scalar_eq_physical e C (P i) hvS]

end SteklovLean.FullChartIntrinsicPoissonGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.FullChartIntrinsicPoissonGreen.green_surfacePlateauLocalPoisson_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicPoissonGreen.green_surfacePlateauLocalPoisson_zeroBoundary

/-- info: 'SteklovLean.FullChartIntrinsicPoissonGreen.green_surfacePlateauLocalPoisson_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicPoissonGreen.green_surfacePlateauLocalPoisson_core

/-- info: 'SteklovLean.FullChartIntrinsicPoissonGreen.green_surfacePlateauLocalPoisson_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicPoissonGreen.green_surfacePlateauLocalPoisson_physical
