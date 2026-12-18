module

public import SteklovLean.FullChartSmoothCoordinateJet
public import SteklovLean.FullChartH32PoissonPlateauPush
public import SteklovLean.SmoothCompactInducedHessianFields

@[expose] public section

/-!
# Coordinate jets of the genuine finite Poisson carriers

The compact smooth surface Poisson lift defines a genuine compatible weak `W²,²` carrier.
This module identifies all seven slots of that carrier's physical boundary-chart jet with the
one-sided jet of the coordinate plateau product used in the quantitative estimates.
-/

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartPoissonCarrierCoordinateJet

open InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartAffineWeakJet FullChartBoundaryDensity HalfSpaceW22Extension
open HalfSpaceWithinGreen HalfSpacePlateauJetMultiplier
open FullChartSmoothCoordinateJet FullChartH32PoissonPlateauPush
open FullChartBoundaryPartition FullChartH32PoissonApproximation
open FiniteCircleSobolevSynthesis
open FinitePoissonClassicalJet FinitePoissonPlateauCompactEnergy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

/-- Pointwise identification of all seven coordinate readings with a one-sided scalar jet. -/
def CoordinateJetMatchesWithin
    (J : Lp ℝ 2 (volume : Measure CoordinatePlane) ×
      (Fin 2 → Lp ℝ 2 (volume : Measure CoordinatePlane)) ×
      (Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure CoordinatePlane)))
    (v : CoordinatePlane → ℝ) : Prop :=
  ∀ᵐ q ∂(volume.restrict upperHalfPlane),
    J.1 q = (withinJet v q).value ∧
    (∀ k, J.2.1 k q = (withinJet v q).first k) ∧
    ∀ k l, J.2.2 k l q = (withinJet v q).second k l

/-- The canonical induced-Hessian carrier for one plateau-localized Poisson mode. -/
def weakSurfacePlateauPoisson {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :=
  SmoothCompactInducedHessianFields.ofSmoothCompact
    ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) μ rho δ hE hrho hpos
    F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e))
    (surfacePlateauLocalPoisson e C P Q R ha scale g N i)
    (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i)
    (surfacePlateauLocalPoisson_compactSupport e C P Q R ha scale g N i)

/-- Any genuine compatible carrier whose scalar is the plateau-localized finite Poisson
field has all seven physical coordinate slots equal almost everywhere to the controlled plateau
product jet.  `weakSurfacePlateauPoisson` supplies the canonical induced-Hessian carrier. -/
theorem coordinateJet_surfacePlateauLocalPoisson_ae
    [RiemannianBundle (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
    {a : ℝ} (ha : 0 < a) (scale : ℝ) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r)
    (u : CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) F
      (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    (hufn : (InvariantWeakW22T.raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ
      (halfSpaceBasis e) u.1).fn =
        surfacePlateauLocalPoisson e C P Q R ha scale g N i) :
    CoordinateJetMatchesWithin
      (coordinateJet e μ C F rho δ hE hrho hpos (P i).chartIndex
        (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
        (P i).smooth_cutoff (P i).modelPoint
        (u : UniformSpace.Completion (CompatibleWeakW22
          ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) F
          (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)))
      (scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
        (unscaledFinitePoisson ha g N i)) := by
  have hjet := coordinateJet_coe_ae_withinJet e μ C F rho δ hE hrho hpos (P i)
    (u := u) (f := surfacePlateauLocalPoisson e C P Q R ha scale g N i) hufn
    (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i)
  filter_upwards [hjet, ae_restrict_mem measurableSet_upperHalfPlane] with q hq hqupper
  have heq := withinJet_scalar_surfacePlateauLocalPoisson
    e C P Q R ha scale g N i hqupper
  rw [heq] at hq
  exact hq

/-- info: 'SteklovLean.FullChartPoissonCarrierCoordinateJet.coordinateJet_surfacePlateauLocalPoisson_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateJet_surfacePlateauLocalPoisson_ae

end SteklovLean.FullChartPoissonCarrierCoordinateJet
