module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryH3
public import SteklovLean.HalfSpaceBoundaryH3FiniteJet

@[expose] public section

/-!
# Physical harmonicity produces a genuine scalar boundary jet

This is the public composition of the geometric boundary `H³` theorem with
the ordered finite-jet interface used by cutoff localization, reflection,
and Sobolev recovery.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJet

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceDirichletOddExtension
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceSymmetricWeakFiniteJet

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "q" => Homeomorph.symm T

/-- A sourced physical weak field has the same ordered scalar boundary jet
through order three whenever the source vanishes on an open coordinate germ
containing the represented boundary point. -/
theorem exists_local_boundaryJets_of_local_source_zero
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    (Ksource : Set M) (hKsource : IsCompact Ksource) (rho : M → ℝ)
    (O : Set CoordinatePlane) (hO : IsOpen O) (hzO : T z ∈ O)
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᶠ[ae volume] (0 : ℝ → ℝ))
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
    MemLp rho 2
      ((Pointwise.riemannianMeasure I (b).addHaar b).restrict Ksource) →
    (∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I (b).addHaar b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p))
        (Pointwise.riemannianMeasure I (b).addHaar b) ∧
      (∫ p, G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I (b).addHaar b) v) p)
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) =
        ∫ p in Ksource, rho p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v p
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) →
    (∀ x ∈ O ∩ upperHalfPlane,
      (Ksource.indicator rho) ((extChartAt I c).symm (q x)) = 0) →
    (∀ x ∈ O ∩ upperHalfPlane,
      q x ∈ (extChartAt I c).target → ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x)) →
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
      ∃ N P : CoordinatePlane → ℝ,
        let K := Metric.closedBall (T z) (r / 4) ∩ upperHalfPlane
        let V := Metric.ball (T z) (r / 4) ∩ openUpperHalfPlane
        ∃ symmetric : SymmetricUpperWeakFiniteJet 3 V,
          (∀ m, m ≤ 3 → ∀ k,
            symmetric.slot m k = symmetricH3Slot f g h
              (fun i ↦ K.indicator (H i)) (K.indicator N)
                (K.indicator P) m k) ∧
            LocalUpperWeakFiniteJet 3 V
              (boundaryJet f g h (fun i ↦ K.indicator (H i))
                (K.indicator N) (K.indicator P)) := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro G hrho Hweak hsourcezero hgeq
  obtain ⟨r, hr, H, hH, hH0, N, hNL, hN, P, hPL, hP⟩ :=
    RiemannianPhysicalHarmonicBoundaryH3.exists_local_four_boundary_derivatives_of_local_source_zero
        e c z metric hz hzb Ksource hKsource rho O hO hzO base hvalue
          hK₀ hz₀ G hrho Hweak hsourcezero hgeq
  let symmetric := symmetricOf_fourBoundaryDerivatives base (T z) r hr H N P
      (fun i ↦ (hH i).1) (fun i ↦ (hH i).2) hNL hN hPL hP
  refine ⟨r, hr, H, N, P, symmetric, ?_, ?_⟩
  · intro m hm k
    rfl
  · exact of_fourBoundaryDerivatives base (T z) r hr H N P
      (fun i ↦ (hH i).1) (fun i ↦ (hH i).2) hH0 hNL hN hPL hP

/-- A physically harmonic Dirichlet field has an actual ordered scalar weak
jet through order three on a boundary half-ball.  The top-order local
representatives are zero-extended only after restriction to the smallest
closed half-ball. -/
theorem exists_local_boundaryJets
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
    (∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I (b).addHaar b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p))
        (Pointwise.riemannianMeasure I (b).addHaar b) ∧
      (∫ p, G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I (b).addHaar b) v) p)
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) = 0) →
    (∀ x ∈ upperHalfPlane,
      q x ∈ (extChartAt I c).target → ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x)) →
    ∃ r : ℝ, 0 < r ∧
      ∃ H : Fin 2 → CoordinatePlane → ℝ,
      ∃ N P : CoordinatePlane → ℝ,
        let K := Metric.closedBall (T z) (r / 4) ∩ upperHalfPlane
        let V := Metric.ball (T z) (r / 4) ∩ openUpperHalfPlane
        ∃ symmetric : SymmetricUpperWeakFiniteJet 3 V,
          (∀ m, m ≤ 3 → ∀ k,
            symmetric.slot m k = symmetricH3Slot f g h
              (fun i ↦ K.indicator (H i)) (K.indicator N)
                (K.indicator P) m k) ∧
            LocalUpperWeakFiniteJet 3 V
              (boundaryJet f g h (fun i ↦ K.indicator (H i))
                (K.indicator N) (K.indicator P)) := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro G Hweak hgeq
  obtain ⟨r, hr, H, hH, hH0, N, hNL, hN, P, hPL, hP⟩ :=
    RiemannianPhysicalHarmonicBoundaryH3.exists_local_four_boundary_derivatives
      e c z metric hz hzb base hvalue hK₀ hz₀ G Hweak hgeq
  let symmetric := symmetricOf_fourBoundaryDerivatives base (T z) r hr H N P
      (fun i ↦ (hH i).1) (fun i ↦ (hH i).2) hNL hN hPL hP
  refine ⟨r, hr, H, N, P, symmetric, ?_, ?_⟩
  · intro m hm k
    rfl
  · exact of_fourBoundaryDerivatives base (T z) r hr H N P
      (fun i ↦ (hH i).1) (fun i ↦ (hH i).2) hH0 hNL hN hPL hP

end SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJet

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJet.exists_local_boundaryJets_of_local_source_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJet.exists_local_boundaryJets_of_local_source_zero

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJet.exists_local_boundaryJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJet.exists_local_boundaryJets

end AxiomCheck
