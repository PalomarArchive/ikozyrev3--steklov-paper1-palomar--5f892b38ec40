module

public import SteklovLean.HalfSpaceTotalSourceEnergy
public import SteklovLean.RiemannianPhysicalEnergyComparison
public import SteklovLean.OriginalSelectedEnergyComparison
public import SteklovLean.OriginalBoundaryShiftedEnergyIdentity
public import SteklovLean.HalfSpaceDifferenceFluxEquation
public import SteklovLean.BoundaryShiftedDifferenceEquation
public import SteklovLean.OriginalBoundaryEnergyApproximation
public import SteklovLean.EnergyBoundaryC2Tests
public import SteklovLean.HalfSpaceDoubleDifferenceLimit

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianBoundaryUniformEnergy
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric DirichletEnergySeminorm
open FullChartAffineWeakJet AffineHaarWeakTransport
open InvariantFieldChartLimits
open WeakW12LocalTraceClassical
open HalfSpaceDirichletDifference
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- Uniform localized tangential gradient-difference energy for the same original
physical solution and its first-order approximation. No H2 premise is used. -/
theorem of_physical_solution (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ frontier (range I)) (hzT : z ∈ (extChartAt I c).target) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let ν := Pointwise.riemannianMeasure I (b).addHaar b
    ∃ (δ₀ D κ B C : ℝ) (S : Set E) (U : Set CoordinatePlane)
      (η : CoordinatePlane → ℝ) (χ : E → ℝ),
      0 < δ₀ ∧ 0 < D ∧ 0 < κ ∧ 0 ≤ B ∧ 0 ≤ C ∧
      IsCompact S ∧ S ⊆ (extChartAt I c).target ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ∩ range I ⊆ S ∧
      IsOpen U ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (η =ᶠ[𝓝 (T z)] fun _ ↦ 1) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧
      (∀ x, (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D) ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane, χ ((T).symm x) = 1 ∧
        ∀ i : Fin 2, fderiv ℝ χ ((T).symm x) (b i) = 0) ∧
    ∀ (K : Set M) (_hK : IsCompact K) (ρ : M → ℝ)
      (_hρ : MemLp ρ 2 (ν.restrict K)),
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ (C : Set E), IsCompact C → C ⊆ (extChartAt I c).target →
        ∀ j : Fin 2, MemLp (gradientFieldChartReading I b c G j) 2 ((b).addHaar.restrict C)) →
      (∀ v : Test I ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) = ∫ p in K, ρ p * fn I ν v p ∂ν) →
      ∀ (u : ℕ → Test I ν) (f : M → ℝ),
      MemLp f 2 (ν.restrict ((extChartAt I c).symm '' S)) →
      Tendsto (fun n ↦ (eLpNorm (fun p ↦ fn I ν (u n) p - f p)
        2 (ν.restrict ((extChartAt I c).symm '' S))).toReal) atTop (𝓝 0) →
      (∀ i, Tendsto (fun n ↦ (eLpNorm (fun y ↦
        fderivWithin ℝ (fn I ν (u n) ∘ (extChartAt I c).symm) (range I) y (b i) -
          gradientFieldChartReading I b c G i y) 2 ((b).addHaar.restrict S)).toReal)
          atTop (𝓝 0)) →
      ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
        let V := scalar e c χ z f
        let J := fun i x ↦ χ ((T).symm x) * gradientFieldChartReading I b c G i ((T).symm x) +
          fderiv ℝ χ ((T).symm x) (b i) * f ((extChartAt I c).symm ((T).symm x))
        MemLp V 2 (volume.restrict upperHalfPlane) ∧
        (∀ i, MemLp (J i) 2 (volume.restrict upperHalfPlane)) ∧
        ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
          Integrable (fun x ↦ (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2)
            (volume.restrict upperHalfPlane) ∧
          (∫ x in upperHalfPlane, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2) ≤ N := by
  intro instMetric instContinuous ν
  obtain ⟨δ₀, D, κ, B, C, S, U, η, χ, hδ₀, hD, hκ, hB, hC, hS, hST,
    hχ, hχc, hsχ, hU, hη, hηc, hsη, hone, hnorm, hd, hunit, hphysical⟩ :=
    RiemannianPhysicalEnergyComparison.of_physical_solution e c z g hz hzT
  refine ⟨δ₀, D, κ, B, C, S, U, η, χ, hδ₀, hD, hκ, hB, hC, hS, hST,
    hχ, hχc, hsχ, hU, hη, hηc, hsη, hone, hnorm, hd, hunit, ?_⟩
  intro K hK ρ hρ G hG hphys u f hf ht htd
  let : IsFiniteMeasureOnCompacts ν :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
  obtain ⟨δ, hδ, hδle, A, R, hA, hR, hV, hJ, he⟩ :=
    hphysical K hK ρ hρ G hG hphys u f hf ht htd
  obtain ⟨hV', hJ', hVc, hweak, hzero, htests, hvalue, hfirst⟩ :=
    OriginalBoundaryEnergyApproximation.on_chart e (b).addHaar c χ hχ hχc z hS hST hsχ hz
      u f (gradientFieldChartReading I b c G) hf ht (fun i ↦ ⟨hG S hS hST i, htd i⟩)
  have hc2 (n : ℕ) := EnergyBoundaryC2Tests.scalar_c2 e c hST χ hχ z hsχ hz
    (show ↥(DirichletEnergyTests.tests I) from u n).property.1
  let J := fun i x ↦ χ ((T).symm x) * gradientFieldChartReading I b c G i ((T).symm x) +
    fderiv ℝ χ ((T).symm x) (b i) * f ((extChartAt I c).symm ((T).symm x))
  let N := ((2*B+4*κ^2*D+2*C*D)*(∫ x in upperHalfPlane, ∑ i : Fin 2, (J i x)^2)+
    8*(∫ x in upperHalfPlane, (R x)^2))/κ^2
  refine ⟨δ, max N 1, hδ, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hδle, hV, hJ, ?_⟩
  intro a ha
  have hscalar := (HalfSpaceWeakDifferenceBound.integral_sq
    (fun n ↦ (hc2 n).of_le (by norm_num)) (fun n ↦ (htests n).2.2.2) hV hvalue
    (hfirst 1).1 (hJ 1) (hfirst 1).2 a).2
  have hm := (HalfSpaceTotalSourceEnergy.directional η (hη.of_le (by norm_num))
    hηc J hJ a (tsupport η)).2
  have hs : (∫ x in upperHalfPlane, (difference (scalar e c χ z f) a x)^2) ≤
      (∫ x in upperHalfPlane, ∑ i : Fin 2, (J i x)^2) := hscalar.trans hm
  have hsource := fun ε hε ↦ (HalfSpaceTotalSourceEnergy.source_bound η hη hηc J hc2
    (fun n ↦ (htests n).2.2.2) hV hvalue (hfirst 1).1 hJ (hfirst 1).2
    a D ε hD.le hε (hR.restrict upperHalfPlane) (fun x ↦ (hnorm x).2.2) hd).2
  have hb := HalfSpaceTotalSourceEnergy.absorb hκ hC hD.le hs (he a ha).2 hsource
  exact ⟨(HalfSpaceEnergyIntegration.terms η (hη.of_le (by norm_num)) hηc J A
    (scalar e c χ z f) hJ (fun i ↦ (hA i).restrict upperHalfPlane) hV a).1,
    hb.trans (le_max_left N 1)⟩

end SteklovLean.RiemannianBoundaryUniformEnergy

/-- info: 'SteklovLean.RiemannianBoundaryUniformEnergy.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUniformEnergy.of_physical_solution
