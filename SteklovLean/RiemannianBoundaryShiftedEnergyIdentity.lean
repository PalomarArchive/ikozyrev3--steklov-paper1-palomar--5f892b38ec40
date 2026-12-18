module

public import SteklovLean.HalfSpaceDifferenceFluxEquation
public import SteklovLean.RiemannianBoundaryShiftedDifferenceEquation
public import SteklovLean.OriginalBoundaryEnergyApproximation
public import SteklovLean.EnergyBoundaryC2Tests
public import SteklovLean.HalfSpaceDoubleDifferenceLimit

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianBoundaryShiftedEnergyIdentity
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

/-- The signed flux energy identity for the SAME original physical scalar and covector.
The original L2 load remains undifferentiated; no uniform estimate is asserted. -/
theorem of_physical_solution (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (K : Set M) (hK : IsCompact K) (ρ : M → ℝ) (hz : z ∈ frontier (range I)) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let ν := Pointwise.riemannianMeasure I (b).addHaar b
    MemLp ρ 2 (ν.restrict K) →
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ (C : Set E), IsCompact C → C ⊆ (extChartAt I c).target →
        ∀ j : Fin 2, MemLp (gradientFieldChartReading I b c G j) 2 ((b).addHaar.restrict C)) →
      (∀ v : Test I ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) = ∫ p in K, ρ p * fn I ν v p ∂ν) →
      ∀ (χ : E → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∀ (B : Set E), IsCompact B → B ⊆ (extChartAt I c).target →
      tsupport χ ∩ range I ⊆ B →
      ∀ (u : ℕ → Test I ν) (f : M → ℝ),
      MemLp f 2 (ν.restrict ((extChartAt I c).symm '' B)) →
      Tendsto (fun n ↦ (eLpNorm (fun p ↦ fn I ν (u n) p - f p)
        2 (ν.restrict ((extChartAt I c).symm '' B))).toReal) atTop (𝓝 0) →
      (∀ i, Tendsto (fun n ↦ (eLpNorm (fun y ↦
        fderivWithin ℝ (fn I ν (u n) ∘ (extChartAt I c).symm) (range I) y (b i) -
          gradientFieldChartReading I b c G i y) 2 ((b).addHaar.restrict B)).toReal)
          atTop (𝓝 0)) →
      ∀ (η : CoordinatePlane → ℝ), ContDiff ℝ 2 η → HasCompactSupport η →
        ∀ U : Set CoordinatePlane, IsOpen U → tsupport η ∩ upperHalfPlane ⊆ U →
        (∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target) →
        ∃ δ : ℝ, 0 < δ ∧ ∃ (C : Set E) (ψ : E → ℝ),
          IsCompact C ∧ C ⊆ (extChartAt I c).target ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
          tsupport ψ ∩ range I ⊆ C ∧
          let A := fun i ↦ (C.indicator (fun y ↦ ψ y * RiemannianWeakFluxL2.flux I b c G i y)) ∘ (T).symm
          let R := (C.indicator (fun y ↦ ψ y * (RiemannianChartArea.area I b c ((extChartAt I c).symm y) *
            (K.indicator ρ) ((extChartAt I c).symm y)))) ∘ (T).symm
          (∀ i, MemLp (A i) 2 volume) ∧ MemLp R 2 volume ∧
          (∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
            ∀ i, A i x = RiemannianWeakFluxL2.flux I b c G i ((T).symm x) ∧
              difference (A i) a x = difference
                (fun y ↦ RiemannianWeakFluxL2.flux I b c G i ((T).symm y)) a x) ∧
          let V := scalar e c χ z f
          let J := fun i x ↦ χ ((T).symm x) * gradientFieldChartReading I b c G i ((T).symm x) +
            fderiv ℝ χ ((T).symm x) (b i) * f ((extChartAt I c).symm ((T).symm x))
          ∀ a : ℝ, ‖boundaryPoint (-a)‖ < δ →
            let Q := difference (fun x ↦ (η x)^2 * difference V a x) (-a)
            let W := fun i x ↦ (η x)^2 * difference (J i) a x +
              fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i) * difference V a x
            Integrable (fun x ↦ ∑ i : Fin 2, difference (A i) a x * W i x) (volume.restrict upperHalfPlane) ∧
            Integrable (fun x ↦ R x * Q x) (volume.restrict upperHalfPlane) ∧
            (∫ x in upperHalfPlane, ∑ i : Fin 2, difference (A i) a x * W i x) =
              -(∫ x in upperHalfPlane, R x * Q x) := by
  intro instMetric instContinuous ν hρ G hG hphys χ hχ hχc B hB hBT hsχ u f hf ht htd
    η hη hηc U hU hηU hchart
  let : IsFiniteMeasureOnCompacts ν :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
  obtain ⟨hV, hJ, hVc, hweak, hzero, htests, hvalue, hfirst⟩ :=
    OriginalBoundaryEnergyApproximation.on_chart e (b).addHaar c χ hχ hχc z hB hBT hsχ hz
      u f (gradientFieldChartReading I b c G) hf ht (fun i ↦ ⟨hG B hB hBT i, htd i⟩)
  obtain ⟨δ, hδ, C, ψ, hC, hCT, hψ, hψc, hsψ, hA, hR, hshift, heq⟩ :=
    RiemannianBoundaryShiftedDifferenceEquation.of_physical_solution e c z g K hK ρ hz hρ G hG hphys
      η hη hηc U hU hηU hchart
  refine ⟨δ, hδ, C, ψ, hC, hCT, hψ, hψc, hsψ, hA, hR, hshift, ?_⟩
  intro V J a ha
  have hc2 (n : ℕ) := EnergyBoundaryC2Tests.scalar_c2 e c hBT χ hχ z hsχ hz
    (show ↥(DirichletEnergyTests.tests I) from u n).property.1
  have hlim := HalfSpaceDoubleDifferenceLimit.equation _ _
    (fun i ↦ (hA i).restrict upperHalfPlane) (hR.restrict upperHalfPlane)
    η hη hηc hc2 (fun n ↦ (htests n).2.1) (fun n ↦ (htests n).2.2.2)
    hV hJ hvalue (fun i ↦ (hfirst i).2) a
    (fun n ↦ (heq _ (hc2 n) (htests n).2.1 (htests n).2.2.1 a ha).2.2)

  have hηsq : HasCompactSupport (fun x ↦ (η x)^2) := by
    have hh := hηc.mul_left (f := η)
    change HasCompactSupport (fun x ↦ η x * η x) at hh
    simpa only [pow_two] using hh
  exact HalfSpaceDifferenceFluxEquation.cutoff _ _ V J
    (fun i ↦ (hA i).restrict upperHalfPlane) (hR.restrict upperHalfPlane) hV hJ
    (fun x ↦ (η x)^2) ((hη.pow 2).of_le (by norm_num)) hηsq a hlim.2.2

end SteklovLean.RiemannianBoundaryShiftedEnergyIdentity

/-- info: 'SteklovLean.RiemannianBoundaryShiftedEnergyIdentity.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryShiftedEnergyIdentity.of_physical_solution
