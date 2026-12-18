module

public import SteklovLean.RiemannianBoundaryDifferenceWeakEquation
public import SteklovLean.RiemannianBoundaryShiftedFluxLocalization
public import SteklovLean.HalfSpaceTestLocalization
public import SteklovLean.HalfSpaceDifferenceSupport
public import SteklovLean.HalfSpaceLiftDerivative
public import SteklovLean.AffineRestrictedIntegration

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianBoundaryShiftedDifferenceEquation
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric DirichletEnergySeminorm
open FullChartAffineWeakJet AffineHaarWeakTransport
open InvariantFieldChartLimits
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

/-- The original weak equation holds on the whole half-plane with ONE
constructed L2 flux and load for all sufficiently small difference tests. -/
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
          ∀ (f : CoordinatePlane → ℝ), ContDiffOn ℝ 2 f upperHalfPlane → HasCompactSupport f →
            (∀ t, f (boundaryPoint t) = 0) → ∀ a : ℝ, ‖boundaryPoint (-a)‖ < δ →
            let φ := difference (fun x ↦ (η x)^2 * difference f a x) (-a)
            Integrable (fun x ↦ ∑ i : Fin 2, A i x * withinPartial φ i x) (volume.restrict upperHalfPlane) ∧
            Integrable (fun x ↦ R x * φ x) (volume.restrict upperHalfPlane) ∧
            (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * withinPartial φ i x) =
              ∫ x in upperHalfPlane, R x * φ x := by
  intro instMetric instContinuous ν hρ G hG hphys η hη hηc U hU hηU hchart
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨δ₁, hδ₁, C, ψ, hC, hCT, hψ, hψc, hsψ, hA, hR, hshift, hread⟩ :=
    RiemannianBoundaryShiftedFluxLocalization.exists_localization e c z G hG hK hρ hz hηc hU hηU hchart
  obtain ⟨δ₂, hδ₂, heq⟩ := RiemannianBoundaryDifferenceWeakEquation.of_physical_solution
    e c z g K hK ρ hz hρ G hphys η hη hηc U hU hηU hchart
  obtain ⟨δ₃, hδ₃, hsupp⟩ := HalfSpaceDifferenceSupport.small_cutoff hηc hU hηU
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), C, ψ, hC, hCT, hψ, hψc, hsψ, hA, hR,
    (fun x hx a ha i ↦ hshift x hx a (ha.trans_le (min_le_left δ₁ (min δ₂ δ₃))) i), ?_⟩
  intro f hf hfc hf0 a ha
  have ha₁ := ha.trans_le (min_le_left δ₁ (min δ₂ δ₃))
  have ha₂ := ha.trans_le ((min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃))
  have ha₃ := ha.trans_le ((min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃))
  let φ := difference (fun x ↦ (η x)^2 * difference f a x) (-a)
  let D := T '' (extChartAt I c).target
  let A0 := fun i x ↦ RiemannianWeakFluxL2.flux I b c G i ((T).symm x)
  let R0 := fun x ↦ RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm x)) *
    (K.indicator ρ) ((extChartAt I c).symm ((T).symm x))
  have ht := test_admissible (hf.of_le (by norm_num)) hfc hf0 η (hη.of_le (by norm_num)) a
  have hD : MeasurableSet D := (T).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_extChartAt_target c)
  have hDU : D ⊆ upperHalfPlane := by
    rintro _ ⟨y, hy, rfl⟩
    exact HalfSpaceEnergyLift.center_mem_upper e z hz (extChartAt_target_subset_range c hy)
  have hsD : tsupport φ ∩ upperHalfPlane ⊆ D := by
    intro x hx
    refine ⟨(T).symm x, ?_, (T).apply_symm_apply x⟩
    apply hchart _ (FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hx.2)
    simpa only [Homeomorph.apply_symm_apply] using hsupp f a ha₃ hx
  have hraw : (∫ x in D, ∑ i : Fin 2, A0 i x * withinPartial φ i x) =
      ∫ x in D, R0 x * φ x := by
    simpa only [A0, R0, RiemannianWeakFluxL2.contraction] using (heq f hf hfc hf0 a ha₂).2.2
  exact HalfSpaceTestLocalization.equation ht.1 ht.2.1 hD hDU hsD A0 _ R0 _
    (fun i x hx ↦ ((hread f a ha₁ x hx).1 i).symm)
    (fun x hx ↦ (hread f a ha₁ x hx).2.symm)
    (fun i ↦ (hA i).restrict upperHalfPlane) (hR.restrict upperHalfPlane) hraw

end SteklovLean.RiemannianBoundaryShiftedDifferenceEquation

/-- info: 'SteklovLean.RiemannianBoundaryShiftedDifferenceEquation.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryShiftedDifferenceEquation.of_physical_solution
