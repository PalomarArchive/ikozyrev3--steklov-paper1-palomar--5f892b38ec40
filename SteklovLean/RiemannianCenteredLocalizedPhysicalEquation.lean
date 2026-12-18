module

public import SteklovLean.RiemannianCenteredInteriorPhysicalEquation

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianCenteredLocalizedPhysicalEquation
open RiemannianChartArea RiemannianChartFlux DirichletEnergySeminorm
open FullChartAffineWeakJet AffineHaarWeakTransport InvariantFieldChartLimits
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

/-- The intrinsic centered Poisson equation expressed through localized
Leibniz readings on a region where the scalar cutoff is one. -/
theorem localized
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (K : Set M) (hK : IsCompact K) (ρ : M → ℝ) (hz : z ∈ frontier (range I)) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let ν := Pointwise.riemannianMeasure I (b).addHaar b
    MemLp ρ 2 (ν.restrict K) →
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : Test I ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) =
          ∫ p in K, ρ p * fn I ν v p ∂ν) →
      ∀ (χ : E → ℝ) (f : M → ℝ) (V : Set CoordinatePlane),
        (∀ x ∈ V, χ ((T).symm x) = 1 ∧
          ∀ i : Fin 2, fderiv ℝ χ ((T).symm x) (b i) = 0) →
        let J := fun j x ↦ χ ((T).symm x) *
            gradientFieldChartReading I b c G j ((T).symm x) +
          fderiv ℝ χ ((T).symm x) (b j) *
            f ((extChartAt I c).symm ((T).symm x))
        ∀ (φ : CoordinatePlane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ V →
          tsupport φ ⊆ (T '' (extChartAt I c).target) ∩ openUpperHalfPlane →
          (∫ x, ∑ i : Fin 2, (∑ j : Fin 2,
            fluxCoeff I b c i j ((extChartAt I c).symm ((T).symm x))*J j x) *
            fderiv ℝ φ x (coordinateAxis i)) =
          ∫ x, (area I b c ((extChartAt I c).symm ((T).symm x)) *
            (K.indicator ρ) ((extChartAt I c).symm ((T).symm x))) * φ x := by
  intro instMetric instContinuous ν hρ G hphys χ f V hunit J φ hφ hc hsV hs
  rw [← RiemannianCenteredInteriorPhysicalEquation.of_physical_solution
    e c z g K hK ρ hz hρ G hphys φ hφ hc hs]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · have hJ (j : Fin 2) : J j x =
          gradientFieldChartReading I b c G j ((T).symm x) := by
        simp only [J, (hunit x (hsV hx)).1, (hunit x (hsV hx)).2 j,
          one_mul, zero_mul, add_zero]
      simp only [hJ, RiemannianWeakFluxL2.flux]
    · have hd (i : Fin 2) : fderiv ℝ φ x (coordinateAxis i) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
          (f := fun y ↦ fderiv ℝ φ y (coordinateAxis i))
        exact fun ht ↦ hx ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)) ht)
      simp only [hd, mul_zero, Finset.sum_const_zero]

end SteklovLean.RiemannianCenteredLocalizedPhysicalEquation

/-- info: 'SteklovLean.RiemannianCenteredLocalizedPhysicalEquation.localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredLocalizedPhysicalEquation.localized
