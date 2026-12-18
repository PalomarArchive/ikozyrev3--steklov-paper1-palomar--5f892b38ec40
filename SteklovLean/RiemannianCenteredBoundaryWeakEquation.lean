module

public import SteklovLean.RiemannianBoundaryWeakEquation
public import SteklovLean.HalfSpaceLiftDerivative
public import SteklovLean.AffineRestrictedIntegration

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianCenteredBoundaryWeakEquation
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric DirichletEnergySeminorm
open FullChartAffineWeakJet AffineHaarWeakTransport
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

/-- The original physical Poisson solution satisfies the actual centered
boundary coefficient equation, with both integrands integrable and literal
half-plane within partials. The derived Haar factor cancels on both sides. -/
theorem of_physical_solution (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (K : Set M) (hK : IsCompact K) (ρ : M → ℝ) (hz : z ∈ frontier (range I)) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let ν := Pointwise.riemannianMeasure I (b).addHaar b
    MemLp ρ 2 (ν.restrict K) →
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : Test I ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) = ∫ p in K, ρ p * fn I ν v p ∂ν) →
      ∀ (φ : CoordinatePlane → ℝ), ContDiffOn ℝ 2 φ upperHalfPlane →
        HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
        (∀ y ∈ range I, T y ∈ tsupport φ → y ∈ (extChartAt I c).target) →
        let D := T '' (extChartAt I c).target
        let q := fun x ↦ (extChartAt I c).symm ((T).symm x)
        let A := fun x ↦ RiemannianChartArea.area I b c (q x) *
          ∑ i, ∑ j, (chartGram I b c (q x))⁻¹ i j *
            G (q x) (chartFrameFib I c (q x) (b j)) * withinPartial φ i x
        let B := fun x ↦ RiemannianChartArea.area I b c (q x) * (K.indicator ρ) (q x) * φ x
        Integrable A (volume.restrict D) ∧ Integrable B (volume.restrict D) ∧
          (∫ x in D, A x) = ∫ x in D, B x := by
  intro instMetric instContinuous ν hρ G hphys φ hφ hc h0 hs D q A B
  have hT : ContDiff ℝ 2 T := (coordinateFrame e).contDiff.add contDiff_const
  have hw : ContDiffOn ℝ 2 (φ ∘ T) (range I) :=
    hφ.comp hT.contDiffOn (fun y hy ↦ HalfSpaceEnergyLift.center_mem_upper e z hz hy)
  have hcompact : IsCompact (tsupport (φ ∘ T) ∩ range I) :=
    (hc.comp_homeomorph T).inter_right (I).isClosed_range
  have hsupport : tsupport (φ ∘ T) ∩ range I ⊆ (extChartAt I c).target := by
    intro y hy
    exact hs y hy.2 (tsupport_comp_subset_preimage φ (T).continuous hy.1)
  have hzero : ∀ y ∈ frontier (range I), (φ ∘ T) y = 0 := by
    intro y hy
    change φ (T y) = 0
    rw [HalfSpaceEnergyLift.center_boundary e z hz hy]
    exact h0 _
  have H := RiemannianBoundaryWeakEquation.of_physical_solution I (b).addHaar b c g K hK ρ hρ G hphys
    (φ ∘ T) hw hcompact hsupport hzero
  let A0 := fun y ↦ RiemannianChartArea.area I b c ((extChartAt I c).symm y) *
    ∑ i, ∑ j, (chartGram I b c ((extChartAt I c).symm y))⁻¹ i j *
      G ((extChartAt I c).symm y) (chartFrameFib I c ((extChartAt I c).symm y) (b j)) *
      fderivWithin ℝ (φ ∘ T) (range I) y (b i)
  let B0 := fun y ↦ RiemannianChartArea.area I b c ((extChartAt I c).symm y) *
    (K.indicator ρ) ((extChartAt I c).symm y) * φ (T y)
  change Integrable A0 _ ∧ Integrable B0 _ ∧ _ at H
  have hA := (AffineRestrictedIntegration.integrable_integral (b).addHaar volume
    (coordinateFrame e) (-coordinateFrame e z) (extChartAt I c).target A0).1.mp H.1
  have hB := (AffineRestrictedIntegration.integrable_integral (b).addHaar volume
    (coordinateFrame e) (-coordinateFrame e z) (extChartAt I c).target B0).1.mp H.2.1
  have hEq := AffineRestrictedIntegration.equation (b).addHaar volume
    (coordinateFrame e) (-coordinateFrame e z) (extChartAt I c).target A0 B0 H.2.2
  have hD : MeasurableSet D := (T).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_extChartAt_target c)
  have heA : A0 ∘ (T).symm =ᵐ[volume.restrict D] A := by
    filter_upwards [ae_restrict_mem hD] with x hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply, A0, A, q]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact HalfSpaceLiftDerivative.within e z hz (hφ.of_le (by norm_num)) i
      (extChartAt_target_subset_range c hy)
  have heB : B0 ∘ (T).symm =ᵐ[volume.restrict D] B := by
    filter_upwards [ae_restrict_mem hD] with x hx
    simp only [Function.comp_apply, B0, B, q, Homeomorph.apply_symm_apply]
  exact ⟨hA.congr heA, hB.congr heB,
    (integral_congr_ae heA).symm.trans (hEq.trans (integral_congr_ae heB))⟩

end SteklovLean.RiemannianCenteredBoundaryWeakEquation

/-- info: 'SteklovLean.RiemannianCenteredBoundaryWeakEquation.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredBoundaryWeakEquation.of_physical_solution
