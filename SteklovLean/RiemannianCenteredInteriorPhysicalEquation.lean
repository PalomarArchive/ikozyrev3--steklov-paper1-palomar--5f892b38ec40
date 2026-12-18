module

public import SteklovLean.RiemannianBoundaryWeakEquation
public import SteklovLean.RiemannianWeakFluxL2
public import SteklovLean.HalfSpaceLiftDerivative
public import SteklovLean.AffineRestrictedIntegration

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianCenteredInteriorPhysicalEquation
open RiemannianChartArea RiemannianChartFlux DirichletEnergySeminorm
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

/-- The intrinsic Dirichlet Poisson equation in centered half-plane
coordinates. The right side is the physical compact L2 load multiplied by
the exact Riemannian chart area density. -/
theorem of_physical_solution
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (K : Set M) (hK : IsCompact K) (ρ : M → ℝ)
    (hz : z ∈ frontier (range I)) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    MemLp ρ 2 (μ.restrict K) →
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : Test I μ,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I μ v) p)) μ ∧
        (∫ p, G p (ContGrad.grad I (fn I μ v) p) ∂μ) =
          ∫ p in K, ρ p * fn I μ v p ∂μ) →
      ∀ (φ : CoordinatePlane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (T '' (extChartAt I c).target) ∩ openUpperHalfPlane →
        (∫ x, ∑ i : Fin 2, RiemannianWeakFluxL2.flux I b c G i ((T).symm x) *
          fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, (area I b c ((extChartAt I c).symm ((T).symm x)) *
          (K.indicator ρ) ((extChartAt I c).symm ((T).symm x))) * φ x := by
  intro instMetric instContinuous μ hρ G hphys φ hφ hc hs
  let D := T '' (extChartAt I c).target
  have hsD : tsupport φ ⊆ D := fun x hx ↦ (hs hx).1
  have hzero : ∀ t, φ (boundaryPoint t) = 0 := by
    intro t
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hh := (hs ht).2
    change 0 < (boundaryPoint t) 0 at hh
    simp [boundaryPoint] at hh
  have hchart : ∀ y ∈ range I, T y ∈ tsupport φ →
      y ∈ (extChartAt I c).target := by
    intro y hy ht
    obtain ⟨w, hw, he⟩ := hsD ht
    exact (T).injective he ▸ hw
  have he := RiemannianBoundaryWeakEquation.of_physical_solution
    I (b).addHaar b c g K hK ρ hρ G hphys
    (φ ∘ T) (by
      exact (hφ.of_le (by norm_num)).contDiffOn.comp
        ((coordinateFrame e).contDiff.add contDiff_const).contDiffOn
        (fun y hy ↦ HalfSpaceEnergyLift.center_mem_upper e z hz hy))
    ((hc.comp_homeomorph T).inter_right (I).isClosed_range)
    (by
      intro y hy
      exact hchart y hy.2 (tsupport_comp_subset_preimage φ (T).continuous hy.1))
    (by
      intro y hy
      change φ (T y) = 0
      rw [HalfSpaceEnergyLift.center_boundary e z hz hy]
      exact hzero _)
  let q := fun x ↦ (extChartAt I c).symm ((T).symm x)
  let A := fun x ↦ area I b c (q x) *
    ∑ i, ∑ j, (chartGram I b c (q x))⁻¹ i j *
      G (q x) (chartFrameFib I c (q x) (b j)) * withinPartial φ i x
  let B := fun x ↦ area I b c (q x) * (K.indicator ρ) (q x) * φ x
  let A0 := fun y ↦ area I b c ((extChartAt I c).symm y) *
    ∑ i, ∑ j, (chartGram I b c ((extChartAt I c).symm y))⁻¹ i j *
      G ((extChartAt I c).symm y)
        (chartFrameFib I c ((extChartAt I c).symm y) (b j)) *
      fderivWithin ℝ (φ ∘ T) (range I) y (b i)
  let B0 := fun y ↦ area I b c ((extChartAt I c).symm y) *
    (K.indicator ρ) ((extChartAt I c).symm y) * φ (T y)
  change Integrable A0 _ ∧ Integrable B0 _ ∧ _ at he
  have hA := (AffineRestrictedIntegration.integrable_integral (b).addHaar volume
    (coordinateFrame e) (-coordinateFrame e z) (extChartAt I c).target A0).1.mp he.1
  have hB := (AffineRestrictedIntegration.integrable_integral (b).addHaar volume
    (coordinateFrame e) (-coordinateFrame e z) (extChartAt I c).target B0).1.mp he.2.1
  have hEq := AffineRestrictedIntegration.equation (b).addHaar volume
    (coordinateFrame e) (-coordinateFrame e z) (extChartAt I c).target A0 B0 he.2.2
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
    exact HalfSpaceLiftDerivative.within e z hz
      (hφ.of_le (by norm_num)).contDiffOn i
      (extChartAt_target_subset_range c hy)
  have heB : B0 ∘ (T).symm =ᵐ[volume.restrict D] B := by
    filter_upwards [ae_restrict_mem hD] with x hx
    simp only [Function.comp_apply, B0, B, q, Homeomorph.apply_symm_apply]
  have hec : Integrable A (volume.restrict D) ∧ Integrable B (volume.restrict D) ∧
      (∫ x in D, A x) = ∫ x in D, B x :=
    ⟨hA.congr heA, hB.congr heB,
      (integral_congr_ae heA).symm.trans (hEq.trans (integral_congr_ae heB))⟩
  have hd (x : CoordinatePlane) (hx : x ∈ D) (i : Fin 2) :
      withinPartial φ i x = fderiv ℝ φ x (coordinateAxis i) := by
    obtain ⟨y, hy, rfl⟩ := hx
    unfold withinPartial
    rw [fderivWithin_eq_fderiv
      (uniqueDiffOn_upper _ (HalfSpaceEnergyLift.center_mem_upper e z hz
        (extChartAt_target_subset_range c hy)))
      (hφ.differentiable (by norm_num)).differentiableAt]
  have he' : (∫ x in D, ∑ i : Fin 2,
      RiemannianWeakFluxL2.flux I b c G i ((T).symm x) *
        fderiv ℝ φ x (coordinateAxis i)) =
      ∫ x in D, (area I b c ((extChartAt I c).symm ((T).symm x)) *
        (K.indicator ρ) ((extChartAt I c).symm ((T).symm x))) * φ x := by
    rw [← hec.2.2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD] with x hx
    simpa only [A, q, hd x hx] using
      (RiemannianWeakFluxL2.contraction I b c G ((T).symm x)
        (fun i ↦ fderiv ℝ φ x (coordinateAxis i)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    have hzD (i : Fin 2) : fderiv ℝ φ x (coordinateAxis i) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
        (f := fun y ↦ fderiv ℝ φ y (coordinateAxis i))
      exact fun ht ↦ hx (hsD ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)) ht))
    simp only [hzD, mul_zero, Finset.sum_const_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hsD ht)), mul_zero])] at he'
  exact he'

end SteklovLean.RiemannianCenteredInteriorPhysicalEquation

/-- info: 'SteklovLean.RiemannianCenteredInteriorPhysicalEquation.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredInteriorPhysicalEquation.of_physical_solution
