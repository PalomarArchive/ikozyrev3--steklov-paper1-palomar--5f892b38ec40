module

public import SteklovLean.CenteredRobinGreenLocalization
public import SteklovLean.HalfSpaceLocalFluxConormal

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.CenteredRobinGreenConormal
open BoundaryInteriorAtlas ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open ImmersionFluxDerivatives InvariantFieldChartLimits RiemannianGradient
open FullChartAffineWeakJet AffineHaarWeakTransport FullChartBoundaryParameter
open FullChartBoundaryLength FullChartGlobalBoundaryMeasure
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Genuine local Green fields reading the physical Robin covector on a
cutoff plateau have its density-weighted outward conormal. The conclusion
uses the original metric, physical point, load and response. Coefficient
regularity, L2 localization and the local natural equation are all derived. -/
theorem of_physical_solution (F : C2Immersion (M := M) I)
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I)) (τ ρ : M → ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let ν := boundaryMeasure e C F hb
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      MemLp τ 2 ν → MemLp ρ 2 ν →
      (∀ v : RobinEnergySeminorm.Test I μ ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p)) μ ∧
        Integrable (fun p ↦ τ p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
        Integrable (fun p ↦ ρ p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
        (∫ p, G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p) ∂μ) +
          (∫ p, τ p * RobinEnergySeminorm.fn I μ ν v p ∂ν) =
            ∫ p, ρ p * RobinEnergySeminorm.fn I μ ν v p ∂ν) →
      let T := affine (coordinateFrame e) (-coordinateFrame e z)
      ∀ {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
        {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ},
        (Q : UpperGreenW22Data v J H) →
        ∀ {W O : Set CoordinatePlane}, IsOpen W → IsOpen O → O ⊆ W →
        (∀ x ∈ W ∩ upperHalfPlane, T.symm x ∈ (extChartAt I c).target) →
        ∀ χ : CoordinatePlane → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ W →
        (∀ x ∈ O, χ x = 1) →
        (∀ x ∈ O ∩ upperHalfPlane, ∀ i, J i x = gradientFieldChartReading I b c G i (T.symm x)) →
        ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O →
          -(∑ j, fluxCoeff F b c 0 j (physicalPoint e z c t) * Q.firstTrace j t) =
            density e z c F t * (ρ (physicalPoint e z c t) - τ (physicalPoint e z c t)) := by
  intro g instMetric instContinuous μ ν G hτ hρ hphys T v J H Q W O hW hO hOW hWT χ hχ hc hs hone hread
  let p := fun x ↦ (extChartAt I c).symm (T.symm x)
  let A := fun i j x ↦ χ x * fluxCoeff F b c i j (p x)
  let R := fun t ↦ density e z c F t *
    (χ (boundaryPoint t) * (ρ (physicalPoint e z c t) - τ (physicalPoint e z c t)))
  have hA (i j : Fin 2) : ContDiffOn ℝ 1 (A i j) upperHalfPlane :=
    CenteredRobinGreenLocalization.coefficient_regular e F c z hW hWT χ hχ hs i j
  have hR : MemLp R 2 volume :=
    CenteredRobinGreenLocalization.load_memLp e F c z C hb hz hWT χ hχ.continuous hc hs (hρ.sub hτ)
  have hcon := (HalfSpaceLocalFluxConormal.of_weak_equation Q A hA (fun _ _ ↦ hc.mul_right)
    R hR hO (by
      intro φ hφ hφc hφO
      let D := T '' (extChartAt I c).target
      have hD : MeasurableSet D := T.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_extChartAt_target c)
      have hDU : D ⊆ upperHalfPlane := by
        rintro _ ⟨y, hy, rfl⟩
        exact HalfSpaceEnergyLift.center_mem_upper e z hz (extChartAt_target_subset_range c hy)
      have hchart : ∀ y ∈ range I, T y ∈ tsupport φ → y ∈ (extChartAt I c).target := by
        intro y hy ht
        have htarg := hWT (T y) ⟨hOW (hφO ht), HalfSpaceEnergyLift.center_mem_upper e z hz hy⟩
        simpa only [Homeomorph.symm_apply_apply] using htarg
      let L := fun x ↦ area F b c (p x) *
        ∑ i, ∑ j, (gram F b c (p x))⁻¹ i j *
          G (p x) (chartFrameFib I c (p x) (b j)) * withinPartial φ i x
      let m := fun t ↦ density e z c F t * τ (physicalPoint e z c t) * φ (boundaryPoint t)
      let r := fun t ↦ density e z c F t * ρ (physicalPoint e z c t) * φ (boundaryPoint t)
      have hN : Integrable L (volume.restrict D) ∧
          Integrable m (volume.restrict (parameterDomain e z c)) ∧
          Integrable r (volume.restrict (parameterDomain e z c)) ∧
          (∫ x in D, L x) + (∫ t in parameterDomain e z c, m t) =
            ∫ t in parameterDomain e z c, r t :=
        CenteredRobinWeakEquation.of_physical_solution e C F hb c z hz τ ρ G hphys
          φ (hφ.of_le (by norm_num)).contDiffOn hφc hchart
      let P := fun x ↦ ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x
      have hd (x : CoordinatePlane) (hx : x ∉ O) (i : Fin 2) : withinPartial φ i x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hφO ((tsupport_withinPartial_subset φ i) ht)))
      have hPL (x : CoordinatePlane) (hx : x ∈ D) : P x = L x := by
        by_cases hxO : x ∈ O
        · have hJ := hread x ⟨hxO, hDU hx⟩
          simp only [P, A, hone x hxO, one_mul, hJ, gradientFieldChartReading, p, L, fluxCoeff,
            Fin.sum_univ_two]
          ring
        · simp only [P, L, hd x hxO, mul_zero, Finset.sum_const_zero]
      have hbulk : (∫ x in upperHalfPlane, P x) = ∫ x in D, L x := by
        have hr := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (f := P) (μ := (volume : Measure CoordinatePlane)) isClosed_upper.measurableSet hDU
          (fun x hx ↦ by
            have hxO : x ∉ O := fun ho ↦ hx.2 ⟨T.symm x, hWT x ⟨hOW ho, hx.1⟩, T.apply_symm_apply x⟩
            simp only [P, hd x hxO, mul_zero, Finset.sum_const_zero])
        rw [hr]
        exact integral_congr_ae ((ae_restrict_mem hD).mono (fun x hx ↦ hPL x hx))
      have hboundary0 (t : ℝ) (ht : t ∉ parameterDomain e z c) : φ (boundaryPoint t) = 0 := by
        by_contra hne
        have htO := hφO (subset_tsupport φ hne)
        have hu : boundaryPoint t ∈ upperHalfPlane := by simp [upperHalfPlane, boundaryPoint]
        have htarget := hWT (boundaryPoint t) ⟨hOW htO, hu⟩
        apply ht
        change linePoint e z t ∈ (extChartAt I c).target
        simpa only [linePoint_eq_inverse_affine] using htarget
      have hRm (t : ℝ) : R t * φ (boundaryPoint t) = r t - m t := by
        by_cases htO : boundaryPoint t ∈ O
        · dsimp only [R, r, m]
          rw [hone _ htO]
          ring
        · have hzφ : φ (boundaryPoint t) = 0 :=
            image_eq_zero_of_notMem_tsupport (fun ht ↦ htO (hφO ht))
          simp only [r, m, hzφ, mul_zero, sub_self]
      have hrint : (∫ t, R t * φ (boundaryPoint t)) =
          (∫ t in parameterDomain e z c, r t) - ∫ t in parameterDomain e z c, m t := by
        calc
          _ = ∫ t in parameterDomain e z c, R t * φ (boundaryPoint t) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by
              rw [hboundary0 t ht, mul_zero])).symm
          _ = ∫ t in parameterDomain e z c, (r t - m t) :=
            integral_congr_ae (Eventually.of_forall hRm)
          _ = _ := integral_sub hN.2.2.1 hN.2.1
      change (∫ x in upperHalfPlane, P x) = _
      rw [hbulk, hrint]
      linarith only [hN.2.2.2])).2
  filter_upwards [hcon] with t ht htO
  have h := ht htO
  simpa only [A, R, hone _ htO, one_mul, p, physicalPoint, linePoint_eq_inverse_affine] using h

end SteklovLean.CenteredRobinGreenConormal

/-- info: 'SteklovLean.CenteredRobinGreenConormal.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CenteredRobinGreenConormal.of_physical_solution
