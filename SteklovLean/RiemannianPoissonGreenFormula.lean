module

public import SteklovLean.RiemannianCenteredInteriorPhysicalEquation
public import SteklovLean.RiemannianCenteredLoadL2
public import SteklovLean.RiemannianRobinGreenLocalization
public import SteklovLean.HalfSpaceLocalFluxDivergence

@[expose] public section

/-!
# Local Green formula for an intrinsic Poisson solution

This is the geometric adapter between the physical compact-load equation and
the sourced half-plane Green identity.  All three objects in the conclusion
come from the same data: the metric flux coefficients, the Green first and
second readings, and the physical Poisson load.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonGreenFormula

open FullChartAffineWeakJet AffineHaarWeakTransport
open InvariantFieldChartLimits RiemannianChartFlux RiemannianChartArea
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
local notation "T" z => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "ν" => volume.restrict upperHalfPlane

/-- A compactly localized metric flux packet satisfying the actual intrinsic
Poisson equation has the sourced divergence identity and the corresponding
Green formula.  The source is localized by the same cutoff as the metric
coefficients, so it is globally `L²` without extending the chart geometry. -/
theorem of_physical_solution
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (S : Set M) (hS : IsCompact S) (ρ : M → ℝ)
    (c : M) (z : E) (hz : z ∈ frontier (range I)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    MemLp ρ 2 (μ.restrict S) →
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : DirichletEnergySeminorm.Test I μ,
        Integrable (fun p ↦ G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I μ v) p)) μ ∧
        (∫ p, G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I μ v) p) ∂μ) =
          ∫ p in S, ρ p * DirichletEnergySeminorm.fn I μ v p ∂μ) →
      ∀ {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
        {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ},
        (Q : UpperGreenW22Data v J H) →
        ∀ {W O : Set CoordinatePlane}, IsOpen W → IsOpen O → O ⊆ W →
        (∀ x ∈ W ∩ upperHalfPlane,
          (T z).symm x ∈ (extChartAt I c).target) →
        ∀ χ : CoordinatePlane → ℝ, ContDiff ℝ ∞ χ →
        HasCompactSupport χ → tsupport χ ⊆ W →
        (∀ x ∈ O, χ x = 1) →
        (∀ i, ∀ᵐ x ∂ν, x ∈ O →
          J i x = gradientFieldChartReading I b c G i ((T z).symm x)) →
        let K := tsupport χ ∩ upperHalfPlane
        let A := fun i j x ↦ χ x * fluxCoeff I b c i j
          ((extChartAt I c).symm ((T z).symm x))
        let rawSource := fun x ↦ area I b c
          ((extChartAt I c).symm ((T z).symm x)) *
          (S.indicator ρ) ((extChartAt I c).symm ((T z).symm x))
        let R := K.indicator (fun x ↦ χ x * rawSource x)
        MemLp R 2 ν ∧
          (∀ᵐ x ∂ν, x ∈ O →
            HalfSpaceLocalFluxDivergence.divergence A J H x = -R x) ∧
          ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
            HasCompactSupport φ → tsupport φ ⊆ O →
            (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) =
              (∫ t, (-(∑ j, A 0 j (boundaryPoint t) * Q.firstTrace j t)) *
                φ (boundaryPoint t)) + ∫ x, R x * φ x ∂ν := by
  intro instMetric instContinuous instContDiff μ hρ G hphys v J H Q W O hW hO hOW hWT
    χ hχ hχc hχW hone hread K A rawSource R
  have hK : IsCompact K := hχc.inter_right HalfSpaceWithinGreen.isClosed_upper
  have hKT : (T z).symm '' K ⊆ (extChartAt I c).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact hWT x ⟨hχW hx.1, hx.2⟩
  have hraw : MemLp rawSource 2 (volume.restrict K) :=
    RiemannianCenteredLoadL2.on_compact e hS hρ c z hK hKT
  have hRlocal : MemLp (fun x ↦ χ x * rawSource x) 2 (volume.restrict K) :=
    WeakDeriv.memLp_mul_continuous_restrict_compact hraw hK hχ.continuous
  have hRvolume : MemLp R 2 volume := by
    exact (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hRlocal
  have hR : MemLp R 2 ν := hRvolume.restrict upperHalfPlane
  have hA (i j : Fin 2) : ContDiffOn ℝ 1 (A i j) upperHalfPlane :=
    RiemannianRobinGreenLocalization.coefficient_regular
      e c z hW hWT χ hχ hχW i j
  have hAc (i j : Fin 2) : HasCompactSupport (A i j) := hχc.mul_right
  refine ⟨hR, ?_⟩
  apply HalfSpaceLocalFluxDivergence.green_of_interior_poisson_equation
    Q A hA hAc R hR hO
  intro φ hφ hφc hφO
  have htarget : tsupport φ ⊆
      ((T z) '' (extChartAt I c).target) ∩ openUpperHalfPlane := by
    intro x hx
    have hxO := (hφO hx).1
    have hxUpper := (hφO hx).2
    exact ⟨⟨(T z).symm x,
      hWT x ⟨hOW hxO, HalfSpaceWithinApprox.open_upper_subset hxUpper⟩,
      (T z).apply_symm_apply x⟩, hxUpper⟩
  have he := RiemannianCenteredInteriorPhysicalEquation.of_physical_solution
    e c z g S hS ρ hz hρ G hphys φ hφ hφc htarget
  let L := fun x ↦ ∑ i : Fin 2,
    RiemannianWeakFluxL2.flux I b c G i ((T z).symm x) *
      fderiv ℝ φ x (coordinateAxis i)
  let P := fun x ↦ ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x
  let B := fun x ↦ rawSource x * φ x
  have hd (x : CoordinatePlane) (hx : x ∉ tsupport φ) (i : Fin 2) :
      fderiv ℝ φ x (coordinateAxis i) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y ↦ fderiv ℝ φ y (coordinateAxis i))
      (fun ht ↦ hx ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)) ht))
  have hL : (∫ x in upperHalfPlane, L x) = ∫ x, B x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      have hzφ := hd x (fun ht ↦ hx
        (HalfSpaceWithinApprox.open_upper_subset (htarget ht).2))
      simp only [L, hzφ, mul_zero, Finset.sum_const_zero])]
    exact he
  have hleft : (∫ x, P x ∂ν) = ∫ x in upperHalfPlane, L x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isClosed_upper.measurableSet,
      hread 0, hread 1] with x hx hread0 hread1
    have hpartial (i : Fin 2) : withinPartial φ i x =
        fderiv ℝ φ x (coordinateAxis i) := by
      unfold withinPartial
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_upper x hx)
        (hφ.differentiable (by norm_num)).differentiableAt]
    by_cases hxO : x ∈ O
    · have hJ (i : Fin 2) : J i x =
          gradientFieldChartReading I b c G i ((T z).symm x) := by
        fin_cases i
        · exact hread0 hxO
        · exact hread1 hxO
      simp only [P, A, hone x hxO, one_mul, hJ, hpartial, L,
        RiemannianWeakFluxL2.flux, Fin.sum_univ_two]
      ring
    · have hzφ := hd x (fun ht ↦ hxO (hφO ht).1)
      simp only [P, hpartial, hzφ, L, mul_zero, Finset.sum_const_zero]
  have hright : (∫ x, R x * φ x ∂ν) = ∫ x, B x := by
    have hBupper : (∫ x, B x) = ∫ x in upperHalfPlane, B x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      have hzφ : φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht ↦ hx (HalfSpaceWithinApprox.open_upper_subset (htarget ht).2))
      change rawSource x * φ x = 0
      rw [hzφ, mul_zero])).symm
    rw [hBupper]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isClosed_upper.measurableSet] with x hx
    by_cases hxO : x ∈ O
    · have hxK : x ∈ K := ⟨subset_tsupport χ (Function.mem_support.mpr (by
          rw [hone x hxO]
          norm_num)), hx⟩
      simp only [R, indicator_of_mem hxK, hone x hxO, one_mul, B]
    · have hzφ : φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht ↦ hxO (hφO ht).1)
      simp only [hzφ, mul_zero, B]
  change (∫ x, P x ∂ν) = ∫ x, R x * φ x ∂ν
  rw [hleft, hright, hL]

end SteklovLean.RiemannianPoissonGreenFormula

/-- info: 'SteklovLean.RiemannianPoissonGreenFormula.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenFormula.of_physical_solution
