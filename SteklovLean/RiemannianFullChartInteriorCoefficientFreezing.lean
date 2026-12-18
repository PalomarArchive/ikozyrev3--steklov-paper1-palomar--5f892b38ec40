module

public import SteklovLean.RiemannianFullChartInteriorH2Estimate
public import SteklovLean.RiemannianFluxRegularity

@[expose] public section

/-!
# Intrinsic coefficient freezing on an interior chart

The genuine Riemannian flux matrix is pulled through the same linear change of
coordinates as the intrinsic weak Hessian.  Its four entries share one
Lipschitz constant on a convex compact patch.  Extending the coefficients by
their value at the freezing centre gives a globally measurable matrix whose
`L²` contraction differs from the frozen contraction by the expected
`L * r` Hessian error.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianFullChartInteriorCoefficientFreezing

open GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas WeakDeriv
open AffineHaarWeakTransport RiemannianChartFlux

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (delta : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

abbrev X := UniformSpace.Completion
  (RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho delta hE (C.fullAtlas I))

/-- The standard plane used by the intrinsic Fourier estimate. -/
abbrev Plane := RiemannianFullChartInteriorH2Estimate.Plane

/-- The intrinsic flux coefficient in standard coordinates, extended by its
frozen value away from the compact patch. -/
def standardFluxCoeff (z : E) (i j : Fin 2) : Plane → ℝ :=
  by
    classical
    exact (RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b '' K).piecewise
      (fun y ↦ RiemannianChartFlux.fluxCoeff I b (C.centres n) i j
        ((extChartAt I (C.centres n)).symm
          ((RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b).symm y)))
      (fun _ ↦ RiemannianFullChartInteriorH2Estimate.frozenFluxMatrix I b C n z i j)

/-- The compactly extended intrinsic coefficient matrix is symmetric at
every point of the standard plane. -/
theorem standardFluxCoeff_symm (z : E) (y : Plane) :
    standardFluxCoeff I b C n (K := K) z 1 0 y =
      standardFluxCoeff I b C n (K := K) z 0 1 y := by
  classical
  by_cases hy : y ∈
      RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b '' K
  · rcases hy with ⟨w, hw, rfl⟩
    simp only [standardFluxCoeff, Set.piecewise_eq_of_mem _ _ _
      (show RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b w ∈
          RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b '' K from
        ⟨w, hw, rfl⟩), ContinuousLinearEquiv.symm_apply_apply]
    exact RiemannianChartFlux.fluxCoeff_symm
      I b (C.centres n) _ 1 0
  · simp only [standardFluxCoeff, Set.piecewise_eq_of_notMem _ _ _ hy,
      RiemannianFullChartInteriorH2Estimate.frozenFluxMatrix,
      RiemannianChartFlux.fluxMatrix]
    exact RiemannianChartFlux.fluxCoeff_symm
      I b (C.centres n) _ 1 0

/-- Symmetry makes the contraction independent of the ordered-second-slot
convention. -/
theorem sum_standardFluxCoeff_mul_transpose
    (z : E) (y : Plane) (s : Fin 2 → Fin 2 → ℝ) :
    (∑ i, ∑ j, standardFluxCoeff I b C n (K := K) z i j y * s j i) =
      ∑ i, ∑ j, standardFluxCoeff I b C n (K := K) z i j y * s i j := by
  have hs := standardFluxCoeff_symm I b C n (K := K) z y
  simp only [Fin.sum_univ_two]
  rw [hs]
  ring

/-- Each compactly extended intrinsic coefficient is globally strongly
measurable on the standard plane. -/
theorem standardFluxCoeff_aestronglyMeasurable
    (hKc : IsCompact K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (i j : Fin 2) :
    AEStronglyMeasurable
      (standardFluxCoeff I b C n (K := K) z i j)
      (volume : Measure Plane) := by
  let T := RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b
  have hT : ContinuousOn (fun y : Plane ↦ T.symm y) (T '' K) :=
    T.symm.continuous.continuousOn
  have hmaps : MapsTo (fun y : Plane ↦ T.symm y) (T '' K) K := by
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  have hKtarget : K ⊆ (extChartAt I (C.centres n)).target :=
    hKU.trans (ClosableManifold.chartU_subset_target I (C.centres n))
  have hactual : ContinuousOn
      (fun y : Plane ↦ RiemannianChartFlux.fluxCoeff I b (C.centres n) i j
        ((extChartAt I (C.centres n)).symm (T.symm y))) (T '' K) :=
    ((RiemannianFluxRegularity.regular I b (C.centres n) i j).continuousOn.mono
      hKtarget).comp hT hmaps
  classical
  exact (hactual.measurable_piecewise continuousOn_const
    (hKc.image T.continuous).measurableSet).aestronglyMeasurable

/-- All four genuine intrinsic flux coefficients share one positive Lipschitz
constant on a convex compact chart patch. -/
theorem exists_uniform_lipschitz_on_convex_compact
    (hKc : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) :
    ∃ L : ℝ, 0 < L ∧ ∀ i j : Fin 2, ∀ x ∈ K, ∀ y ∈ K,
      ‖RiemannianChartFlux.fluxCoeff I b (C.centres n) i j
          ((extChartAt I (C.centres n)).symm y) -
        RiemannianChartFlux.fluxCoeff I b (C.centres n) i j
          ((extChartAt I (C.centres n)).symm x)‖ ≤ L * ‖y - x‖ := by
  have hKtarget : K ⊆ (extChartAt I (C.centres n)).target :=
    hKU.trans (ClosableManifold.chartU_subset_target I (C.centres n))
  obtain ⟨L00, hL00, hb00⟩ :=
    RiemannianFluxRegularity.on_convex_compact
      I b (C.centres n) hKc hconv hKtarget 0 0
  obtain ⟨L01, hL01, hb01⟩ :=
    RiemannianFluxRegularity.on_convex_compact
      I b (C.centres n) hKc hconv hKtarget 0 1
  obtain ⟨L10, hL10, hb10⟩ :=
    RiemannianFluxRegularity.on_convex_compact
      I b (C.centres n) hKc hconv hKtarget 1 0
  obtain ⟨L11, hL11, hb11⟩ :=
    RiemannianFluxRegularity.on_convex_compact
      I b (C.centres n) hKc hconv hKtarget 1 1
  let L := L00 + L01 + L10 + L11
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro i j x hx y hy
  have hnorm : 0 ≤ ‖y - x‖ := norm_nonneg _
  fin_cases i <;> fin_cases j
  · exact (hb00 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hnorm)
  · exact (hb01 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hnorm)
  · exact (hb10 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hnorm)
  · exact (hb11 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hnorm)

/-- The global compact extension differs from the frozen intrinsic matrix by
at most `L * r`. -/
theorem exists_standardFluxCoeff_bound
    (hKc : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) (r : ℝ) (hKr : ∀ y ∈ K, ‖y - z‖ ≤ r) :
    ∃ L : ℝ, 0 < L ∧ 0 ≤ L * r ∧ ∀ i j y,
      ‖standardFluxCoeff I b C n (K := K) z i j y -
        RiemannianFullChartInteriorH2Estimate.frozenFluxMatrix I b C n z i j‖ ≤
          L * r := by
  classical
  obtain ⟨L, hL, hLip⟩ := exists_uniform_lipschitz_on_convex_compact
    I b C n hKc hconv hKU
  have hr : 0 ≤ r := by
    have := hKr z hz
    simpa using this
  refine ⟨L, hL, mul_nonneg hL.le hr, ?_⟩
  intro i j y
  by_cases hy : y ∈
      RiemannianFullChartInteriorH2Estimate.orthonormalizingEquiv b '' K
  · have hy' := hy
    rcases hy with ⟨w, hw, hyw⟩
    rw [standardFluxCoeff, Set.piecewise_eq_of_mem _ _ _ hy']
    subst y
    simpa only [RiemannianFullChartInteriorH2Estimate.frozenFluxMatrix,
      RiemannianChartFlux.fluxMatrix, ContinuousLinearEquiv.symm_apply_apply] using
      (hLip i j z hz w hw).trans
        (mul_le_mul_of_nonneg_left (hKr w hw) hL.le)
  · simp [standardFluxCoeff, hy, mul_nonneg hL.le hr]

/-- The genuine variable-coefficient principal contraction is an `L²`
function and is within `L * r` times the Hessian norm sum of its frozen
counterpart. -/
theorem exists_variablePrincipalPart_freezing
    (hKc : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) (r : ℝ) (hKr : ∀ y ∈ K, ‖y - z‖ ≤ r)
    (x : X I μ b C rho delta hE) :
    ∃ L : ℝ, 0 < L ∧ 0 ≤ L * r ∧
      ∃ principal : Lp ℝ 2 (volume : Measure Plane),
        ((principal : Plane → ℝ) =ᵐ[volume]
          fun y ↦ ∑ ij : Fin 2 × Fin 2,
            standardFluxCoeff I b C n (K := K) z ij.1 ij.2 y *
              RiemannianFullChartInteriorH2Estimate.second
                I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
                  ij.1 ij.2 x y) ∧
        ‖principal - L2CoefficientFreezing.frozenRealReading
            (RiemannianFullChartInteriorH2Estimate.frozenFluxMatrix I b C n z)
            (RiemannianFullChartInteriorH2Estimate.second
              I μ b C rho delta hE hrho hpos n hK hKT ψ hψ · · x)‖ ≤
          (L * r) * ∑ ij : Fin 2 × Fin 2,
            ‖RiemannianFullChartInteriorH2Estimate.second
              I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
                ij.1 ij.2 x‖ := by
  obtain ⟨L, hL, hε, hbound⟩ := exists_standardFluxCoeff_bound
    I b C n hKc hconv hKU z hz r hKr
  let a : Fin 2 → Fin 2 → Plane → ℝ :=
    fun i j ↦ standardFluxCoeff I b C n (K := K) z i j
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    RiemannianFullChartInteriorH2Estimate.frozenFluxMatrix I b C n z
  let s : Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure Plane) :=
    fun i j ↦ RiemannianFullChartInteriorH2Estimate.second
      I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j x
  have ha : ∀ i j, AEStronglyMeasurable (a i j) (volume : Measure Plane) := by
    intro i j
    exact standardFluxCoeff_aestronglyMeasurable I b C n hKc hKU z i j
  have hb : ∀ i j, ∀ᵐ y ∂(volume : Measure Plane),
      s i j y = 0 ∨ ‖a i j y - A i j‖ ≤ L * r := by
    intro i j
    exact Filter.Eventually.of_forall fun y ↦ Or.inr (hbound i j y)
  let principal := L2CoefficientFreezing.variableReading a ha A (L * r) hε s hb
  refine ⟨L, hL, hε, principal, ?_, ?_⟩
  · exact L2CoefficientFreezing.variableReading_coe_ae a ha A (L * r) hε s hb
  · exact L2CoefficientFreezing.norm_variableReading_sub_frozenRealReading_le
      a ha A (L * r) hε s hb

/-- The coefficient constant is chosen once for the chart patch and controls
the variable principal contraction of every completed intrinsic input. -/
theorem exists_uniform_variablePrincipalPart_freezing
    (hKc : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) (r : ℝ) (hKr : ∀ y ∈ K, ‖y - z‖ ≤ r) :
    ∃ L : ℝ, 0 < L ∧ 0 ≤ L * r ∧
      ∀ x : X I μ b C rho delta hE,
        ∃ principal : Lp ℝ 2 (volume : Measure Plane),
          ((principal : Plane → ℝ) =ᵐ[volume]
            fun y ↦ ∑ ij : Fin 2 × Fin 2,
              standardFluxCoeff I b C n (K := K) z ij.1 ij.2 y *
                RiemannianFullChartInteriorH2Estimate.second
                  I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
                    ij.1 ij.2 x y) ∧
          ‖principal - L2CoefficientFreezing.frozenRealReading
              (RiemannianFullChartInteriorH2Estimate.frozenFluxMatrix I b C n z)
              (RiemannianFullChartInteriorH2Estimate.second
                I μ b C rho delta hE hrho hpos n hK hKT ψ hψ · · x)‖ ≤
            (L * r) * ∑ ij : Fin 2 × Fin 2,
              ‖RiemannianFullChartInteriorH2Estimate.second
                I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
                  ij.1 ij.2 x‖ := by
  obtain ⟨L, hL, hε, hbound⟩ := exists_standardFluxCoeff_bound
    I b C n hKc hconv hKU z hz r hKr
  refine ⟨L, hL, hε, ?_⟩
  intro x
  let a : Fin 2 → Fin 2 → Plane → ℝ :=
    fun i j ↦ standardFluxCoeff I b C n (K := K) z i j
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    RiemannianFullChartInteriorH2Estimate.frozenFluxMatrix I b C n z
  let s : Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure Plane) :=
    fun i j ↦ RiemannianFullChartInteriorH2Estimate.second
      I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j x
  have ha : ∀ i j, AEStronglyMeasurable (a i j) (volume : Measure Plane) := by
    intro i j
    exact standardFluxCoeff_aestronglyMeasurable I b C n hKc hKU z i j
  have hb : ∀ i j, ∀ᵐ y ∂(volume : Measure Plane),
      s i j y = 0 ∨ ‖a i j y - A i j‖ ≤ L * r := by
    intro i j
    exact Filter.Eventually.of_forall fun y ↦ Or.inr (hbound i j y)
  let principal := L2CoefficientFreezing.variableReading a ha A (L * r) hε s hb
  refine ⟨principal, ?_, ?_⟩
  · exact L2CoefficientFreezing.variableReading_coe_ae a ha A (L * r) hε s hb
  · exact L2CoefficientFreezing.norm_variableReading_sub_frozenRealReading_le
      a ha A (L * r) hε s hb

end SteklovLean.RiemannianFullChartInteriorCoefficientFreezing

section AxiomCheck

/-- info: 'SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.standardFluxCoeff_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.standardFluxCoeff_aestronglyMeasurable

/-- info: 'SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.standardFluxCoeff_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.standardFluxCoeff_symm

/-- info: 'SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.exists_uniform_lipschitz_on_convex_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.exists_uniform_lipschitz_on_convex_compact

/-- info: 'SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.exists_standardFluxCoeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.exists_standardFluxCoeff_bound

/-- info: 'SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.exists_variablePrincipalPart_freezing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.exists_variablePrincipalPart_freezing

/-- info: 'SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.exists_uniform_variablePrincipalPart_freezing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorCoefficientFreezing.exists_uniform_variablePrincipalPart_freezing

end AxiomCheck
