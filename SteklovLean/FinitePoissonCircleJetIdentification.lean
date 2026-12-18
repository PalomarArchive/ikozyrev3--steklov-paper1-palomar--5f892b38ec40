module

public import SteklovLean.SmoothPeriodicCircleJet
public import SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy
public import SteklovLean.CylinderFourierDifferentiation

@[expose] public section

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.FinitePoissonCircleJetIdentification

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale CircleFourierL2
open ProductCollarFinitePoissonField ProductCollarPoissonCutoff
open ProductCollarPoissonCutoffJet ProductCollarFiniteCutoffPhysicalEnergy
open FullChartH32PoissonApproximation FinitePoissonClassicalJet
open FullChartPhysicalSobolevSpace
open FiniteCircleSobolevSynthesis
open SmoothPeriodicPlaneJet SmoothPeriodicCircleJet
open HalfSpaceSmoothGreenWitness

/-- The circle descent of the literal coordinate-plane scalar is the already defined concrete
finite cutoff Poisson field. -/
theorem circleSlice_unscaledFinitePoisson {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ) :
    circleSlice (unscaledFinitePoisson ha g N i) s =
      fun θ => (cutoffPoissonRealField ha (g i) () N s θ : ℂ) := by
  funext q
  obtain ⟨θ, hθ, rfl⟩ := AddCircle.eq_coe_Ioc q
  rw [circleSlice, AddCircle.liftIoc_coe_apply (by simpa using hθ)]
  unfold complexSlice SmoothPeriodicPlaneJet.slice unscaledFinitePoisson
    localFinitePoissonField cutoffPoissonRealPlaneField cutoffPoissonRealField
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  push_cast
  rw [show ((finitePoissonRealPlaneField (g i) () N (s, θ) : ℝ) : ℂ) =
      ((finitePoissonRealField (g i) () N s
        (θ : AddCircle (2 * Real.pi)) : ℝ) : ℂ) by
    calc
      ((finitePoissonRealPlaneField (g i) () N (s, θ) : ℝ) : ℂ) =
          finitePoissonPlaneField (g i) () N (s, θ) :=
        ofReal_re_finitePoissonPlaneField (g i) () N (s, θ)
      _ = finitePoissonField (g i) () N s (θ : AddCircle (2 * Real.pi)) :=
        finitePoissonPlaneField_eq_circle (g i) () N s θ
      _ = ((finitePoissonRealField (g i) () N s
          (θ : AddCircle (2 * Real.pi)) : ℝ) : ℂ) :=
        (ofReal_finitePoissonRealField (g i) () N s
          (θ : AddCircle (2 * Real.pi))).symm]

/-- The value slot of the literal periodic scalar has the finite cutoff coefficient family used
by the existing product-collar energy estimate. -/
theorem circleLp_unscaledFinitePoisson_fourierCoeff {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ) (n : ℤ) :
    fourierCoeff (circleLp (unscaledFinitePoisson_smooth ha g N i)
      (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s) n =
      finiteCutoffPoissonCoeff ha (g i) () N n s := by
  rw [circleLp_fourierCoeff, circleSlice_unscaledFinitePoisson ha g N i s]
  rw [fourierCoeff_cutoffPoissonRealField]
  rfl

/-- The actual value slice made from the classical scalar is the value slice in the previously
synthesized finite product-collar jet. -/
theorem actualJet_value_eq_finiteCutoffPoissonJet {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ) :
    (actualJet (unscaledFinitePoisson_smooth ha g N i)
      (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s).value =
      ((finiteCutoffPoissonJet ha (g i) () N).slice s).value := by
  apply circleFourierEquiv.injective
  ext n
  rw [circleFourierEquiv_apply, circleFourierEquiv_apply]
  change fourierCoeff (circleLp (unscaledFinitePoisson_smooth ha g N i)
    (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s) n = _
  rw [circleLp_unscaledFinitePoisson_fourierCoeff ha g N i s n]
  exact ((finiteCutoffPoissonJet ha (g i) () N).readings s).value n |>.symm

/-- Finite circle synthesis of a time-dependent coefficient family. -/
def finiteCircleField (N : ℕ) (c : ℤ → ℝ → ℂ) (s : ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℂ :=
  ∑ n ∈ frequencyWindow N, c n s * fourier n θ

theorem finiteCircleField_joint_continuous {N : ℕ} {c : ℤ → ℝ → ℂ}
    (hc : ∀ n, Continuous (c n)) :
    Continuous (fun p : ℝ × AddCircle (2 * Real.pi) ↦ finiteCircleField N c p.1 p.2) := by
  unfold finiteCircleField
  apply continuous_finsetSum
  intro n hn
  exact ((hc n).comp continuous_fst).mul ((fourier n).continuous.comp continuous_snd)

theorem finiteCircleField_hasDerivAt {N : ℕ} {c c₁ : ℤ → ℝ → ℂ}
    (hc : ∀ n t, HasDerivAt (c n) (c₁ n t) t) (s : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun t ↦ finiteCircleField N c t θ) (finiteCircleField N c₁ s θ) s := by
  unfold finiteCircleField
  have hfun : (fun t ↦ ∑ n ∈ frequencyWindow N, c n t * fourier n θ) =
      ∑ n ∈ frequencyWindow N, (fun t ↦ c n t * fourier n θ) := by
    funext t
    simp only [Finset.sum_apply]
  rw [hfun]
  have h := HasDerivAt.sum (u := frequencyWindow N)
    (fun n _ ↦ (hc n s).mul_const (fourier n θ))
  exact h

/-- The concrete cutoff field is literally finite synthesis of `finiteCutoffPoissonCoeff`, at
every collar time and circle point. -/
theorem cutoffPoissonRealField_eq_finiteCircleField {a : ℝ} (ha : 0 < a)
    (f : B32 Unit) (N : ℕ) (s : ℝ) :
    (fun θ ↦ (cutoffPoissonRealField ha f () N s θ : ℂ)) =
      finiteCircleField N (finiteCutoffPoissonCoeff ha f () N) s := by
  funext θ
  unfold finiteCircleField finiteCutoffPoissonCoeff cutoffPoissonCoeff
    cutoffPoissonRealField
  push_cast
  rw [ofReal_finitePoissonRealField]
  unfold finitePoissonField
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp [hn]
  ring

/-- First normal coefficient family of the finite cutoff scalar. -/
def finiteNormalCoeff {a : ℝ} (ha : 0 < a) (f : B32 Unit) (N : ℕ)
    (n : ℤ) (s : ℝ) : ℂ :=
  deriv (finiteCutoffPoissonCoeff ha f () N n) s

/-- Second normal coefficient family of the finite cutoff scalar. -/
def finiteSecondNormalCoeff {a : ℝ} (ha : 0 < a) (f : B32 Unit) (N : ℕ)
    (n : ℤ) (s : ℝ) : ℂ :=
  deriv (deriv (finiteCutoffPoissonCoeff ha f () N n)) s

theorem finiteCutoffPoissonCoeff_hasDerivAt {a : ℝ} (ha : 0 < a)
    (f : B32 Unit) (N : ℕ) (n : ℤ) (s : ℝ) :
    HasDerivAt (finiteCutoffPoissonCoeff ha f () N n)
      (finiteNormalCoeff ha f N n s) s := by
  exact ((finiteCutoffPoissonCoeff_contDiff_two ha f () N n).differentiable
    (by norm_num) s).hasDerivAt

theorem finiteNormalCoeff_hasDerivAt {a : ℝ} (ha : 0 < a)
    (f : B32 Unit) (N : ℕ) (n : ℤ) (s : ℝ) :
    HasDerivAt (finiteNormalCoeff ha f N n)
      (finiteSecondNormalCoeff ha f N n s) s := by
  exact ((finiteCutoffPoissonCoeff_contDiff_two ha f () N n).differentiable_deriv_two s).hasDerivAt

/-- The classical normal derivative slice is literally the finite synthesis of the first normal
coefficient family. -/
theorem circleSlice_normal_unscaledFinitePoisson {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ) :
    circleSlice (coordDeriv (unscaledFinitePoisson ha g N i) 0) s =
      finiteCircleField N (finiteNormalCoeff ha (g i) N) s := by
  funext q
  obtain ⟨θ, hθ, rfl⟩ := AddCircle.eq_coe_Ioc q
  rw [circleSlice, AddCircle.liftIoc_coe_apply (by simpa using hθ)]
  have hclass := (slice_normal_hasDerivAt
    ((unscaledFinitePoisson_smooth ha g N i).of_le (by norm_num)) s θ).ofReal_comp
  have hfinite := finiteCircleField_hasDerivAt (N := N)
    (fun n t ↦ finiteCutoffPoissonCoeff_hasDerivAt ha (g i) N n t) s
      (θ : AddCircle (2 * Real.pi))
  have hfun : (fun t ↦ (slice (unscaledFinitePoisson ha g N i) t θ : ℂ)) =
      fun t ↦ finiteCircleField N (finiteCutoffPoissonCoeff ha (g i) () N) t
        (θ : AddCircle (2 * Real.pi)) := by
    funext t
    have hv := congrFun (circleSlice_unscaledFinitePoisson ha g N i t)
      (θ : AddCircle (2 * Real.pi))
    rw [circleSlice, AddCircle.liftIoc_coe_apply (by simpa using hθ)] at hv
    exact hv.trans (congrFun
      (cutoffPoissonRealField_eq_finiteCircleField ha (g i) N t)
      (θ : AddCircle (2 * Real.pi)))
  rw [hfun] at hclass
  change (slice (coordDeriv (unscaledFinitePoisson ha g N i) 0) s θ : ℂ) = _
  exact hclass.unique hfinite

/-- The classical second normal derivative slice is the finite synthesis of the second normal
coefficient family. -/
theorem circleSlice_secondNormal_unscaledFinitePoisson {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ) :
    circleSlice (coordDeriv (coordDeriv (unscaledFinitePoisson ha g N i) 0) 0) s =
      finiteCircleField N (finiteSecondNormalCoeff ha (g i) N) s := by
  funext q
  obtain ⟨θ, hθ, rfl⟩ := AddCircle.eq_coe_Ioc q
  rw [circleSlice, AddCircle.liftIoc_coe_apply (by simpa using hθ)]
  have hsmoothNormal : ContDiff ℝ ∞ (coordDeriv (unscaledFinitePoisson ha g N i) 0) :=
    coordDeriv_contDiff (unscaledFinitePoisson_smooth ha g N i) 0
  have hclass := (slice_normal_hasDerivAt
    (hsmoothNormal.of_le (by norm_num)) s θ).ofReal_comp
  have hfinite := finiteCircleField_hasDerivAt (N := N)
    (fun n t ↦ finiteNormalCoeff_hasDerivAt ha (g i) N n t) s
      (θ : AddCircle (2 * Real.pi))
  have hfun :
      (fun t ↦ (slice (coordDeriv (unscaledFinitePoisson ha g N i) 0) t θ : ℂ)) =
      fun t ↦ finiteCircleField N (finiteNormalCoeff ha (g i) N) t
        (θ : AddCircle (2 * Real.pi)) := by
    funext t
    have hv := congrFun (circleSlice_normal_unscaledFinitePoisson ha g N i t)
      (θ : AddCircle (2 * Real.pi))
    rw [circleSlice, AddCircle.liftIoc_coe_apply (by simpa using hθ)] at hv
    exact hv
  rw [hfun] at hclass
  change (slice (coordDeriv (coordDeriv (unscaledFinitePoisson ha g N i) 0) 0)
    s θ : ℂ) = _
  exact hclass.unique hfinite

/-- Fourier coefficient of a finite circle synthesis. -/
theorem fourierCoeff_finiteCircleField {N : ℕ} {c : ℤ → ℝ → ℂ}
    (s : ℝ) (m : ℤ) :
    fourierCoeff (finiteCircleField N c s) m =
      if m ∈ frequencyWindow N then c m s else 0 := by
  unfold finiteCircleField
  have hint : ∀ n ∈ frequencyWindow N,
      Integrable (fun θ : AddCircle (2 * Real.pi) ↦ c n s * fourier n θ)
        AddCircle.haarAddCircle := by
    intro n hn
    have hcont : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
        c n s * fourier n θ) := continuous_const.mul (fourier n).continuous
    have hi := hcont.continuousOn.integrableOn_compact
      (μ := AddCircle.haarAddCircle)
      (isCompact_univ : IsCompact (univ : Set (AddCircle (2 * Real.pi))))
    rwa [integrableOn_univ] at hi
  have hsum := fourierCoeff.sum (frequencyWindow N)
    (fun (n : ℤ) (θ : AddCircle (2 * Real.pi)) ↦ c n s * fourier n θ) hint
  have hmcoeff := congrFun hsum m
  simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier,
    Pi.single_apply] at hmcoeff
  rw [show (fun θ : AddCircle (2 * Real.pi) ↦
      ∑ n ∈ frequencyWindow N, c n s * fourier n θ) =
      ∑ n ∈ frequencyWindow N,
        (fun θ : AddCircle (2 * Real.pi) ↦ c n s * fourier n θ) by
    funext θ
    simp only [Finset.sum_apply]]
  rw [hmcoeff]
  by_cases hm : m ∈ frequencyWindow N <;> simp [hm]

/-- Fourier coefficients of the literal first normal slice are the derivatives of the finite
cutoff coefficient profiles. -/
theorem circleLp_normal_unscaledFinitePoisson_fourierCoeff {r : ℕ} {a : ℝ}
    (ha : 0 < a) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ) (n : ℤ) :
    fourierCoeff (circleLp
      (coordDeriv_contDiff (unscaledFinitePoisson_smooth ha g N i) 0)
      (coordDeriv_tangentiallyPeriodic
        ((unscaledFinitePoisson_smooth ha g N i).of_le (by norm_num))
        (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) 0) s) n =
      deriv (finiteCutoffPoissonCoeff ha (g i) () N n) s := by
  rw [circleLp_fourierCoeff, circleSlice_normal_unscaledFinitePoisson ha g N i s,
    fourierCoeff_finiteCircleField]
  by_cases hn : n ∈ frequencyWindow N
  · simp [hn, finiteNormalCoeff]
  · simp [hn, finiteCutoffPoissonCoeff_deriv]

/-- Fourier coefficients of the literal second normal slice are the second derivatives of the
finite cutoff coefficient profiles. -/
theorem circleLp_secondNormal_unscaledFinitePoisson_fourierCoeff {r : ℕ} {a : ℝ}
    (ha : 0 < a) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ) (n : ℤ) :
    fourierCoeff (circleLp
      (coordDeriv_contDiff
        (coordDeriv_contDiff (unscaledFinitePoisson_smooth ha g N i) 0) 0)
      (secondCoordDeriv_tangentiallyPeriodic
        ((unscaledFinitePoisson_smooth ha g N i).of_le (by norm_num))
        (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) 0 0) s) n =
      deriv (deriv (finiteCutoffPoissonCoeff ha (g i) () N n)) s := by
  rw [circleLp_fourierCoeff, circleSlice_secondNormal_unscaledFinitePoisson ha g N i s,
    fourierCoeff_finiteCircleField]
  by_cases hn : n ∈ frequencyWindow N
  · simp [hn, finiteSecondNormalCoeff]
  · simp [hn, finiteCutoffPoissonCoeff_second_deriv]

/-- The literal classical finite Poisson jet has exactly the coefficient readings used by the
existing product-collar energy construction. -/
theorem actualJet_unscaledFinitePoisson_fourierReadings {r : ℕ} {a : ℝ}
    (ha : 0 < a) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ) :
    (actualJet (unscaledFinitePoisson_smooth ha g N i)
      (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s).FourierReadings
      (fun n ↦ finiteCutoffPoissonCoeff ha (g i) () N n s)
      (fun n ↦ deriv (finiteCutoffPoissonCoeff ha (g i) () N n) s)
      (fun n ↦ deriv (deriv (finiteCutoffPoissonCoeff ha (g i) () N n)) s) := by
  let hf := unscaledFinitePoisson_smooth ha g N i
  let hp := unscaledFinitePoisson_tangentiallyPeriodic ha g N i
  have hread := actualJet_fourierReadings hf hp s
  constructor
  · exact circleLp_unscaledFinitePoisson_fourierCoeff ha g N i s
  · intro n
    rw [hread.tangential n,
      circleLp_unscaledFinitePoisson_fourierCoeff ha g N i s n]
  · intro n
    rw [hread.tangential₂ n,
      circleLp_unscaledFinitePoisson_fourierCoeff ha g N i s n]
  · exact circleLp_normal_unscaledFinitePoisson_fourierCoeff ha g N i s
  · intro n
    rw [hread.mixed n,
      circleLp_normal_unscaledFinitePoisson_fourierCoeff ha g N i s n]
  · exact circleLp_secondNormal_unscaledFinitePoisson_fourierCoeff ha g N i s

theorem actualCircleH2Jet_eq_of_fourierReadings
    {J K : ProductCollarFullH2Parseval.ActualCircleH2Jet}
    {c cnormal cnormal₂ : ℤ → ℂ}
    (hJ : J.FourierReadings c cnormal cnormal₂)
    (hK : K.FourierReadings c cnormal cnormal₂) : J = K := by
  have hvalue : J.value = K.value := by
    apply circleFourierEquiv.injective
    ext n
    simpa only [circleFourierEquiv_apply] using (hJ.value n).trans (hK.value n).symm
  have htangential : J.tangential = K.tangential := by
    apply circleFourierEquiv.injective
    ext n
    simpa only [circleFourierEquiv_apply] using (hJ.tangential n).trans (hK.tangential n).symm
  have htangential₂ : J.tangential₂ = K.tangential₂ := by
    apply circleFourierEquiv.injective
    ext n
    simpa only [circleFourierEquiv_apply] using
      (hJ.tangential₂ n).trans (hK.tangential₂ n).symm
  have hnormal : J.normal = K.normal := by
    apply circleFourierEquiv.injective
    ext n
    simpa only [circleFourierEquiv_apply] using (hJ.normal n).trans (hK.normal n).symm
  have hmixed : J.mixed = K.mixed := by
    apply circleFourierEquiv.injective
    ext n
    simpa only [circleFourierEquiv_apply] using (hJ.mixed n).trans (hK.mixed n).symm
  have hnormal₂ : J.normal₂ = K.normal₂ := by
    apply circleFourierEquiv.injective
    ext n
    simpa only [circleFourierEquiv_apply] using (hJ.normal₂ n).trans (hK.normal₂ n).symm
  cases J
  cases K
  simp_all only

/-- The complete actual circle jet of the literal finite Poisson scalar equals the previously
synthesized six-slot jet whose integrated energy is already controlled. -/
theorem actualJet_eq_finiteCutoffPoissonJet {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ) :
    actualJet (unscaledFinitePoisson_smooth ha g N i)
      (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s =
      (finiteCutoffPoissonJet ha (g i) () N).slice s := by
  apply actualCircleH2Jet_eq_of_fourierReadings
    (actualJet_unscaledFinitePoisson_fourierReadings ha g N i s)
  exact (finiteCutoffPoissonJet ha (g i) () N).readings s

/-- The integrated energy of the literal classical two-jet is exactly the controlled finite
coefficient energy. -/
theorem integral_actualJet_unscaledFinitePoisson_eq_tsum_fullEnergy
    {r : ℕ} {a : ℝ} (ha : 0 < a) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    (∫ s in (0 : ℝ)..a,
      ProductCollarFullH2Parseval.fullPhysicalSliceEnergy
        (actualJet (unscaledFinitePoisson_smooth ha g N i)
          (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) =
      ∑' n : ℤ, BoundaryCircle.fullProductCollarH2ModeEnergy a
        (finiteCutoffPoissonCoeff ha (g i) () N) n := by
  calc
    _ = ∫ s in (0 : ℝ)..a,
        ProductCollarFullH2Parseval.fullPhysicalSliceEnergy
          ((finiteCutoffPoissonJet ha (g i) () N).slice s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      change ProductCollarFullH2Parseval.fullPhysicalSliceEnergy
        (actualJet (unscaledFinitePoisson_smooth ha g N i)
          (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s) = _
      exact congrArg ProductCollarFullH2Parseval.fullPhysicalSliceEnergy
        (actualJet_eq_finiteCutoffPoissonJet ha g N i s)
    _ = _ := integral_physicalEnergy_finiteCutoffPoissonJet_eq_tsum_fullEnergy
      ha (g i) () N

/-- The established uniform coefficient estimate therefore bounds the genuine classical finite
Poisson jets, not only synthesized Fourier slots. -/
theorem exists_integral_actualJet_unscaledFinitePoisson_le_boundaryNorm
    {r : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Data r (3 / 2)) (N : ℕ) (i : Fin r),
      (∫ s in (0 : ℝ)..a,
        ProductCollarFullH2Parseval.fullPhysicalSliceEnergy
          (actualJet (unscaledFinitePoisson_smooth ha g N i)
            (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) ≤
        15 * C ^ 2 * ‖g i‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_integral_physicalEnergy_finiteCutoffPoissonJet_le_boundaryNorm
      (κ := Unit) ha
  refine ⟨C, hC, fun g N i => ?_⟩
  rw [show (∫ s in (0 : ℝ)..a,
      ProductCollarFullH2Parseval.fullPhysicalSliceEnergy
        (actualJet (unscaledFinitePoisson_smooth ha g N i)
          (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) =
      ∫ s in (0 : ℝ)..a,
        ProductCollarFullH2Parseval.fullPhysicalSliceEnergy
          ((finiteCutoffPoissonJet ha (g i) () N).slice s) by
    apply intervalIntegral.integral_congr
    intro s hs
    change ProductCollarFullH2Parseval.fullPhysicalSliceEnergy
      (actualJet (unscaledFinitePoisson_smooth ha g N i)
        (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s) = _
    exact congrArg ProductCollarFullH2Parseval.fullPhysicalSliceEnergy
      (actualJet_eq_finiteCutoffPoissonJet ha g N i s)]
  exact hbound (g i) () N

end SteklovLean.FinitePoissonCircleJetIdentification

section AxiomCheck

/-- info: 'SteklovLean.FinitePoissonCircleJetIdentification.circleSlice_unscaledFinitePoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCircleJetIdentification.circleSlice_unscaledFinitePoisson

/-- info: 'SteklovLean.FinitePoissonCircleJetIdentification.circleLp_unscaledFinitePoisson_fourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCircleJetIdentification.circleLp_unscaledFinitePoisson_fourierCoeff

/-- info: 'SteklovLean.FinitePoissonCircleJetIdentification.actualJet_value_eq_finiteCutoffPoissonJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCircleJetIdentification.actualJet_value_eq_finiteCutoffPoissonJet

/-- info: 'SteklovLean.FinitePoissonCircleJetIdentification.circleSlice_normal_unscaledFinitePoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCircleJetIdentification.circleSlice_normal_unscaledFinitePoisson

/-- info: 'SteklovLean.FinitePoissonCircleJetIdentification.circleSlice_secondNormal_unscaledFinitePoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCircleJetIdentification.circleSlice_secondNormal_unscaledFinitePoisson

/-- info: 'SteklovLean.FinitePoissonCircleJetIdentification.actualJet_unscaledFinitePoisson_fourierReadings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCircleJetIdentification.actualJet_unscaledFinitePoisson_fourierReadings

/-- info: 'SteklovLean.FinitePoissonCircleJetIdentification.actualJet_eq_finiteCutoffPoissonJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCircleJetIdentification.actualJet_eq_finiteCutoffPoissonJet

/-- info: 'SteklovLean.FinitePoissonCircleJetIdentification.integral_actualJet_unscaledFinitePoisson_eq_tsum_fullEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCircleJetIdentification.integral_actualJet_unscaledFinitePoisson_eq_tsum_fullEnergy

/-- info: 'SteklovLean.FinitePoissonCircleJetIdentification.exists_integral_actualJet_unscaledFinitePoisson_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonCircleJetIdentification.exists_integral_actualJet_unscaledFinitePoisson_le_boundaryNorm

end AxiomCheck
