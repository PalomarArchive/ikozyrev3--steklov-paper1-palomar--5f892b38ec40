module

public import SteklovLean.BoundaryRealL2
public import SteklovLean.BoundarySobolevInclusion
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-!
# Actual boundary Fourier realization

This module identifies real `L²` data on a finite union of round circles with the
conjugate-symmetric zero-order Fourier coefficient carrier used by Paper 1.
-/

open MeasureTheory
open scoped ComplexConjugate ENNReal

noncomputable section

namespace SteklovLean.BoundaryCircle

theorem finiteJapDensity_zero (κ : Type*) : finiteJapDensity κ 0 = 1 := by
  funext p
  simp [finiteJapDensity]

theorem finiteHsMeasure_zero (κ : Type*) [MeasurableSpace κ] :
    finiteHsMeasure κ 0 = Measure.count := by
  rw [finiteHsMeasure, finiteJapDensity_zero, withDensity_one]

namespace LpCount

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem memlp_of_Lp (f : Lp ℂ 2 (Measure.count : Measure α)) :
    Memℓp (fun i => f i) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h := (L2.integrable_inner (𝕜 := ℂ) f f).hasFiniteIntegral
  rw [hasFiniteIntegral_count_iff] at h
  simpa [inner_self_eq_norm_sq] using h

/-- On a countable discrete space, measure-theoretic `L²` is the usual sequence `ℓ²`.

This bridge is absent from Mathlib at present (`LpEquiv.lean` records it as a TODO), so the
specialized `p = 2` version needed for the boundary Fourier realization is supplied here. -/
noncomputable def toLp : Lp ℂ 2 (Measure.count : Measure α) → lp (fun _ : α => ℂ) 2 :=
  fun f => ⟨fun i => f i, by exact memlp_of_Lp f⟩

@[simp] theorem toLp_apply (f : Lp ℂ 2 (Measure.count : Measure α)) (i : α) :
    toLp f i = f i := rfl

private theorem toLp_add (f g : Lp ℂ 2 (Measure.count : Measure α)) :
    toLp (f + g) = toLp f + toLp g := by
  ext i
  have h := Lp.coeFn_add f g
  exact ((ae_iff_of_countable (μ := (Measure.count : Measure α))).mp h) i (by simp)

private theorem toLp_smul (c : ℂ) (f : Lp ℂ 2 (Measure.count : Measure α)) :
    toLp (c • f) = c • toLp f := by
  ext i
  have h := Lp.coeFn_smul c f
  exact ((ae_iff_of_countable (μ := (Measure.count : Measure α))).mp h) i (by simp)

private theorem inner_map (f g : Lp ℂ 2 (Measure.count : Measure α)) :
    inner ℂ (toLp f) (toLp g) = inner ℂ f g := by
  rw [lp.inner_eq_tsum, L2.inner_def,
    integral_countable (L2.integrable_inner (𝕜 := ℂ) f g)]
  simp

private theorem norm_map (f : Lp ℂ 2 (Measure.count : Measure α)) : ‖toLp f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    @norm_sq_eq_re_inner ℂ _ _ _ _ (toLp f),
    @norm_sq_eq_re_inner ℂ _ _ _ _ f, inner_map]

/-- The canonical isometric embedding of counting-measure `L²` into sequence `ℓ²`. -/
noncomputable def linearIsometry :
    Lp ℂ 2 (Measure.count : Measure α) →ₗᵢ[ℂ] lp (fun _ : α => ℂ) 2 where
  toFun := toLp
  map_add' := by exact toLp_add
  map_smul' := by exact toLp_smul
  norm_map' := by exact norm_map

private theorem measurable_fun (a : α → ℂ) : StronglyMeasurable a := by
  exact (measurable_of_countable a).stronglyMeasurable

public theorem memLp_of_memlp (a : lp (fun _ : α => ℂ) 2) :
    MemLp (fun i => a i) 2 (Measure.count : Measure α) := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_fun a).aestronglyMeasurable]
  rw [integrable_count_iff]
  simpa using (lp.memℓp a).summable (by norm_num)

public noncomputable def ofLp (a : lp (fun _ : α => ℂ) 2) :
    Lp ℂ 2 (Measure.count : Measure α) :=
  (memLp_of_memlp a).toLp (fun i => a i)

private theorem toLp_ofLp (a : lp (fun _ : α => ℂ) 2) : toLp (ofLp a) = a := by
  ext i
  have h := (memLp_of_memlp a).coeFn_toLp
  exact ((ae_iff_of_countable (μ := (Measure.count : Measure α))).mp h) i (by simp)

private theorem ofLp_toLp (f : Lp ℂ 2 (Measure.count : Measure α)) : ofLp (toLp f) = f := by
  apply Lp.ext
  exact (memLp_of_memlp (toLp f)).coeFn_toLp.trans Filter.EventuallyEq.rfl

/-- The genuine complex-linear isometric equivalence between counting-measure `L²` and
sequence `ℓ²`, specialized to the exponent used by Fourier series. -/
noncomputable def linearIsometryEquiv :
    Lp ℂ 2 (Measure.count : Measure α) ≃ₗᵢ[ℂ] lp (fun _ : α => ℂ) 2 where
  toFun := toLp
  invFun := ofLp
  left_inv := by exact ofLp_toLp
  right_inv := by exact toLp_ofLp
  map_add' := by exact toLp_add
  map_smul' := by exact toLp_smul
  norm_map' := by exact norm_map

end LpCount

/-- At zero Sobolev order, the weighted Fourier coefficient carrier is exactly ordinary `ℓ²`.

The proof keeps the measure transport explicit, rather than asking Lean to eliminate through the
dependent `Lp` subtype after rewriting `finiteHsMeasure κ 0`. -/
noncomputable def finiteHsZeroEquivLp (κ : Type*) [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] :
    FiniteHs κ 0 ≃ₗᵢ[ℂ] lp (fun _ : κ × ℤ => ℂ) 2 := by
  let h : finiteHsMeasure κ 0 = (Measure.count : Measure (κ × ℤ)) :=
    finiteHsMeasure_zero κ
  let toMP : MeasurePreserving (id : κ × ℤ → κ × ℤ)
      Measure.count (finiteHsMeasure κ 0) := by
    refine ⟨measurable_id, ?_⟩
    simpa only [Measure.map_id] using h.symm
  let invMP : MeasurePreserving (id : κ × ℤ → κ × ℤ)
      (finiteHsMeasure κ 0) Measure.count := by
    refine ⟨measurable_id, ?_⟩
    simpa only [Measure.map_id] using h
  let toLI : FiniteHs κ 0 →ₗᵢ[ℂ] Lp ℂ 2 Measure.count :=
    Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ id toMP
  let invLI : Lp ℂ 2 Measure.count →ₗᵢ[ℂ] FiniteHs κ 0 :=
    Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ id invMP
  let measureEquiv : FiniteHs κ 0 ≃ₗᵢ[ℂ] Lp ℂ 2 Measure.count :=
    { toFun := toLI
      invFun := invLI
      left_inv := by
        intro f
        change Lp.compMeasurePreserving id invMP
          (Lp.compMeasurePreserving id toMP f) = f
        simpa [toLI, invLI, Function.comp_def] using
          (Lp.compMeasurePreserving_comp_apply (g := f) toMP invMP).symm
      right_inv := by
        intro f
        change Lp.compMeasurePreserving id toMP
          (Lp.compMeasurePreserving id invMP f) = f
        simpa [toLI, invLI, Function.comp_def] using
          (Lp.compMeasurePreserving_comp_apply (g := f) invMP toMP).symm
      map_add' := toLI.map_add
      map_smul' := toLI.map_smul
      norm_map' := toLI.norm_map }
  exact measureEquiv.trans LpCount.linearIsometryEquiv

theorem finiteHsZeroEquivLp_apply (κ : Type*) [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (f : FiniteHs κ 0) (p : κ × ℤ) :
    finiteHsZeroEquivLp κ f p = f p := by
  let h : finiteHsMeasure κ 0 = (Measure.count : Measure (κ × ℤ)) :=
    finiteHsMeasure_zero κ
  let toMP : MeasurePreserving (id : κ × ℤ → κ × ℤ)
      Measure.count (finiteHsMeasure κ 0) := by
    refine ⟨measurable_id, ?_⟩
    simpa only [Measure.map_id] using h.symm
  change (Lp.compMeasurePreserving id toMP f) p = f p
  have hae := Lp.coeFn_compMeasurePreserving f toMP
  exact ((ae_iff_of_countable (μ := (Measure.count : Measure (κ × ℤ)))).mp hae) p (by simp)

theorem finiteHsZeroEquivLp_symm_apply (κ : Type*) [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (a : lp (fun _ : κ × ℤ => ℂ) 2) (p : κ × ℤ) :
    (finiteHsZeroEquivLp κ).symm a p = a p := by
  have h := finiteHsZeroEquivLp_apply κ ((finiteHsZeroEquivLp κ).symm a) p
  simpa using h.symm

open SteklovLean.CircleFourierL2
open SteklovLean.BoundaryRealL2

/-- The genuine Fourier coordinates of the complexification of a real `L²` circle class have
the expected conjugate symmetry. -/
theorem circleFourierEquiv_complexify_conjugateSymmetric
    (f : CircleL2) (n : ℤ) :
    circleFourierEquiv (complexify f) (-n) =
      conj (circleFourierEquiv (complexify f) n) := by
  rw [circleFourierEquiv_apply, circleFourierEquiv_apply]
  have hc : (complexify f : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure]
      (fun x => (f x : ℂ)) := by
    simpa [complexify] using ContinuousLinearMap.coeFn_compLpL
      (@RCLike.ofRealCLM ℂ _) f
  rw [fourierCoeff_congr_ae hc]
  exact fourierCoeff_neg_eq_conj_of_real (fun x => f x) n

/-- Complexifying a real `L²` class does not change its Hilbert norm. -/
theorem norm_complexify (f : CircleL2) : ‖complexify f‖ = ‖f‖ := by
  have hc : (complexify f : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure]
      (fun x => (f x : ℂ)) := by
    simpa [complexify] using ContinuousLinearMap.coeFn_compLpL
      (@RCLike.ofRealCLM ℂ _) f
  have hi : inner ℂ (complexify f) (complexify f) =
      (inner ℝ f f : ℂ) := by
    rw [L2.inner_def, L2.inner_def]
    calc
      (∫ x, inner ℂ ((complexify f) x) ((complexify f) x) ∂CircleMeasure) =
          ∫ x, ((inner ℝ (f x) (f x) : ℝ) : ℂ) ∂CircleMeasure := by
            apply integral_congr_ae
            filter_upwards [hc] with x hx
            rw [hx]
            rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
            norm_cast
      _ = Complex.ofReal (∫ x, inner ℝ (f x) (f x) ∂CircleMeasure) :=
        integral_ofReal (𝕜 := ℂ) (μ := CircleMeasure)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    @norm_sq_eq_re_inner ℂ _ _ _ _ (complexify f),
    @norm_sq_eq_re_inner ℝ _ _ _ _ f, hi]
  norm_cast

/-- Pointwise complex conjugation on circle `L²`, viewed as a real-linear map. -/
noncomputable def conjugateCircleLp : ComplexCircleL2 →L[ℝ] ComplexCircleL2 :=
  (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.compLpL 2 CircleMeasure

theorem circleFourierEquiv_conjugateCircleLp (g : ComplexCircleL2) (n : ℤ) :
    circleFourierEquiv (conjugateCircleLp g) n =
      conj (circleFourierEquiv g (-n)) := by
  rw [circleFourierEquiv_apply, circleFourierEquiv_apply]
  have hc : (conjugateCircleLp g : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure]
      (fun x => conj (g x)) := by
    simpa [conjugateCircleLp] using ContinuousLinearMap.coeFn_compLpL
      (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap g
  rw [fourierCoeff_congr_ae hc]
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [smul_eq_mul]

/-- Real part of a complex circle `L²` class. -/
noncomputable def realPartCircleLp : ComplexCircleL2 →L[ℝ] CircleL2 :=
  Complex.reCLM.compLpL 2 CircleMeasure

theorem complexify_realPartCircleLp (g : ComplexCircleL2) :
    complexify (realPartCircleLp g) =
      (2 : ℂ)⁻¹ • (g + conjugateCircleLp g) := by
  apply Lp.ext
  filter_upwards [
    ContinuousLinearMap.coeFn_compLpL Complex.reCLM g,
    ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) (realPartCircleLp g),
    ContinuousLinearMap.coeFn_compLpL
      (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap g,
    Lp.coeFn_add g (conjugateCircleLp g),
    Lp.coeFn_smul (2 : ℂ)⁻¹ (g + conjugateCircleLp g)]
    with x hre hcx hconj hadd hsmul
  simp only [complexify, realPartCircleLp, conjugateCircleLp] at hre hcx hconj hadd hsmul ⊢
  rw [hcx, hre, hsmul, Pi.smul_apply, hadd, Pi.add_apply, hconj]
  apply Complex.ext <;> simp <;> ring

theorem circleFourierEquiv_complexify_realPart_synthesize
    (a : lp (fun _ : ℤ => ℂ) 2)
    (ha : ∀ n : ℤ, a (-n) = (starRingEnd ℂ) (a n)) :
    circleFourierEquiv (complexify (realPartCircleLp (circleSynthesize a))) = a := by
  rw [complexify_realPartCircleLp, map_smul, map_add]
  ext n
  rw [circleFourierEquiv_circleSynthesize]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add]
  change (2 : ℂ)⁻¹ * (a n +
    circleFourierEquiv (conjugateCircleLp (circleSynthesize a)) n) = a n
  rw [circleFourierEquiv_conjugateCircleLp,
    circleFourierEquiv_circleSynthesize]
  have hback : (starRingEnd ℂ) (a (-n)) = a n := by
    calc
      (starRingEnd ℂ) (a (-n)) = (starRingEnd ℂ) ((starRingEnd ℂ) (a n)) :=
        congrArg (starRingEnd ℂ) (ha n)
      _ = a n := Complex.conj_conj _
  rw [hback]
  ring

section FiniteBoundary

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

private theorem boundaryFourierCoeff_memlp (f : BoundaryL2 κ) :
    Memℓp (fun p : κ × ℤ => circleFourierEquiv (complexify (f p.1)) p.2) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  rw [summable_prod_of_nonneg (fun _ => by positivity)]
  constructor
  · intro k
    simpa using (lp.memℓp (circleFourierEquiv (complexify (f k)))).summable
      (by norm_num)
  · exact summable_of_hasFiniteSupport (Set.toFinite _)

/-- Genuine Fourier coefficients of an actual real `L²` field on finitely many circles, as one
flat square-summable coefficient vector indexed by component and frequency. -/
noncomputable def boundaryFourierLp (f : BoundaryL2 κ) :
    lp (fun _ : κ × ℤ => ℂ) 2 :=
  ⟨fun p => circleFourierEquiv (complexify (f p.1)) p.2,
    by exact boundaryFourierCoeff_memlp f⟩

@[simp] theorem boundaryFourierLp_apply (f : BoundaryL2 κ) (p : κ × ℤ) :
    boundaryFourierLp f p = circleFourierEquiv (complexify (f p.1)) p.2 := rfl

theorem boundaryFourierLp_conjugateSymmetric (f : BoundaryL2 κ) (p : κ × ℤ) :
    boundaryFourierLp f (p.1, -p.2) = conj (boundaryFourierLp f p) := by
  exact circleFourierEquiv_complexify_conjugateSymmetric (f p.1) p.2

theorem norm_boundaryFourierLp (f : BoundaryL2 κ) : ‖boundaryFourierLp f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2 (fun _ : κ => CircleL2)]
  have hflat := (lp.memℓp (boundaryFourierLp f)).summable (by norm_num)
  have hflat2 : Summable fun p : κ × ℤ => ‖boundaryFourierLp f p‖ ^ 2 := by
    simpa using hflat
  rw [show ‖boundaryFourierLp f‖ ^ 2 =
      ∑' p : κ × ℤ, ‖boundaryFourierLp f p‖ ^ 2 by
        simpa using lp.norm_rpow_eq_tsum (by norm_num) (boundaryFourierLp f),
    hflat2.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro k hk
  change (∑' n : ℤ, ‖circleFourierEquiv (complexify (f k)) n‖ ^ 2) = ‖f k‖ ^ 2
  rw [← show ‖circleFourierEquiv (complexify (f k))‖ ^ 2 =
      ∑' n : ℤ, ‖circleFourierEquiv (complexify (f k)) n‖ ^ 2 by
        simpa using lp.norm_rpow_eq_tsum (by norm_num)
          (circleFourierEquiv (complexify (f k)))]
  rw [circleFourierEquiv.norm_map, norm_complexify]

private theorem boundaryFourierLp_add (f g : BoundaryL2 κ) :
    boundaryFourierLp (f + g) = boundaryFourierLp f + boundaryFourierLp g := by
  ext p
  simp [boundaryFourierLp_apply]

private theorem boundaryFourierLp_smul (r : ℝ) (f : BoundaryL2 κ) :
    boundaryFourierLp (r • f) = r • boundaryFourierLp f := by
  ext p
  simp only [boundaryFourierLp_apply, PiLp.smul_apply, map_smul]
  change circleFourierEquiv (r • complexify (f p.1)) p.2 =
    (r : ℂ) * circleFourierEquiv (complexify (f p.1)) p.2
  have hrsmul : r • complexify (f p.1) = (r : ℂ) • complexify (f p.1) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul r (complexify (f p.1)),
      Lp.coeFn_smul (r : ℂ) (complexify (f p.1))] with x hreal hcomplex
    rw [hreal, hcomplex]
    rfl
  rw [hrsmul]
  simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using congrArg (fun a => a p.2)
    (circleFourierEquiv.map_smul (r : ℂ) (complexify (f p.1)))

/-- The actual boundary Fourier transform as a real-linear isometric embedding into the flat
coefficient `ℓ²` space. -/
noncomputable def boundaryFourierLpLinearIsometry :
    BoundaryL2 κ →ₗᵢ[ℝ] lp (fun _ : κ × ℤ => ℂ) 2 where
  toFun := boundaryFourierLp
  map_add' := by exact boundaryFourierLp_add
  map_smul' := by exact boundaryFourierLp_smul
  norm_map' := norm_boundaryFourierLp

/-- The actual Fourier transform, transported to the package's zero-order weighted carrier. -/
noncomputable def boundaryFourierFiniteHs (f : BoundaryL2 κ) : FiniteHs κ 0 :=
  (finiteHsZeroEquivLp κ).symm (boundaryFourierLp f)

theorem boundaryFourierFiniteHs_conjugateSymmetric (f : BoundaryL2 κ) :
    boundaryFourierFiniteHs f ∈ conjugateSymmetricSubmodule (κ := κ) (s := (0 : ℝ)) := by
  intro p
  simp only [boundaryFourierFiniteHs]
  rw [finiteHsZeroEquivLp_symm_apply, finiteHsZeroEquivLp_symm_apply]
  exact boundaryFourierLp_conjugateSymmetric f p

private theorem finiteHsZeroEquivLp_symm_real_smul (r : ℝ)
    (a : lp (fun _ : κ × ℤ => ℂ) 2) :
    (finiteHsZeroEquivLp κ).symm (r • a) =
      r • (finiteHsZeroEquivLp κ).symm a := by
  apply Lp.ext
  have hr := Lp.coeFn_smul r ((finiteHsZeroEquivLp κ).symm a)
  filter_upwards [hr] with p hp
  rw [finiteHsZeroEquivLp_symm_apply]
  rw [hp]
  change (r : ℂ) * a p = (r : ℂ) * ((finiteHsZeroEquivLp κ).symm a) p
  rw [finiteHsZeroEquivLp_symm_apply]

/-- Genuine real-linear isometric Fourier analysis from the actual boundary `L²` space into the
conjugate-symmetric zero-order coefficient carrier.  Surjectivity is the remaining synthesis
theorem below, not an input to this map. -/
noncomputable def boundaryFourierRealLinearIsometry :
    BoundaryL2 κ →ₗᵢ[ℝ] ConjugateSymmetricFiniteHs κ 0 where
  toFun f := ⟨boundaryFourierFiniteHs f, boundaryFourierFiniteHs_conjugateSymmetric f⟩
  map_add' f g := by
    apply Subtype.ext
    apply (finiteHsZeroEquivLp κ).injective
    simp [boundaryFourierFiniteHs, boundaryFourierLp_add]
  map_smul' r f := by
    apply Subtype.ext
    simp only [boundaryFourierFiniteHs, boundaryFourierLp_smul]
    exact finiteHsZeroEquivLp_symm_real_smul r (boundaryFourierLp f)
  norm_map' f := by
    change ‖(finiteHsZeroEquivLp κ).symm (boundaryFourierLp f)‖ = ‖f‖
    rw [(finiteHsZeroEquivLp κ).symm.norm_map, norm_boundaryFourierLp]

private theorem flatSlice_memlp (a : lp (fun _ : κ × ℤ => ℂ) 2) (k : κ) :
    Memℓp (fun n : ℤ => a (k, n)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h := (lp.memℓp a).summable (by norm_num)
  have h2 : Summable fun p : κ × ℤ => ‖a p‖ ^ 2 := by simpa using h
  simpa using h2.prod_factor k

/-- Restriction of a flat finite-boundary coefficient vector to one boundary component. -/
noncomputable def flatSlice (a : lp (fun _ : κ × ℤ => ℂ) 2) (k : κ) :
    lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun n => a (k, n), by exact flatSlice_memlp a k⟩

@[simp] theorem flatSlice_apply (a : lp (fun _ : κ × ℤ => ℂ) 2) (k : κ) (n : ℤ) :
    flatSlice a k n = a (k, n) := rfl

private theorem flatSlice_conjugateSymmetric
    (y : ConjugateSymmetricFiniteHs κ 0) (k : κ) (n : ℤ) :
    flatSlice (finiteHsZeroEquivLp κ y.1) k (-n) =
      (starRingEnd ℂ) (flatSlice (finiteHsZeroEquivLp κ y.1) k n) := by
  rw [flatSlice_apply, flatSlice_apply,
    finiteHsZeroEquivLp_apply, finiteHsZeroEquivLp_apply]
  exact y.2 (k, n)

/-- Fourier synthesis of conjugate-symmetric coefficient data as an actual real boundary `L²`
field, component by component. -/
noncomputable def boundaryRealSynthesize
    (y : ConjugateSymmetricFiniteHs κ 0) : BoundaryL2 κ :=
  WithLp.toLp 2 (fun k => realPartCircleLp
    (circleSynthesize (flatSlice (finiteHsZeroEquivLp κ y.1) k)))

theorem boundaryFourierLp_boundaryRealSynthesize
    (y : ConjugateSymmetricFiniteHs κ 0) :
    boundaryFourierLp (boundaryRealSynthesize y) = finiteHsZeroEquivLp κ y.1 := by
  ext p
  rw [boundaryFourierLp_apply]
  change circleFourierEquiv
      (complexify (realPartCircleLp
        (circleSynthesize (flatSlice (finiteHsZeroEquivLp κ y.1) p.1)))) p.2 =
    finiteHsZeroEquivLp κ y.1 p
  have hsyn := circleFourierEquiv_complexify_realPart_synthesize
    (flatSlice (finiteHsZeroEquivLp κ y.1) p.1)
    (flatSlice_conjugateSymmetric y p.1)
  exact congrArg (fun a => a p.2) hsyn

theorem boundaryFourierRealLinearIsometry_surjective :
    Function.Surjective (boundaryFourierRealLinearIsometry (κ := κ)) := by
  intro y
  refine ⟨boundaryRealSynthesize y, ?_⟩
  apply Subtype.ext
  apply (finiteHsZeroEquivLp κ).injective
  change (finiteHsZeroEquivLp κ)
      ((finiteHsZeroEquivLp κ).symm (boundaryFourierLp (boundaryRealSynthesize y))) =
    finiteHsZeroEquivLp κ y.1
  rw [(finiteHsZeroEquivLp κ).apply_symm_apply,
    boundaryFourierLp_boundaryRealSynthesize]

/-- The genuine real-linear isometric Fourier equivalence between actual `L²` data on a finite
union of round circles and the package's conjugate-symmetric `s = 0` coefficient carrier. -/
noncomputable def boundaryFourierRealEquiv :
    BoundaryL2 κ ≃ₗᵢ[ℝ] ConjugateSymmetricFiniteHs κ 0 :=
  LinearIsometryEquiv.ofSurjective boundaryFourierRealLinearIsometry
    boundaryFourierRealLinearIsometry_surjective

end FiniteBoundary

end SteklovLean.BoundaryCircle

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.boundaryFourierRealEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.boundaryFourierRealEquiv

end AxiomCheck
