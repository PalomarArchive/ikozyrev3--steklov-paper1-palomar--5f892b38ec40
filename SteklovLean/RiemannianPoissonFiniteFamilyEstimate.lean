module

public import SteklovLean.RiemannianPoissonLocalSecondEstimate
public import SteklovLean.SmoothCompactRiemannianHessianSupportNorm
public import SteklovLean.SmoothCompactRiemannianHessianSub
public import SteklovLean.FullChartPoissonFiniteFamilyEstimate
public import SteklovLean.RiemannianPoissonW22Carrier
public import SteklovLean.SmoothCompactRiemannianLaplacian

@[expose] public section

/-!
# Finite intrinsic Poisson family estimate

The same-collar local first- and second-order estimates are assembled in the
intrinsic metric-compatible `W²,²` carrier.  No immersion is used.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Function Filter
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonFiniteFamilyEstimate

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartH32PoissonPlateauPush FullChartPoissonFiniteTrace
open FullChartAffineWeakJet FiniteCircleSobolevSynthesis
open FinitePoissonFieldAlgebra
open HalfSpacePlateauJetMultiplier FinitePoissonPlateauCompactEnergy
open ScaledClassicalJet FinitePoissonClassicalJet
open GenuineWeakW22 InvariantWeakW22
open SecondOrderPre
open SmoothCompactRiemannianHessianFields SmoothCompactRiemannianHessianSupportNorm
open SmoothCompactRiemannianHessianSub
open RiemannianPoissonW12Carrier RiemannianPoissonLocalSecondEstimate
open WeakW12Carrier WeakW12PlaneNorm WeakW12Quadratic
open FullChartPoissonFiniteFamilyEstimate

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- One local Poisson scalar in the canonical intrinsic compatible `W²,²` carrier. -/
def localCarrier {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (k : Fin r) :
    RiemannianCompatibleWeakW22.CompatibleWeakW22
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e)) :=
  ofSmoothCompact (I e) mu (b e) rho delta hE hrho hpos (C.fullAtlas (I e))
    (surfacePlateauLocalPoisson e C P Q R ha scale g N k)
    (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N k)
    (surfacePlateauLocalPoisson_compactSupport e C P Q R ha scale g N k)

/-- The local second-order norm is bounded by twice the first-order carrier
norm plus the Hessian term on the support core. -/
theorem norm_localCarrier_le_two_mul_localWeak_add_hessian
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (k : Fin r) :
    ‖localCarrier e mu C rho delta hE hrho hpos P Q R ha scale g N k‖ ≤
      2 * ‖localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k‖ +
      weakLpTerm
        (hessianHilbertSchmidtNorm (I e) hE
          (RiemannianLeviCivita.connection (M := M) (I e))
          (surfacePlateauLocalPoisson e C P Q R ha scale g N k))
        ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) := by
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N k
  let w := localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k
  unfold localCarrier
  rw [norm_ofSmoothCompact_eq_restrict (I e) mu (b e) rho delta hE hrho hpos
    (C.fullAtlas (I e)) (surfacePlateauLocalPoisson e C P Q R ha scale g N k)
    (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N k)
    (surfacePlateauLocalPoisson_compactSupport e C P Q R ha scale g N k)
    (P k).core ((surfacePlateauLocalPoisson_support e C P Q R ha scale g N k).trans
      (P k).region_subset_core)]
  have hraw := raw_localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k
  have hv : weakLpTerm f ((MS.mu0 (I e) mu (b e) rho delta).restrict (P k).core) ≤ ‖w‖ := by
    have hm := InvariantWeakWeightInclusion.weakLpTerm_mono
      (ν := (MS.mu0 (I e) mu (b e) rho delta).restrict (P k).core)
      (ν' := MS.mu0 (I e) mu (b e) rho delta) Measure.restrict_le_self
      (WeakW12Carrier.data (I e) mu (b e) w).value_mem
    apply hm.trans
    rw [WeakW12Quadratic.norm_eq_energyNorm, WeakW12Quadratic.energyNorm]
    rw [hraw]
    dsimp only
    let V := weakLpTerm f (MS.mu0 (I e) mu (b e) rho delta)
    let G := weakLpTerm (fun p ↦ ‖mvfderiv (I e) f p‖) (MS.mu1 (I e) mu (b e) rho delta)
    change V ≤ Real.sqrt (V ^ 2 + G ^ 2)
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ V ^ 2 + G ^ 2),
      Real.sqrt_nonneg (V ^ 2 + G ^ 2),
      weakLpTerm_nonneg f (MS.mu0 (I e) mu (b e) rho delta)]
  have hg : weakLpTerm (Pointwise.dfNorm (I e) f)
      ((MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core) ≤ ‖w‖ := by
    have hm := InvariantWeakWeightInclusion.weakLpTerm_mono
      (ν := (MS.mu1 (I e) mu (b e) rho delta).restrict (P k).core)
      (ν' := MS.mu1 (I e) mu (b e) rho delta) Measure.restrict_le_self
      (WeakW12Carrier.data (I e) mu (b e) w).gradient_mem
    apply hm.trans
    rw [WeakW12Quadratic.norm_eq_energyNorm, WeakW12Quadratic.energyNorm]
    rw [hraw]
    dsimp only [Pointwise.dfNorm]
    let V := weakLpTerm f (MS.mu0 (I e) mu (b e) rho delta)
    let G := weakLpTerm (fun p ↦ ‖mvfderiv (I e) f p‖) (MS.mu1 (I e) mu (b e) rho delta)
    change G ≤ Real.sqrt (V ^ 2 + G ^ 2)
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ V ^ 2 + G ^ 2),
      Real.sqrt_nonneg (V ^ 2 + G ^ 2),
      weakLpTerm_nonneg (fun p ↦ ‖mvfderiv (I e) f p‖)
        (MS.mu1 (I e) mu (b e) rho delta)]
  linarith

/-- The intrinsic second-order approximant obtained by summing the local
canonical carriers with patch-dependent collar widths. -/
def familyCarrier (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    RiemannianCompatibleWeakW22.CompatibleWeakW22
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e)) :=
  ∑ k, localCarrier e mu C rho delta hE hrho hpos P Q R
    (ha k) scale g N k

@[simp] theorem localCarrier_fn {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (k : Fin r) :
    (InvariantWeakW22T.raw (I e) mu (b e)
      (localCarrier e mu C rho delta hE hrho hpos P Q R
        ha scale g N k).1).fn =
      surfacePlateauLocalPoisson e C P Q R ha scale g N k := rfl

/-- Canonical local intrinsic carriers preserve subtraction of boundary data. -/
theorem localCarrier_sub {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g d : Data r (3 / 2)) (N : ℕ) (k : Fin r) :
    localCarrier e mu C rho delta hE hrho hpos P Q R ha scale (g - d) N k =
      localCarrier e mu C rho delta hE hrho hpos P Q R ha scale g N k -
        localCarrier e mu C rho delta hE hrho hpos P Q R ha scale d N k := by
  let fg := surfacePlateauLocalPoisson e C P Q R ha scale g N k
  let fd := surfacePlateauLocalPoisson e C P Q R ha scale d N k
  let ft := surfacePlateauLocalPoisson e C P Q R ha scale (g - d) N k
  have ht : ft = fg - fd :=
    surfacePlateauLocalPoisson_sub e C P Q R ha scale g d N k
  apply Subtype.ext
  apply Subtype.ext
  apply WeakW22Raw.ext
  · exact ht
  · funext p
    change mvfderiv (I e) ft p = mvfderiv (I e) fg p - mvfderiv (I e) fd p
    rw [ht, mvfderiv_sub
      ((surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N k).mdifferentiable
        (by norm_num) p)
      ((surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale d N k).mdifferentiable
        (by norm_num) p)]
  · funext p
    change intrinsicHessianField (I e) ft p =
      intrinsicHessianField (I e) fg p - intrinsicHessianField (I e) fd p
    rw [ht]
    exact intrinsicHessianField_sub (I e)
      (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N k)
      (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale d N k) p
  · funext n i p
    change mvfderiv (I e) ft p _ = mvfderiv (I e) fg p _ - mvfderiv (I e) fd p _
    rw [ht, mvfderiv_sub
      ((surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N k).mdifferentiable
        (by norm_num) p)
      ((surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale d N k).mdifferentiable
        (by norm_num) p)]
    rfl
  · funext n i j p
    change intrinsicHessianField (I e) ft p _ _ +
        WeakCotangentTransition.basisCovector (b e)
          (fun q ↦ mvfderiv (I e) ft p (chartFrameFib (I e) _ p ((b e) q))) _ =
      (intrinsicHessianField (I e) fg p _ _ +
        WeakCotangentTransition.basisCovector (b e)
          (fun q ↦ mvfderiv (I e) fg p (chartFrameFib (I e) _ p ((b e) q))) _) -
      (intrinsicHessianField (I e) fd p _ _ +
        WeakCotangentTransition.basisCovector (b e)
          (fun q ↦ mvfderiv (I e) fd p (chartFrameFib (I e) _ p ((b e) q))) _)
    rw [ht, intrinsicHessianField_sub (I e)
      (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N k)
      (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale d N k) p]
    rw [mvfderiv_sub
      ((surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N k).mdifferentiable
        (by norm_num) p)
      ((surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale d N k).mdifferentiable
        (by norm_num) p)]
    simp only [ContinuousLinearMap.sub_apply,
      WeakCotangentTransition.basisCovector_apply, Fin.sum_univ_two]
    ring
  · funext n i j p
    change intrinsicHessianField (I e) ft p _ _ =
      intrinsicHessianField (I e) fg p _ _ - intrinsicHessianField (I e) fd p _ _
    rw [ht]
    rw [intrinsicHessianField_sub (I e)
      (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N k)
      (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale d N k) p]
    rfl

/-- A later Fourier window applied to already truncated data gives the same
canonical local intrinsic carrier. -/
theorem localCarrier_poissonTruncData_of_le {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) {N L : ℕ} (hNL : N ≤ L) (k : Fin r) :
    localCarrier e mu C rho delta hE hrho hpos P Q R ha scale
        (FiniteDataPoissonTruncation.poissonTruncData g N) L k =
      localCarrier e mu C rho delta hE hrho hpos P Q R ha scale g N k := by
  unfold localCarrier
  apply ofSmoothCompact_congr (I e) mu (b e) rho delta hE hrho hpos
    (C.fullAtlas (I e))
  exact surfacePlateauLocalPoisson_poissonTruncData_of_le
    e C P Q R ha scale g hNL k

/-- Subtraction of boundary data is literal subtraction of the assembled
intrinsic carriers. -/
theorem familyCarrier_sub (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g d : Data r (3 / 2)) (N : ℕ) :
    familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale (g - d) N =
      familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N -
        familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale d N := by
  unfold familyCarrier
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  exact localCarrier_sub e mu C rho delta hE hrho hpos P Q R
    (ha k) scale g d N k

/-- Exact Fourier-tail identity for the intrinsic second-order family. -/
theorem familyCarrier_sub_eq_tail (a : Fin r → ℝ) (ha : ∀ k, 0 < a k)
    (scale : ℝ) (g : Data r (3 / 2)) {N L : ℕ} (hNL : N ≤ L) :
    familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g L -
        familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N =
      familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale
        (g - FiniteDataPoissonTruncation.poissonTruncData g N) L := by
  have htrunc : familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale
      (FiniteDataPoissonTruncation.poissonTruncData g N) L =
      familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N := by
    unfold familyCarrier
    apply Finset.sum_congr rfl
    intro k _
    exact localCarrier_poissonTruncData_of_le e mu C rho delta hE hrho hpos
      P Q R (ha k) scale g hNL k
  rw [← htrunc, ← familyCarrier_sub]

/-- The assembled carrier represents the literal finite Poisson scalar used
by the boundary approximation. -/
theorem familyCarrier_fn (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    (InvariantWeakW22T.raw (I e) mu (b e)
      (familyCarrier e mu C rho delta hE hrho hpos P Q R
        a ha scale g N).1).fn =
      finitePoissonScalar e C P Q R a ha scale g N := by
  funext p
  unfold familyCarrier finitePoissonScalar
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      change ((InvariantWeakW22T.raw (I e) mu (b e)
          (localCarrier e mu C rho delta hE hrho hpos P Q R
            (ha k) scale g N k).1 +
        InvariantWeakW22T.raw (I e) mu (b e)
          (∑ x ∈ s, localCarrier e mu C rho delta hE hrho hpos P Q R
            (ha x) scale g N x).1).fn p = _)
      rw [WeakW22Raw.fn_add, Pi.add_apply, localCarrier_fn]
      exact congrArg
        (fun z : ℝ ↦ surfacePlateauLocalPoisson e C P Q R
          (ha k) scale g N k p + z) ih

set_option maxHeartbeats 1000000 in
/-- The carrier assembled patch by patch is exactly the canonical intrinsic
carrier of the literal finite Poisson scalar.  Thus all completed readings of
the finite family refer to the same smooth function. -/
theorem familyCarrier_eq_finiteCarrier
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N =
      RiemannianPoissonW22Carrier.finiteCarrier
        e mu C rho delta hE hrho hpos P Q R a ha scale g N := by
  let f : Fin r → M → ℝ := fun k ↦
    surfacePlateauLocalPoisson e C P Q R (ha k) scale g N k
  have hfun : (fun p ↦ ∑ k, f k p) =
      finitePoissonScalar e C P Q R a ha scale g N := by
    funext p
    simp only [f, finitePoissonScalar, Finset.sum_apply]
  have hsmooth : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 (fun p ↦ ∑ k, f k p) := by
    rw [hfun]
    exact finitePoissonScalar_contMDiff e C P Q R a ha scale g N
  have hcompact : HasCompactSupport (fun p ↦ ∑ k, f k p) := by
    rw [hfun]
    exact FullChartPoissonPhysicalFirstLimit.finitePoissonScalar_compactSupport
      e C P Q R a ha scale g N
  have hsum := SmoothCompactRiemannianHessianSub.ofSmoothCompact_finset_sum
    (I e) mu (b e) rho delta hE hrho hpos (C.fullAtlas (I e))
    Finset.univ f
    (fun k ↦ surfacePlateauLocalPoisson_contMDiff e C P Q R
      (ha k) scale g N k)
    (fun k ↦ surfacePlateauLocalPoisson_compactSupport e C P Q R
      (ha k) scale g N k)
    hsmooth hcompact
  have hcongr := SmoothCompactRiemannianHessianSub.ofSmoothCompact_congr
    (I e) mu (b e) rho delta hE hrho hpos (C.fullAtlas (I e))
    (fun p ↦ ∑ k, f k p) (finitePoissonScalar e C P Q R a ha scale g N)
    hsmooth (finitePoissonScalar_contMDiff e C P Q R a ha scale g N)
    hcompact
    (FullChartPoissonPhysicalFirstLimit.finitePoissonScalar_compactSupport
      e C P Q R a ha scale g N) hfun
  unfold familyCarrier localCarrier RiemannianPoissonW22Carrier.finiteCarrier
  simpa only [f] using hsum.trans hcongr

/-- The `L²` trace-Hessian of the assembled finite family is represented by
the classical intrinsic Laplacian of the literal finite Poisson scalar. -/
theorem traceToW02_familyCarrier_ae
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    ((show Lp ℝ 2 (MS.mu0 (I e) mu (b e) rho (delta + 2)) from
      RiemannianCompatibleWeakW22.traceToW02
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e))
        (familyCarrier e mu C rho delta hE hrho hpos P Q R
          a ha scale g N)) : M → ℝ) =ᵐ[MS.mu0 (I e) mu (b e) rho (delta + 2)]
      RiemannianSmoothChartFlux.laplacianField (I e)
        (finitePoissonScalar e C P Q R a ha scale g N) := by
  rw [familyCarrier_eq_finiteCarrier e mu C rho delta hE hrho hpos
    P Q R a ha scale g N]
  exact SmoothCompactRiemannianLaplacian.traceToW02_ofSmoothCompact_ae
    (I e) mu (b e) rho delta hE hrho hpos (C.fullAtlas (I e))
    (finitePoissonScalar_contMDiff e C P Q R a ha scale g N)
    (FullChartPoissonPhysicalFirstLimit.finitePoissonScalar_compactSupport
      e C P Q R a ha scale g N)

/-- One finite-family collar choice controls both the intrinsic `W²˒²`
carrier and the complete coordinate jet energies.  Retaining both bounds is
what permits the bulk and boundary-trace limits to use literally the same
approximating family. -/
theorem exists_familyCarrier_norm_and_energy_bound {scale : ℝ}
    (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ k, 0 < a k, ∃ B : ℝ, 0 ≤ B ∧
      ∃ KE : Fin r → ℝ, (∀ k, 0 ≤ KE k) ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        ‖familyCarrier e mu C rho delta hE hrho hpos P Q R
          a ha scale g N‖ ≤ B * ‖g‖ ∧
        ∀ k, upperWithinJetLpEnergy
          (scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R k)
            scale (unscaledFinitePoisson (ha k) g N k)) ≤
          KE k * ‖g k‖ ^ 2 := by
  obtain ⟨a, ha, KH, KW, KE, hKH, hKW, hKE, hlocal⟩ :=
    exists_family_localWeak_hessian_and_energy_le_boundaryNorm
      e mu C rho delta hE hrho hpos P Q R hscale
  let K : Fin r → ℝ := fun k ↦ 2 * KW k + KH k
  let B := Real.sqrt (∑ k, K k ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨a, ha, B, hB, KE, hKE, fun g N ↦ ?_⟩
  have hmember (k : Fin r) :
      ‖localCarrier e mu C rho delta hE hrho hpos P Q R
          (ha k) scale g N k‖ ≤ K k * ‖g k‖ := by
    have hbase := norm_localCarrier_le_two_mul_localWeak_add_hessian
      e mu C rho delta hE hrho hpos P Q R (ha k) scale g N k
    have hpair := hlocal k g N
    have hhessian :
        weakLpTerm
          (hessianHilbertSchmidtNorm (I e) hE
            (RiemannianLeviCivita.connection (M := M) (I e))
            (surfacePlateauLocalPoisson e C P Q R (ha k) scale g N k))
          ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) ≤
            KH k * ‖g k‖ := by
      simpa only [invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm] using hpair.1
    calc
      _ ≤ 2 * ‖localWeak e mu C P Q R (delta := delta) hrho hpos
          (ha k) scale g N k‖ +
          weakLpTerm
            (hessianHilbertSchmidtNorm (I e) hE
              (RiemannianLeviCivita.connection (M := M) (I e))
              (surfacePlateauLocalPoisson e C P Q R (ha k) scale g N k))
            ((MS.mu2 (I e) mu (b e) rho delta).restrict (P k).core) := hbase
      _ ≤ 2 * (KW k * ‖g k‖) + KH k * ‖g k‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hpair.2.1 (by norm_num)) hhessian
      _ = K k * ‖g k‖ := by
        dsimp only [K]
        ring
  constructor
  · calc
      ‖familyCarrier e mu C rho delta hE hrho hpos P Q R
          a ha scale g N‖ ≤
        ∑ k, ‖localCarrier e mu C rho delta hE hrho hpos P Q R
          (ha k) scale g N k‖ := norm_sum_le _ _
      _ ≤ ∑ k, K k * ‖g k‖ := Finset.sum_le_sum fun k _ ↦ hmember k
      _ ≤ B * ‖g‖ := by
        exact sum_const_mul_localNorm_le K g
  · intro k
    exact (hlocal k g N).2.2

/-- The finite intrinsic family has a uniform genuine `W²,²` bound by the
full `H³/²` norm of its boundary datum. -/
theorem exists_familyCarrier_norm_bound {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ k, 0 < a k, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        ‖familyCarrier e mu C rho delta hE hrho hpos P Q R
          a ha scale g N‖ ≤ B * ‖g‖ := by
  obtain ⟨a, ha, B, hB, KE, hKE, hbound⟩ :=
    exists_familyCarrier_norm_and_energy_bound
      e mu C rho delta hE hrho hpos P Q R hscale
  exact ⟨a, ha, B, hB, fun g N ↦ (hbound g N).1⟩

/-- The intrinsic `W²,²` Poisson approximants are Cauchy for every complete
finite `H³/²` boundary datum. -/
theorem exists_cauchy_familyCarrier {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ k, 0 < a k, ∃ B : ℝ, 0 ≤ B ∧
      ∀ g : Data r (3 / 2),
        CauchySeq (familyCarrier e mu C rho delta hE hrho hpos P Q R
          a ha scale g) := by
  obtain ⟨a, ha, B, hB, hbound⟩ :=
    exists_familyCarrier_norm_bound e mu C rho delta hE hrho hpos P Q R hscale
  refine ⟨a, ha, B, hB, fun g ↦ ?_⟩
  rw [Metric.cauchySeq_iff]
  intro eps heps
  have ht : Tendsto
      (fun N ↦ B * ‖g - FiniteDataPoissonTruncation.poissonTruncData g N‖)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (FiniteDataPoissonTruncation.tendsto_norm_sub_poissonTruncData g).const_mul B
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (eps / 2) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have htail {L : ℕ} (hNL : N ≤ L) :
      dist (familyCarrier e mu C rho delta hE hrho hpos P Q R
          a ha scale g L)
        (familyCarrier e mu C rho delta hE hrho hpos P Q R
          a ha scale g N) ≤
        B * ‖g - FiniteDataPoissonTruncation.poissonTruncData g N‖ := by
    rw [dist_eq_norm,
      familyCarrier_sub_eq_tail e mu C rho delta hE hrho hpos P Q R
        a ha scale g hNL]
    exact hbound _ L
  have hm' := htail hm
  have hn' := htail hn
  have hsmall := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg hB (norm_nonneg _))] at hsmall
  calc
    dist (familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g m)
        (familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g n) ≤
      dist (familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g m)
          (familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N) +
        dist (familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N)
          (familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g n) :=
      dist_triangle _ _ _
    _ ≤ B * ‖g - FiniteDataPoissonTruncation.poissonTruncData g N‖ +
        B * ‖g - FiniteDataPoissonTruncation.poissonTruncData g N‖ := by
      gcongr
      simpa only [dist_comm] using hn'
    _ < eps := by linarith

/-- The same approximants embedded in the canonical completion of the
intrinsic compatible carrier. -/
def familyCompletion (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e))) :=
  familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N

/-- Completeness of the canonical completion gives the actual second-order
limit, without assuming that the raw compatibility subtype is closed. -/
theorem exists_limit_familyCompletion {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ k, 0 < a k,
      ∀ g : Data r (3 / 2),
        ∃ u : UniformSpace.Completion
            (RiemannianCompatibleWeakW22.CompatibleWeakW22
              (I e) mu (b e) rho delta hE (C.fullAtlas (I e))),
          Tendsto (familyCompletion e mu C rho delta hE hrho hpos P Q R
            a ha scale g) atTop (nhds u) := by
  obtain ⟨a, ha, B, hB, hcauchy⟩ :=
    exists_cauchy_familyCarrier e mu C rho delta hE hrho hpos P Q R hscale
  refine ⟨a, ha, fun g ↦ ?_⟩
  apply cauchySeq_tendsto_of_complete
  exact (UniformSpace.Completion.uniformContinuous_coe
    (RiemannianCompatibleWeakW22.CompatibleWeakW22
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e)))).comp_cauchySeq
        (hcauchy g)


#print axioms norm_localCarrier_le_two_mul_localWeak_add_hessian
#print axioms familyCarrier_fn
#print axioms familyCarrier_eq_finiteCarrier
#print axioms traceToW02_familyCarrier_ae
#print axioms exists_familyCarrier_norm_and_energy_bound
#print axioms exists_familyCarrier_norm_bound
#print axioms familyCarrier_sub_eq_tail
#print axioms exists_cauchy_familyCarrier
#print axioms exists_limit_familyCompletion

end SteklovLean.RiemannianPoissonFiniteFamilyEstimate
