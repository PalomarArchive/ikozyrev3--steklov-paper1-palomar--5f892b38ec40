module

public import SteklovLean.FullChartPoissonPhysicalEstimate
public import SteklovLean.SmoothCompactInducedHessianNorm

@[expose] public section

/-!
# Finite-family physical estimate for boundary Poisson carriers

This file chooses the local collar parameters simultaneously over the finite boundary atlas and
combines the resulting physical estimates into one bound by the norm of the complete finite
family of `H³/²` data.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartPoissonFiniteFamilyEstimate

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartAffineWeakJet
open FullChartBoundaryPartition FullChartH32PoissonApproximation
open FullChartH32PoissonPlateauPush
open FullChartPoissonCarrierCoordinateJet FullChartPoissonPhysicalEstimate
open HalfSpaceW22Extension
open FiniteCircleSobolevSynthesis
open SmoothCompactCompatibleWeakW22 SmoothCompactInducedHessianFields
open SmoothCompactInducedHessianNorm
open SecondOrderPre

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- The three physical weak `L²` terms on the compact core for one canonical local carrier. -/
def localPoissonCoreEnergy {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) : ℝ :=
  let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let u := weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R ha scale g N i
  weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
      ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
    weakLpTerm
      (invariantGradientNorm (I e) (InvariantWeakW22T.raw (I e) μ
        (halfSpaceBasis e) u.1))
      ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
    weakLpTerm
      (invariantHessianNorm (I e) hE (InvariantWeakW22T.raw (I e) μ
        (halfSpaceBasis e) u.1))
      ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core)

/-- The unrestricted three-slot physical energy of the same local carrier. -/
def localPoissonGlobalEnergy {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) : ℝ :=
  let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let u := weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R ha scale g N i
  weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
      (MS.mu0 (I e) μ (halfSpaceBasis e) rho δ) +
    weakLpTerm
      (invariantGradientNorm (I e) (InvariantWeakW22T.raw (I e) μ
        (halfSpaceBasis e) u.1))
      (MS.mu1 (I e) μ (halfSpaceBasis e) rho δ) +
    weakLpTerm
      (invariantHessianNorm (I e) hE (InvariantWeakW22T.raw (I e) μ
        (halfSpaceBasis e) u.1))
      (MS.mu2 (I e) μ (halfSpaceBasis e) rho δ)

set_option maxHeartbeats 10000000 in
/-- Compact support of the scalar forces its genuine differential and induced Hessian to vanish
off the same patch core, so the local physical estimate is already a global carrier estimate. -/
theorem localPoissonGlobalEnergy_eq_core {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let u := weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R ha scale g N i
    weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          (MS.mu0 (I e) μ (halfSpaceBasis e) rho δ) +
        weakLpTerm (invariantGradientNorm (I e)
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          (MS.mu1 (I e) μ (halfSpaceBasis e) rho δ) +
      weakLpTerm (invariantHessianNorm (I e) hE
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
        (MS.mu2 (I e) μ (halfSpaceBasis e) rho δ) =
    weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
        weakLpTerm (invariantGradientNorm (I e)
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
      weakLpTerm (invariantHessianNorm (I e) hE
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
        ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) := by
  intro metric instMetric instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N i
  let u := weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R ha scale g N i
  have hts : tsupport f ⊆ (P i).core :=
    (surfacePlateauLocalPoisson_support e C P Q R ha scale g N i).trans
      (P i).region_subset_core
  have h0 : Function.support (InvariantWeakW22T.raw (I e) μ
      (halfSpaceBasis e) u.1).fn ⊆ (P i).core := by
    intro p hp
    exact hts (subset_tsupport _ hp)
  have h1 : Function.support (invariantGradientNorm (I e)
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)) ⊆ (P i).core := by
    intro p hp
    by_contra hpcore
    have hnot : p ∉ tsupport f := fun h ↦ hpcore (hts h)
    apply hp
    change ‖mvfderiv (I e) f p‖ = 0
    have hz : mvfderiv (I e) f p = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [ContGrad.mvfderiv_eq_inner_grad, ContGrad.grad_eq_zero_of_notMem_tsupport (I e) hnot]
      simp
    calc
      ‖mvfderiv (I e) f p‖ = ‖(0 : TangentSpace (I e) p →L[ℝ] ℝ)‖ := congrArg norm hz
      _ = 0 := ContinuousLinearMap.opNorm_zero
  have h2 : Function.support (invariantHessianNorm (I e) hE
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)) ⊆ (P i).core := by
    intro p hp
    by_contra hpcore
    have hnot : p ∉ tsupport f := fun h ↦ hpcore (hts h)
    apply hp
    rw [show invariantHessianNorm (I e) hE
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1) =
        hessianHilbertSchmidtNorm (I e) hE
          (ImmersionLeviCivita.inducedLeviConnection F) f by
      exact invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm
        (I e) (halfSpaceBasis e) hE F (C.fullAtlas (I e)) f]
    have hf2 : ContMDiff (I e) (modelWithCornersSelf ℝ ℝ) 2 f := by
      exact (surfacePlateauLocalPoisson_contMDiff e C P Q R ha scale g N i).of_le
        (by norm_num)
    exact CovariantHessian.hessianFrameNorm_eq_zero_of_notMem_tsupport
      (I e) (ImmersionLeviCivita.inducedLeviConnection F)
      (fun x j ↦ pointwiseOrthonormalBasisFin2 (I e) hE x j)
      ((ContGrad.contMDiff_grad_of_contMDiff_two (I e) hf2).mdifferentiableAt one_ne_zero) hnot
  have hu := InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1
  have he0 : weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
      (MS.mu0 (I e) μ (halfSpaceBasis e) rho δ) =
      weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
        ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) := by
    unfold weakLpTerm
    rw [eLpNorm_restrict_eq_of_support_subset hu.value_mem.aestronglyMeasurable h0]
  have he1 : weakLpTerm (invariantGradientNorm (I e)
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
      (MS.mu1 (I e) μ (halfSpaceBasis e) rho δ) =
      weakLpTerm (invariantGradientNorm (I e)
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
        ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) := by
    unfold weakLpTerm
    rw [eLpNorm_restrict_eq_of_support_subset hu.gradient_mem.aestronglyMeasurable h1]
  have he2 : weakLpTerm (invariantHessianNorm (I e) hE
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
      (MS.mu2 (I e) μ (halfSpaceBasis e) rho δ) =
      weakLpTerm (invariantHessianNorm (I e) hE
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
        ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) := by
    unfold weakLpTerm
    rw [eLpNorm_restrict_eq_of_support_subset hu.hessian_mem.aestronglyMeasurable h2]
  change
    weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          (MS.mu0 (I e) μ (halfSpaceBasis e) rho δ) +
        weakLpTerm (invariantGradientNorm (I e)
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          (MS.mu1 (I e) μ (halfSpaceBasis e) rho δ) +
      weakLpTerm (invariantHessianNorm (I e) hE
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
        (MS.mu2 (I e) μ (halfSpaceBasis e) rho δ) =
    weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
        weakLpTerm (invariantGradientNorm (I e)
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
      weakLpTerm (invariantHessianNorm (I e) hE
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
        ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core)
  rw [he0, he1, he2]

set_option maxHeartbeats 10000000 in
/-- Named-energy form of `localPoissonGlobalEnergy_eq_core`. -/
theorem localPoissonGlobalEnergy_eq_localPoissonCoreEnergy {a : ℝ} (ha : 0 < a)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    localPoissonGlobalEnergy e μ C F rho δ hE hrho hpos P Q R ha scale g N i =
      localPoissonCoreEnergy e μ C F rho δ hE hrho hpos P Q R ha scale g N i := by
  unfold localPoissonGlobalEnergy localPoissonCoreEnergy
  exact localPoissonGlobalEnergy_eq_core e μ C F rho δ hE hrho hpos P Q R
    ha scale g N i

/-- The unrestricted physical energy is exactly the inherited graph norm of the canonical
compatible carrier. -/
theorem norm_weakSurfacePlateauPoisson_eq_localPoissonGlobalEnergy
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ‖weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
        ha scale g N i‖ =
      localPoissonGlobalEnergy e μ C F rho δ hE hrho hpos P Q R
        ha scale g N i := by
  intro metric instMetric instContinuous
  change ‖(weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
    ha scale g N i).1‖ = _
  rw [norm_invariantWeakW22T]
  rfl

/-- The sum of all local physical core energies, allowing the support-adapted collar height to
depend on the finite patch. -/
def totalLocalPoissonCoreEnergy (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) : ℝ :=
  ∑ i, localPoissonCoreEnergy e μ C F rho δ hE hrho hpos P Q R (ha i) scale g N i

/-- The sum of the unrestricted physical energies of all local carriers. -/
def totalLocalPoissonGlobalEnergy (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) : ℝ :=
  ∑ i, localPoissonGlobalEnergy e μ C F rho δ hE hrho hpos P Q R
    (ha i) scale g N i

/-- The norm of the finite sum of canonical carriers is controlled by the sum of their exact
unrestricted physical energies. -/
theorem norm_sum_weakSurfacePlateauPoisson_le_totalLocalPoissonGlobalEnergy
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ‖∑ i, weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
        (ha i) scale g N i‖ ≤
      totalLocalPoissonGlobalEnergy e μ C F rho δ hE hrho hpos P Q R
        a ha scale g N := by
  intro metric instMetric instContinuous
  calc
    ‖∑ i, weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
        (ha i) scale g N i‖ ≤
        ∑ i, ‖weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
          (ha i) scale g N i‖ := norm_sum_le _ _
    _ = totalLocalPoissonGlobalEnergy e μ C F rho δ hE hrho hpos P Q R
        a ha scale g N := by
      unfold totalLocalPoissonGlobalEnergy
      apply Finset.sum_congr rfl
      intro i hi
      exact norm_weakSurfacePlateauPoisson_eq_localPoissonGlobalEnergy
        e μ C F rho δ hE hrho hpos P Q R (ha i) scale g N i

/-- Finite Cauchy--Schwarz converts patchwise constants into one constant against the genuine
`PiLp` norm of the whole boundary datum. -/
theorem sum_const_mul_localNorm_le (K : Fin r → ℝ) (g : Data r (3 / 2)) :
    (∑ i, K i * ‖g i‖) ≤ Real.sqrt (∑ i, K i ^ 2) * ‖g‖ := by
  calc
    (∑ i, K i * ‖g i‖) ≤
        Real.sqrt (∑ i, K i ^ 2) * Real.sqrt (∑ i, ‖g i‖ ^ 2) := by
      simpa only [Finset.sum_const_zero, Finset.sum_filter, true_and] using
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ K (fun i ↦ ‖g i‖))
    _ = Real.sqrt (∑ i, K i ^ 2) * ‖g‖ := by
      rw [← norm_data_sq r g, Real.sqrt_sq (norm_nonneg g)]

/-- All local plateau Poisson carriers in the finite boundary atlas admit one aggregate physical
bound, uniform in the Fourier truncation. -/
theorem exists_totalLocalPoissonCoreEnergy_le_boundaryNorm
    {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        totalLocalPoissonCoreEnergy e μ C F rho δ hE hrho hpos P Q R
          a ha scale g N ≤ K * ‖g‖ := by
  have hlocal : ∀ i : Fin r, ∃ a : ℝ, ∃ ha : 0 < a, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        localPoissonCoreEnergy e μ C F rho δ hE hrho hpos P Q R ha scale g N i ≤
          K * ‖g i‖ := by
    intro i
    simpa only [localPoissonCoreEnergy] using
      exists_w22_term_surfacePlateauPoisson_le_boundaryNorm
        e μ C F rho δ hE hrho hpos P Q R hscale i
  choose a ha K hK hbound using hlocal
  let Ktotal := Real.sqrt (∑ i, K i ^ 2)
  refine ⟨a, ha, Ktotal, Real.sqrt_nonneg _, fun g N ↦ ?_⟩
  calc
    totalLocalPoissonCoreEnergy e μ C F rho δ hE hrho hpos P Q R a ha scale g N =
        ∑ i, localPoissonCoreEnergy e μ C F rho δ hE hrho hpos P Q R
          (ha i) scale g N i := rfl
    _ ≤ ∑ i, K i * ‖g i‖ := Finset.sum_le_sum fun i _ ↦ hbound i g N
    _ ≤ Ktotal * ‖g‖ := sum_const_mul_localNorm_le K g

/-- The finite family estimate controls the unrestricted physical energies, since all three
slots of every local carrier are supported in its compact patch core. -/
theorem exists_totalLocalPoissonGlobalEnergy_le_boundaryNorm
    {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        totalLocalPoissonGlobalEnergy e μ C F rho δ hE hrho hpos P Q R
          a ha scale g N ≤ K * ‖g‖ := by
  obtain ⟨a, ha, K, hK, hcore⟩ :=
    exists_totalLocalPoissonCoreEnergy_le_boundaryNorm
      e μ C F rho δ hE hrho hpos P Q R hscale
  refine ⟨a, ha, K, hK, fun g N ↦ ?_⟩
  calc
    totalLocalPoissonGlobalEnergy e μ C F rho δ hE hrho hpos P Q R a ha scale g N =
        totalLocalPoissonCoreEnergy e μ C F rho δ hE hrho hpos P Q R a ha scale g N := by
      apply Finset.sum_congr rfl
      intro i hi
      exact localPoissonGlobalEnergy_eq_localPoissonCoreEnergy
        e μ C F rho δ hE hrho hpos P Q R (ha i) scale g N i
    _ ≤ K * ‖g‖ := hcore g N

set_option maxHeartbeats 10000000 in
/-- One choice of collar heights gives a uniform operator-type bound for the actual finite sum
of compatible Poisson carriers. -/
theorem exists_norm_sum_weakSurfacePlateauPoisson_le_boundaryNorm
    {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
        let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨metric.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        ‖∑ i, weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
            (ha i) scale g N i‖ ≤ K * ‖g‖ := by
  obtain ⟨a, ha, K, hK, hglobal⟩ :=
    exists_totalLocalPoissonGlobalEnergy_le_boundaryNorm
      e μ C F rho δ hE hrho hpos P Q R hscale
  refine ⟨a, ha, K, hK, fun g N ↦ ?_⟩
  intro metric instMetric instContinuous
  exact (norm_sum_weakSurfacePlateauPoisson_le_totalLocalPoissonGlobalEnergy
    e μ C F rho δ hE hrho hpos P Q R a ha scale g N).trans (hglobal g N)

end SteklovLean.FullChartPoissonFiniteFamilyEstimate

section AxiomCheck

/-- info: 'SteklovLean.FullChartPoissonFiniteFamilyEstimate.sum_const_mul_localNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteFamilyEstimate.sum_const_mul_localNorm_le

/-- info: 'SteklovLean.FullChartPoissonFiniteFamilyEstimate.exists_totalLocalPoissonCoreEnergy_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteFamilyEstimate.exists_totalLocalPoissonCoreEnergy_le_boundaryNorm

/-- info: 'SteklovLean.FullChartPoissonFiniteFamilyEstimate.localPoissonGlobalEnergy_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteFamilyEstimate.localPoissonGlobalEnergy_eq_core

/-- info: 'SteklovLean.FullChartPoissonFiniteFamilyEstimate.localPoissonGlobalEnergy_eq_localPoissonCoreEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteFamilyEstimate.localPoissonGlobalEnergy_eq_localPoissonCoreEnergy

/-- info: 'SteklovLean.FullChartPoissonFiniteFamilyEstimate.exists_totalLocalPoissonGlobalEnergy_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteFamilyEstimate.exists_totalLocalPoissonGlobalEnergy_le_boundaryNorm

/-- info: 'SteklovLean.FullChartPoissonFiniteFamilyEstimate.norm_weakSurfacePlateauPoisson_eq_localPoissonGlobalEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteFamilyEstimate.norm_weakSurfacePlateauPoisson_eq_localPoissonGlobalEnergy

/-- info: 'SteklovLean.FullChartPoissonFiniteFamilyEstimate.norm_sum_weakSurfacePlateauPoisson_le_totalLocalPoissonGlobalEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteFamilyEstimate.norm_sum_weakSurfacePlateauPoisson_le_totalLocalPoissonGlobalEnergy

/-- info: 'SteklovLean.FullChartPoissonFiniteFamilyEstimate.exists_norm_sum_weakSurfacePlateauPoisson_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteFamilyEstimate.exists_norm_sum_weakSurfacePlateauPoisson_le_boundaryNorm

end AxiomCheck
