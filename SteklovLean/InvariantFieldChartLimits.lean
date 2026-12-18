module

public import SteklovLean.InvariantFieldLimits
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-!
# Identifying invariant field limits through their weak chart readings

Pointwise orthonormal coefficient limits induce limits of scalar evaluations.
Exact weighted chart transport and uniqueness of local L² limits identify these
evaluations with the weak derivative families of the common scalar limit.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.InvariantFieldChartLimits

open GenuineWeakW22 InvariantWeakW22 InvariantFieldLimits
open InvariantWeakCoefficientBounds CompactChartL2Transport ChartTransport
open LeviCompatibleWeakW22 ImmersionCoordinates WeakCotangentTransition

/-- An a.e. pointwise limit agrees with an actual L² limit. No integrability
or measurability assumption is imposed on the pointwise candidate. -/
theorem ae_eq_of_pointwise_and_L2_limits
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {f : ℕ → X → ℝ} {g h : X → ℝ}
    (hf : ∀ k, MemLp (f k) 2 ν) (hh : MemLp h 2 ν)
    (hl : Tendsto (fun k ↦ (eLpNorm (fun x ↦ f k x - h x) 2 ν).toReal) atTop (𝓝 0))
    (hg : ∀ᵐ x ∂ν, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    g =ᵐ[ν] h := by
  let q := fun k ↦ (hf k).toLp (f k)
  have hq : Tendsto q atTop (𝓝 (hh.toLp h)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [q, Lp.dist_edist, Lp.edist_toLp_toLp]
    exact hl
  obtain ⟨a, ha, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hq).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂ν, ∀ k, q k x = f k x :=
    ae_all_iff.mpr (fun k ↦ (hf k).coeFn_toLp)
  filter_upwards [hlim, hg, hrep, hh.coeFn_toLp] with x hx hgx hr hx0
  have hqg : Tendsto (fun k ↦ q (a k) x) atTop (𝓝 (g x)) := by
    simpa only [hr, Function.comp_def] using hgx.comp ha.tendsto_atTop
  exact (tendsto_nhds_unique hqg hx).trans hx0

/-- Compact-local L² uniqueness identifies an a.e. pointwise limit on the
entire open domain, with no measurability premise for that candidate. -/
theorem ae_eq_of_pointwise_and_locallyL2_limits
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] (ν : Measure X)
    {U : Set X} (hU : IsOpen U) {f : ℕ → X → ℝ} {g h : X → ℝ}
    (hf : ∀ k K, IsCompact K → K ⊆ U → MemLp (f k) 2 (ν.restrict K))
    (hh : ∀ K, IsCompact K → K ⊆ U → MemLp h 2 (ν.restrict K))
    (hl : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun k ↦ (eLpNorm (fun x ↦ f k x - h x) 2 (ν.restrict K)).toReal) atTop (𝓝 0))
    (hg : ∀ᵐ x ∂ν.restrict U, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    g =ᵐ[ν.restrict U] h := by
  obtain ⟨K, hK, hKU, _, _, hcover, _⟩ := LocalL2Exhaustion.exists_compact_exhaustion hU
  have hUnion : ⋃ k, K k = U := by
    apply Subset.antisymm (iUnion_subset hKU)
    intro x hx
    exact mem_iUnion.mpr (hcover x hx)
  rw [← hUnion, ae_eq_restrict_iUnion_iff]
  intro k
  exact ae_eq_of_pointwise_and_L2_limits (ν.restrict (K k))
    (fun m ↦ hf m (K k) (hK k) (hKU k)) (hh (K k) (hK k) (hKU k))
    (hl (K k) (hK k) (hKU k)) (ae_restrict_of_ae_restrict_of_subset (hKU k) hg)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Arbitrary a.e. predicates pull back from the compact weighted manifold
piece to Haar-a.e. predicates in its chart, without Borel assumptions. -/
theorem ae_comp_symm_of_compactWeighted_ae (c : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    {P : M → Prop}
    (hP : ∀ᵐ p ∂(((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict
      ((extChartAt I c).symm '' K)), P p) :
    ∀ᵐ z ∂μ.restrict K, P ((extChartAt I c).symm z) := by
  let hpull := chartPull_measurePreserving_compactWeighted I μ b c hrho.measurable t hK hKT
  have hmap : ∀ᵐ p ∂Measure.map (chartPull I c)
      ((chartWeightedMeasure I μ b c rho t).restrict K), P p := by
    rw [hpull.map_eq]
    exact hP
  have hcomp := ae_of_ae_map hpull.aemeasurable hmap
  obtain ⟨C, _, hdom⟩ := exists_haar_restrict_le_smul_chartWeighted I μ b c hrho hpos t hK hKT
  have hh := (Measure.absolutelyContinuous_of_le_smul hdom).ae_le hcomp
  filter_upwards [hh, ae_restrict_mem hK.measurableSet] with z hz hzK
  simpa only [chartPull_eqOn c (hKT hzK)] using hz

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Scalar evaluation of the reconstructed covector is a finite coefficient sum. -/
theorem gradientFromVector_apply_eq_sum (hE : Module.finrank ℝ E = 2)
    (G : M → EuclideanSpace ℝ (Fin 2)) (p : M) (X : TangentSpace I p) :
    gradientFromVector I hE G p X =
      ∑ i, (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).repr X i * G p i := by
  conv_lhs => rw [← (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).sum_repr X]
  simp only [map_sum, map_smul, smul_eq_mul, gradientFromVector_apply_basis]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Scalar evaluation of the reconstructed tensor is a finite coefficient sum. -/
theorem hessianFromVector_apply_eq_sum (hE : Module.finrank ℝ E = 2)
    (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2)) (p : M) (X Y : TangentSpace I p) :
    hessianFromVector I hE Q p X Y =
      ∑ j, ∑ i, ((SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).repr X i *
        (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).repr Y j) * Q p (i, j) := by
  conv_lhs => rw [← (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).sum_repr X,
    ← (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).sum_repr Y]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum, hessianFromVector_apply_basis]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Convergence in the exact pointwise gradient vectors gives convergence of
evaluation on any fixed tangent vector, including a chart-frame vector. -/
theorem gradient_apply_tendsto_of_vector_tendsto (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : ℕ → WeakW22Raw I A)
    (G : M → EuclideanSpace ℝ (Fin 2)) (p : M) (X : TangentSpace I p)
    (hG : Tendsto (fun k ↦ gradientVector I hE A (u k) p) atTop (𝓝 (G p))) :
    Tendsto (fun k ↦ (u k).gradient p X) atTop (𝓝 (gradientFromVector I hE G p X)) := by
  have heq (k : ℕ) : (u k).gradient p X =
      ∑ i, (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).repr X i *
        gradientVector I hE A (u k) p i := by
    rw [← gradientFromVector_gradientVector I hE A (u k) p, gradientFromVector_apply_eq_sum]
  simp only [heq, gradientFromVector_apply_eq_sum]
  exact tendsto_finsetSum _ (fun i _ ↦ tendsto_const_nhds.mul
    (((PiLp.continuous_apply 2 _ i).tendsto (G p)).comp hG))

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Convergence in the exact pointwise Hessian vectors gives convergence of
evaluation on any fixed pair of tangent vectors. -/
theorem hessian_apply_tendsto_of_vector_tendsto (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : ℕ → WeakW22Raw I A)
    (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2)) (p : M) (X Y : TangentSpace I p)
    (hQ : Tendsto (fun k ↦ hessianVector I hE A (u k) p) atTop (𝓝 (Q p))) :
    Tendsto (fun k ↦ (u k).hessian p X Y) atTop (𝓝 (hessianFromVector I hE Q p X Y)) := by
  have heq (k : ℕ) : (u k).hessian p X Y =
      ∑ j, ∑ i, ((SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).repr X i *
        (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p).repr Y j) *
          hessianVector I hE A (u k) p (i, j) := by
    rw [← hessianFromVector_hessianVector I hE A (u k) p, hessianFromVector_apply_eq_sum]
  simp only [heq, hessianFromVector_apply_eq_sum]
  exact tendsto_finsetSum _ (fun j _ ↦ tendsto_finsetSum _ (fun i _ ↦ tendsto_const_nhds.mul
    (((PiLp.continuous_apply 2 _ (i, j)).tendsto (Q p)).comp hQ)))

/-- Weighted a.e. predicates on a full patch pull back to the whole open
test domain, by compact exhaustion and exact compact chart transport. -/
theorem ae_comp_symm_on_testDomain_of_weighted_patch_ae
    {rho : M → ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) {P : M → Prop}
    (hP : ∀ᵐ p ∂(((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict
      (A.patch n)), P p) :
    ∀ᵐ z ∂μ.restrict (WeakW22Atlas.testDomain I A n), P ((extChartAt I (A.centres n)).symm z) := by
  obtain ⟨K, hK, hKU, _, _, hcover, _⟩ :=
    LocalL2Exhaustion.exists_compact_exhaustion (WeakW22Atlas.isOpen_testDomain I A n)
  have hUnion : ⋃ k, K k = WeakW22Atlas.testDomain I A n := by
    apply Subset.antisymm (iUnion_subset hKU)
    intro z hz
    exact mem_iUnion.mpr (hcover z hz)
  rw [← hUnion, ae_restrict_iUnion_iff]
  intro k
  apply ae_comp_symm_of_compactWeighted_ae I μ b (A.centres n) hrho hpos t (hK k)
    (fun z hz ↦ (testDomain_subset_chartU I A n (hKU k hz)).1)
  exact ae_restrict_of_ae_restrict_of_subset (testPiece_subset_patch I A n (hKU k)) hP

/-- Corrected Hessian coefficients read the actual field on the chart frame. -/
theorem hessianCoeff_eq_ae_frame_reading
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I μ b rho δ hE A u) (n : ℕ) (i j : Fin 2) :
    ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict (A.patch n),
      u.hessianCoeff n i j p = u.hessian p
        (chartFrameFib I (A.centres n) p (b i)) (chartFrameFib I (A.centres n) p (b j)) := by
  filter_upwards [hu.hessian_chart_reading n, ae_restrict_mem (A.patch_measurable n)]
    with p hp hpA
  have hsource := A.patch_subset_source n hpA
  rw [hp, chartFrameFib_basis_eq_frame I b _ _ hsource i,
    chartFrameFib_basis_eq_frame I b _ _ hsource j,
    IntrinsicChartNorm.localCovariant2Field_frame_reading I b hsource]

/-- The raw weak second derivative is the actual tensor reading plus the
actual covector evaluated on the induced connection correction. -/
theorem rawSecondCoeff_eq_ae_field_reading (F : C2Immersion (M := M) I)
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I μ b rho δ hE A u)
    (hLevi : HasLeviHessian I b F (MS.mu2 I μ b rho δ) A u) (n : ℕ) (i j : Fin 2) :
    ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict (A.patch n),
      u.rawSecondCoeff n i j p = u.hessian p
        (chartFrameFib I (A.centres n) p (b i)) (chartFrameFib I (A.centres n) p (b j)) +
      u.gradient p (chartFrameFib I (A.centres n) p
        (InducedLeviChristoffelTransition.inducedLeviChristoffel F (A.centres n) p (b i) (b j))) := by
  have hg := ((weighted_slots_absolutelyContinuous I μ b hrho hpos
    (2 * δ + 4) (2 * δ + 2)).restrict (A.patch n)).ae_le (hu.gradient_chart_reading n)
  filter_upwards [rawSecondCoeff_eq_ae_hessian_reading I b F _ hLevi n i j,
    hg, ae_restrict_mem (A.patch_measurable n)] with p hp hgrad hpA
  rw [hp, hgrad, WeakCotangentGluing.localCotangentField,
    chartCovector_chartFrameFib I (A.patch_subset_source n hpA)]

/-- The original first coefficients converge a.e. to the reconstructed
covector's scalar readings on every full weighted patch. -/
theorem gradientCoeff_ae_tendsto_of_vector_limit
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I}
    (u : ℕ → InvariantWeakW22T I μ b rho δ hE A)
    (G : M → EuclideanSpace ℝ (Fin 2))
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ, Tendsto
      (fun k ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u k)) p) atTop (𝓝 (G p)))
    (n : ℕ) (i : Fin 2) :
    ∀ᵐ p ∂(MS.mu1 I μ b rho δ).restrict (A.patch n), Tendsto
      (fun k ↦ (InvariantWeakW22T.raw I μ b (u k)).gradientCoeff n i p) atTop
      (𝓝 (gradientFromVector I hE G p (chartFrameFib I (A.centres n) p (b i)))) := by
  have hr := ae_all_iff.mpr (fun k ↦
    gradientCoeff_eq_ae_frame_reading I μ b (InvariantWeakW22T.data I μ b (u k)) n i)
  filter_upwards [ae_restrict_of_ae hG, hr] with p hp hread
  simp only [hread]
  exact gradient_apply_tendsto_of_vector_tendsto I hE A
    (fun k ↦ InvariantWeakW22T.raw I μ b (u k)) G p _ hp

/-- The corrected second coefficients converge a.e. to the reconstructed
bilinear field's readings on every full weighted patch. -/
theorem hessianCoeff_ae_tendsto_of_vector_limit
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I}
    (u : ℕ → InvariantWeakW22T I μ b rho δ hE A)
    (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (hQ : ∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
      (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u k)) p) atTop (𝓝 (Q p)))
    (n : ℕ) (i j : Fin 2) :
    ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict (A.patch n), Tendsto
      (fun k ↦ (InvariantWeakW22T.raw I μ b (u k)).hessianCoeff n i j p) atTop
      (𝓝 (hessianFromVector I hE Q p
        (chartFrameFib I (A.centres n) p (b i)) (chartFrameFib I (A.centres n) p (b j)))) := by
  have hr := ae_all_iff.mpr (fun k ↦
    hessianCoeff_eq_ae_frame_reading I μ b (InvariantWeakW22T.data I μ b (u k)) n i j)
  filter_upwards [ae_restrict_of_ae hQ, hr] with p hp hread
  simp only [hread]
  exact hessian_apply_tendsto_of_vector_tendsto I hE A
    (fun k ↦ InvariantWeakW22T.raw I μ b (u k)) Q p _ _ hp

/-- Actual Levi compatibility passes to the a.e. scalar limit of the raw
second readings, with the gradient in the same fixed connection correction. -/
theorem rawSecondCoeff_ae_tendsto_of_vector_limits (F : C2Immersion (M := M) I)
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    {A : WeakW22Atlas (M := M) I}
    (u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE)
    (G : M → EuclideanSpace ℝ (Fin 2)) (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ, Tendsto
      (fun k ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u k).1) p) atTop (𝓝 (G p)))
    (hQ : ∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
      (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u k).1) p) atTop (𝓝 (Q p)))
    (n : ℕ) (i j : Fin 2) :
    ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict (A.patch n), Tendsto
      (fun k ↦ (InvariantWeakW22T.raw I μ b (u k).1).rawSecondCoeff n i j p) atTop
      (𝓝 (hessianFromVector I hE Q p
        (chartFrameFib I (A.centres n) p (b i)) (chartFrameFib I (A.centres n) p (b j)) +
        gradientFromVector I hE G p (chartFrameFib I (A.centres n) p
          (InducedLeviChristoffelTransition.inducedLeviChristoffel F (A.centres n) p (b i) (b j))))) := by
  have hg := (weighted_slots_absolutelyContinuous I μ b hrho hpos
    (2 * δ + 4) (2 * δ + 2)).ae_le hG
  have hr := ae_all_iff.mpr (fun k ↦ rawSecondCoeff_eq_ae_field_reading I μ b F hrho hpos
    (InvariantWeakW22T.data I μ b (u k).1) (u k).2 n i j)
  filter_upwards [ae_restrict_of_ae hg, ae_restrict_of_ae hQ, hr] with p hgp hqp hread
  simp only [hread]
  exact (hessian_apply_tendsto_of_vector_tendsto I hE A
    (fun k ↦ InvariantWeakW22T.raw I μ b (u k).1) Q p _ _ hqp).add
      (gradient_apply_tendsto_of_vector_tendsto I hE A
        (fun k ↦ InvariantWeakW22T.raw I μ b (u k).1) G p _ hgp)

/-- Scalar first reading of an actual covector field through the chart inverse. -/
def gradientFieldChartReading (c : M)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (i : Fin 2) (z : E) : ℝ :=
  G ((extChartAt I c).symm z) (chartFrameFib I c ((extChartAt I c).symm z) (b i))

/-- Raw second reading of actual fields, including the genuine induced connection. -/
def rawSecondFieldChartReading (F : C2Immersion (M := M) I) (c : M)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (i j : Fin 2) (z : E) : ℝ :=
  let p := (extChartAt I c).symm z
  Q p (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j)) +
    G p (chartFrameFib I c p
      (InducedLeviChristoffelTransition.inducedLeviChristoffel F c p (b i) (b j)))

/-- The reconstructed covector's chart reading is the local weak first L²
limit. The equality is proved on the whole test domain, not supplied as input. -/
theorem gradient_field_reading_eq_local_limit
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {A : WeakW22Atlas (M := M) I}
    (u : ℕ → InvariantWeakW22T I μ b rho δ hE A)
    (G : M → EuclideanSpace ℝ (Fin 2))
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ, Tendsto
      (fun k ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u k)) p) atTop (𝓝 (G p)))
    (n : ℕ) (i : Fin 2) {g : E → ℝ}
    (hg : ∀ K, IsCompact K → K ⊆ WeakW22Atlas.testDomain I A n → MemLp g 2 (μ.restrict K))
    (hl : WeakDerivativeLimits.TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
      (fun k ↦ gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b (u k)) n i) g) :
    gradientFieldChartReading I b (A.centres n) (gradientFromVector I hE G) i
      =ᵐ[μ.restrict (WeakW22Atlas.testDomain I A n)] g := by
  apply ae_eq_of_pointwise_and_locallyL2_limits μ (WeakW22Atlas.isOpen_testDomain I A n)
    (fun k K hK hKU ↦ (((InvariantWeakW22T.data I μ b (u k)).weak_reading n i 0).2 K hK hKU).2.1)
    hg hl
  exact ae_comp_symm_on_testDomain_of_weighted_patch_ae I μ b hrho hpos (2 * δ + 2) A n
    (gradientCoeff_ae_tendsto_of_vector_limit I μ b u G hG n i)

/-- The raw chart reading of the reconstructed tensor and covector is the
local weak second L² limit, with the original induced connection correction. -/
theorem rawSecond_field_reading_eq_local_limit (F : C2Immersion (M := M) I)
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {A : WeakW22Atlas (M := M) I}
    (u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE)
    (G : M → EuclideanSpace ℝ (Fin 2)) (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ, Tendsto
      (fun k ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u k).1) p) atTop (𝓝 (G p)))
    (hQ : ∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
      (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u k).1) p) atTop (𝓝 (Q p)))
    (n : ℕ) (i j : Fin 2) {h : E → ℝ}
    (hh : ∀ K, IsCompact K → K ⊆ WeakW22Atlas.testDomain I A n → MemLp h 2 (μ.restrict K))
    (hl : WeakDerivativeLimits.TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
      (fun k ↦ rawSecondChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i j) h) :
    rawSecondFieldChartReading I b F (A.centres n) (gradientFromVector I hE G)
      (hessianFromVector I hE Q) i j =ᵐ[μ.restrict (WeakW22Atlas.testDomain I A n)] h := by
  apply ae_eq_of_pointwise_and_locallyL2_limits μ (WeakW22Atlas.isOpen_testDomain I A n)
    (fun k K hK hKU ↦ (((InvariantWeakW22T.data I μ b (u k).1).weak_reading n i j).2 K hK hKU).2.2)
    hh hl
  exact ae_comp_symm_on_testDomain_of_weighted_patch_ae I μ b hrho hpos (2 * δ + 4) A n
    (rawSecondCoeff_ae_tendsto_of_vector_limits I μ b F hrho.measurable hpos u G Q hG hQ n i j)

/-- Both weak derivative identities of the common scalar function hold for
the reconstructed global fields, with local L² membership retained. -/
theorem weakSecond_field_readings_of_vector_limits (F : C2Immersion (M := M) I)
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {A : WeakW22Atlas (M := M) I}
    (u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE)
    (G : M → EuclideanSpace ℝ (Fin 2)) (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ, Tendsto
      (fun k ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u k).1) p) atTop (𝓝 (G p)))
    (hQ : ∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
      (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u k).1) p) atTop (𝓝 (Q p)))
    (n : ℕ) (i j : Fin 2) {f g h : E → ℝ}
    (hw : WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ f g h
      (b i) (b j) (WeakW22Atlas.testDomain I A n))
    (hg : WeakDerivativeLimits.TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
      (fun k ↦ gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i) g)
    (hh : WeakDerivativeLimits.TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
      (fun k ↦ rawSecondChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i j) h) :
    WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ f
      (gradientFieldChartReading I b (A.centres n) (gradientFromVector I hE G) i)
      (rawSecondFieldChartReading I b F (A.centres n) (gradientFromVector I hE G)
        (hessianFromVector I hE Q) i j) (b i) (b j) (WeakW22Atlas.testDomain I A n) := by
  have heg := gradient_field_reading_eq_local_limit I μ b hrho hpos (fun k ↦ (u k).1) G hG n i
    (fun K hK hKU ↦ (hw.2 K hK hKU).2.1) hg
  have heh := rawSecond_field_reading_eq_local_limit I μ b F hrho hpos u G Q hG hQ n i j
    (fun K hK hKU ↦ (hw.2 K hK hKU).2.2) hh
  have hgOn := (ae_restrict_iff' (WeakW22Atlas.isOpen_testDomain I A n).measurableSet).mp heg.symm
  have hhOn := (ae_restrict_iff' (WeakW22Atlas.isOpen_testDomain I A n).measurableSet).mp heh.symm
  refine ⟨⟨hw.1.1.congr_ae_on (.of_forall (fun _ _ ↦ rfl)) hgOn,
    hw.1.2.congr_ae_on hgOn hhOn⟩, ?_⟩
  intro K hK hKU
  exact ⟨(hw.2 K hK hKU).1,
    ((hw.2 K hK hKU).2.1).ae_eq (ae_restrict_of_ae_restrict_of_subset hKU heg.symm),
    ((hw.2 K hK hKU).2.2).ae_eq (ae_restrict_of_ae_restrict_of_subset hKU heh.symm)⟩

/-- The new covector's first coefficients have the required a.e. strong
measurability on each full weighted patch, derived from the original sequence. -/
theorem gradient_field_coeff_aestronglyMeasurable_of_vector_limit
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I}
    (u : ℕ → InvariantWeakW22T I μ b rho δ hE A)
    (G : M → EuclideanSpace ℝ (Fin 2))
    (hG : ∀ᵐ p ∂MS.mu1 I μ b rho δ, Tendsto
      (fun k ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u k)) p) atTop (𝓝 (G p)))
    (n : ℕ) (i : Fin 2) :
    AEStronglyMeasurable
      (fun p ↦ gradientFromVector I hE G p (chartFrameFib I (A.centres n) p (b i)))
      ((MS.mu1 I μ b rho δ).restrict (A.patch n)) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (InvariantWeakW22T.data I μ b (u k)).gradient_coeff_measurable n i)
    (gradientCoeff_ae_tendsto_of_vector_limit I μ b u G hG n i)

/-- The new tensor's corrected coefficients have the required a.e. strong
measurability on each full weighted patch, derived from the original sequence. -/
theorem hessian_field_coeff_aestronglyMeasurable_of_vector_limit
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I}
    (u : ℕ → InvariantWeakW22T I μ b rho δ hE A)
    (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (hQ : ∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
      (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u k)) p) atTop (𝓝 (Q p)))
    (n : ℕ) (i j : Fin 2) :
    AEStronglyMeasurable (fun p ↦ hessianFromVector I hE Q p
      (chartFrameFib I (A.centres n) p (b i)) (chartFrameFib I (A.centres n) p (b j)))
      ((MS.mu2 I μ b rho δ).restrict (A.patch n)) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (InvariantWeakW22T.data I μ b (u k)).hessian_coeff_measurable n i j)
    (hessianCoeff_ae_tendsto_of_vector_limit I μ b u Q hQ n i j)

/-- A compatible graph Cauchy sequence yields one global scalar L² class
whose weak first and second readings are those of the reconstructed global
fields. One common strict subsequence witnesses both exact vector limits, and
the chosen Hessian vector is symmetric everywhere. These same witnesses retain
all norm and measurability conclusions of the preceding limit theorems. -/
theorem exists_global_scalar_and_field_weak_limits (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    {u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE} (hu : CauchySeq u) :
    ∃ (a : ℕ → ℕ) (q₀ : Lp ℝ 2 (MS.mu0 I μ b rho δ))
      (G : M → EuclideanSpace ℝ (Fin 2)) (Q : M → EuclideanSpace ℝ (Fin 2 × Fin 2)),
      StrictMono a ∧
      (∀ᵐ p ∂MS.mu1 I μ b rho δ, Tendsto
        (fun k ↦ gradientVector I hE A (InvariantWeakW22T.raw I μ b (u (a k)).1) p)
        atTop (𝓝 (G p))) ∧
      (∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
        (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u (a k)).1) p)
        atTop (𝓝 (Q p))) ∧
      (∀ p i j, Q p (i, j) = Q p (j, i)) ∧
      Tendsto (fun k ↦ GlobalScalarWeakLimits.valueToWeightedL2 I μ b rho δ hE A (u k).1)
        atTop (𝓝 q₀) ∧
      Tendsto (fun k ↦ (eLpNorm
        (fun p ↦ (InvariantWeakW22T.raw I μ b (u k).1).fn p - q₀ p)
          2 (MS.mu0 I μ b rho δ)).toReal) atTop (𝓝 0) ∧
      (∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I (A.centres n) q₀)
        (gradientFieldChartReading I b (A.centres n) (gradientFromVector I hE G) i)
        (rawSecondFieldChartReading I b F (A.centres n) (gradientFromVector I hE G)
          (hessianFromVector I hE Q) i j) (b i) (b j) (WeakW22Atlas.testDomain I A n)) := by
  have hc : CauchySeq (fun k ↦ (u k).1) :=
    (compatibleSubmodule I b F A μ rho δ hE).subtypeL.uniformContinuous.comp_cauchySeq hu
  obtain ⟨a, G, Q, ha, hG, hQ⟩ := exists_ae_invariant_vector_limits_of_cauchy I μ b hc
  have hs := symmetricHessianVector_ae_eq_of_limit I μ b (fun k ↦ (u (a k)).1) Q hQ
  have hQs : ∀ᵐ p ∂MS.mu2 I μ b rho δ, Tendsto
      (fun k ↦ hessianVector I hE A (InvariantWeakW22T.raw I μ b (u (a k)).1) p)
      atTop (𝓝 (symmetricHessianVector Q p)) := by
    filter_upwards [hQ, hs] with p hp heq
    rwa [heq]
  obtain ⟨q₀, g, h, hq₀, hraw, hw, _, hg, hh⟩ :=
    GlobalScalarWeakLimits.exists_global_scalar_weak_chart_limits I μ b F rho δ hE hrho hpos A hu
  refine ⟨a, q₀, G, symmetricHessianVector Q, ha, hG, hQs,
    symmetricHessianVector_symmetric Q, hq₀, hraw, ?_⟩
  intro n i j
  apply weakSecond_field_readings_of_vector_limits I μ b F hrho hpos
    (fun k ↦ u (a k)) G (symmetricHessianVector Q) hG hQs n i j (hw n i j)
  · intro K hK hKU
    exact (hg n i K hK hKU).comp ha.tendsto_atTop
  · intro K hK hKU
    exact (hh n i j K hK hKU).comp ha.tendsto_atTop

end SteklovLean.InvariantFieldChartLimits

section AxiomCheck

/-- info: 'SteklovLean.InvariantFieldChartLimits.ae_eq_of_pointwise_and_L2_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.ae_eq_of_pointwise_and_L2_limits

/-- info: 'SteklovLean.InvariantFieldChartLimits.ae_eq_of_pointwise_and_locallyL2_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.ae_eq_of_pointwise_and_locallyL2_limits

/-- info: 'SteklovLean.InvariantFieldChartLimits.ae_comp_symm_of_compactWeighted_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.ae_comp_symm_of_compactWeighted_ae

/-- info: 'SteklovLean.InvariantFieldChartLimits.gradientFromVector_apply_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.gradientFromVector_apply_eq_sum

/-- info: 'SteklovLean.InvariantFieldChartLimits.hessianFromVector_apply_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.hessianFromVector_apply_eq_sum

/-- info: 'SteklovLean.InvariantFieldChartLimits.gradient_apply_tendsto_of_vector_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.gradient_apply_tendsto_of_vector_tendsto

/-- info: 'SteklovLean.InvariantFieldChartLimits.hessian_apply_tendsto_of_vector_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.hessian_apply_tendsto_of_vector_tendsto

/-- info: 'SteklovLean.InvariantFieldChartLimits.ae_comp_symm_on_testDomain_of_weighted_patch_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.ae_comp_symm_on_testDomain_of_weighted_patch_ae

/-- info: 'SteklovLean.InvariantFieldChartLimits.hessianCoeff_eq_ae_frame_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.hessianCoeff_eq_ae_frame_reading

/-- info: 'SteklovLean.InvariantFieldChartLimits.rawSecondCoeff_eq_ae_field_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.rawSecondCoeff_eq_ae_field_reading

/-- info: 'SteklovLean.InvariantFieldChartLimits.gradientCoeff_ae_tendsto_of_vector_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.gradientCoeff_ae_tendsto_of_vector_limit

/-- info: 'SteklovLean.InvariantFieldChartLimits.hessianCoeff_ae_tendsto_of_vector_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.hessianCoeff_ae_tendsto_of_vector_limit

/-- info: 'SteklovLean.InvariantFieldChartLimits.rawSecondCoeff_ae_tendsto_of_vector_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.rawSecondCoeff_ae_tendsto_of_vector_limits

/-- info: 'SteklovLean.InvariantFieldChartLimits.gradientFieldChartReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.gradientFieldChartReading

/-- info: 'SteklovLean.InvariantFieldChartLimits.rawSecondFieldChartReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.rawSecondFieldChartReading

/-- info: 'SteklovLean.InvariantFieldChartLimits.gradient_field_reading_eq_local_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.gradient_field_reading_eq_local_limit

/-- info: 'SteklovLean.InvariantFieldChartLimits.rawSecond_field_reading_eq_local_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.rawSecond_field_reading_eq_local_limit

/-- info: 'SteklovLean.InvariantFieldChartLimits.weakSecond_field_readings_of_vector_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.weakSecond_field_readings_of_vector_limits

/-- info: 'SteklovLean.InvariantFieldChartLimits.gradient_field_coeff_aestronglyMeasurable_of_vector_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.gradient_field_coeff_aestronglyMeasurable_of_vector_limit

/-- info: 'SteklovLean.InvariantFieldChartLimits.hessian_field_coeff_aestronglyMeasurable_of_vector_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.hessian_field_coeff_aestronglyMeasurable_of_vector_limit

/-- info: 'SteklovLean.InvariantFieldChartLimits.exists_global_scalar_and_field_weak_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantFieldChartLimits.exists_global_scalar_and_field_weak_limits

end AxiomCheck
