module

public import SteklovLean.BoundaryWeakScalarClasses

@[expose] public section

/-!
# Coordinate readings and bounds for the compatible invariant weak graph

The stored scalar weak coefficients are read from the actual intrinsic fields.
The second reading includes the induced Levi–Civita correction. Bounds on those
readings are prerequisites for constructing local L² limits from the global
invariant graph norm; they do not by themselves prove global completeness.
-/

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace

noncomputable section

namespace SteklovLean.InvariantWeakCoefficientBounds

open ClosableManifold GenuineWeakW22 InvariantWeakW22
open WeakCotangentTransition WeakCotangentGluing WeakCotangentRiemannian
open WeakCorrectedHessianTransition WeakCorrectedHessianGluing
open CovariantHessianTransition InducedCorrectedHessianBundle
open LeviCompatibleWeakW22 ImmersionCoordinates

/-- The intrinsic Hilbert–Schmidt magnitude controls every bilinear reading.
The proof is finite-dimensional Cauchy–Schwarz in the two basis indices. -/
theorem abs_bilinear_apply_le_hilbertSchmidt
    {T ι : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [Fintype ι]
    (B : T →L[ℝ] T →L[ℝ] ℝ) (e : OrthonormalBasis ι ℝ T) (x y : T) :
    |B x y| ≤ Real.sqrt (∑ i, ∑ j, B (e i) (e j) ^ 2) * ‖x‖ * ‖y‖ := by
  classical
  have hread : B x y = ∑ ij : ι × ι,
      (e.repr x ij.1 * e.repr y ij.2) * B (e ij.1) (e ij.2) := by
    conv_lhs => rw [← e.sum_repr x, ← e.sum_repr y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hx : ∑ i, (e.repr x i) ^ 2 = ‖x‖ ^ 2 := by
    simp only [e.repr_apply_apply]
    exact e.sum_sq_inner_right x
  have hy : ∑ i, (e.repr y i) ^ 2 = ‖y‖ ^ 2 := by
    simp only [e.repr_apply_apply]
    exact e.sum_sq_inner_right y
  have hprod : ∑ ij : ι × ι, |e.repr x ij.1 * e.repr y ij.2| ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    simp only [sq_abs, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
      hx, hy]
  calc
    |B x y| ≤ ∑ ij : ι × ι,
        |e.repr x ij.1 * e.repr y ij.2| * |B (e ij.1) (e ij.2)| := by
      rw [hread]
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun ij : ι × ι ↦ (e.repr x ij.1 * e.repr y ij.2) * B (e ij.1) (e ij.2)) Finset.univ
    _ ≤ Real.sqrt (∑ ij : ι × ι, |e.repr x ij.1 * e.repr y ij.2| ^ 2) *
        Real.sqrt (∑ ij : ι × ι, |B (e ij.1) (e ij.2)| ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg x),
        Real.sqrt_sq (norm_nonneg y)]
      simp only [sq_abs, Fintype.sum_prod_type]
      ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The chart frame on a basis vector is the actual bundle frame, on the
full chart source. -/
theorem chartFrameFib_basis_eq_frame (c p : M)
    (hp : p ∈ (extChartAt I c).source) (i : Fin 2) :
    chartFrameFib I c p (b i) =
      RiemannianGradient.frame (trivializationAt E (TangentSpace I (M := M)) c) b i p := by
  have hp' : p ∈ (chartAt H c).source := by simpa only [extChartAt_source] using hp
  exact DFunLike.congr_fun (chartFrame_eq_symmL I hp') (b i)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Reading the local cotangent on a chart basis vector recovers the stored
first weak coefficient exactly. -/
theorem localCotangentField_apply_chartFrame (c p : M)
    (hp : p ∈ (extChartAt I c).source) (g : Fin 2 → M → ℝ) (i : Fin 2) :
    localCotangentField I b c g p (chartFrameFib I c p (b i)) = g i p := by
  rw [localCotangentField, chartCovector_chartFrameFib I hp, basisCovector_apply_basis]

omit [T2Space M] in
/-- The stored gradient coefficient is the intrinsic weak covector applied
to the genuine chart frame, a.e. on every full patch. -/
theorem gradientCoeff_eq_ae_frame_reading
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I μ b rho δ hE A u) (n : ℕ) (i : Fin 2) :
    ∀ᵐ p ∂(MS.mu1 I μ b rho δ).restrict (A.patch n),
      u.gradientCoeff n i p = u.gradient p (chartFrameFib I (A.centres n) p (b i)) := by
  filter_upwards [hu.gradient_chart_reading n, ae_restrict_mem (A.patch_measurable n)]
    with p hp hpatch
  rw [hp, localCotangentField_apply_chartFrame I b _ _ (A.patch_subset_source n hpatch)]

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [SecondCountableTopology M]
  [T2Space M] [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Pointwise invariant Hilbert–Schmidt control of the weak Hessian. -/
theorem abs_hessian_apply_le (hE : Module.finrank ℝ E = 2)
    {A : WeakW22Atlas (M := M) I} (u : WeakW22Raw I A) (p : M)
    (X Y : TangentSpace I p) :
    |u.hessian p X Y| ≤ invariantHessianNorm I hE u p * ‖X‖ * ‖Y‖ := by
  exact abs_bilinear_apply_le_hilbertSchmidt (u.hessian p)
    (SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p) X Y

omit [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The intrinsic tensor wrapper recovers the model bilinear form on two
vectors of its own chart frame. -/
theorem chartCovariantTwoTensor_apply_chartFrame (F : C2Immersion (M := M) I)
    (c p : M) (hp : p ∈ (extChartAt I c).source)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    chartCovariantTwoTensor F c p B (chartFrameFib I c p v) (chartFrameFib I c p w) =
      B v w := by
  have hp' : p ∈ (chartAt H c).source := by simpa only [extChartAt_source] using hp
  have hframe (a : E) : chartFrameFib I c p a =
      (trivializationAt E (TangentSpace I (M := M)) c).symmL ℝ p a :=
    DFunLike.congr_fun (chartFrame_eq_symmL I hp') a
  rw [chartCovariantTwoTensor_apply, hframe v, hframe w,
    (trivializationAt E (TangentSpace I (M := M)) c).continuousLinearMapAt_symmL hp',
    (trivializationAt E (TangentSpace I (M := M)) c).continuousLinearMapAt_symmL hp']

omit [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The exact scalar reading of a corrected Hessian includes the actual
Christoffel correction, with its sign fixed. -/
theorem localCorrectedHessian_apply_chartFrame (F : C2Immersion (M := M) I)
    (c p : M) (hp : p ∈ (extChartAt I c).source)
    (g : Fin 2 → M → ℝ) (h : Fin 2 → Fin 2 → M → ℝ) (i j : Fin 2) :
    localCorrectedHessian F b c g h p
      (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j)) =
      h i j p - basisCovector b (fun a ↦ g a p)
        (InducedLeviChristoffelTransition.inducedLeviChristoffel F c p (b i) (b j)) := by
  rw [localCorrectedHessian, chartCovariantTwoTensor_apply_chartFrame I F c p hp,
    correctedChartHessian_apply, basisBilinear_apply_basis]

omit [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The raw second coefficient can be recovered from the compatible Hessian
and first coefficients; it is not an independent slot. -/
theorem rawSecondCoeff_eq_ae_hessian_reading (F : C2Immersion (M := M) I)
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A} (ν : Measure M)
    (hu : HasLeviHessian I b F ν A u) (n : ℕ) (i j : Fin 2) :
    ∀ᵐ p ∂ν.restrict (A.patch n), u.rawSecondCoeff n i j p =
      u.hessian p (chartFrameFib I (A.centres n) p (b i))
        (chartFrameFib I (A.centres n) p (b j)) +
      basisCovector b (fun a ↦ u.gradientCoeff n a p)
        (InducedLeviChristoffelTransition.inducedLeviChristoffel F (A.centres n) p (b i) (b j)) := by
  filter_upwards [hu n, ae_restrict_mem (A.patch_measurable n)] with p hp hpatch
  rw [hp, localCorrectedHessian_apply_chartFrame I b F _ _
    (A.patch_subset_source n hpatch)]
  ring

omit [T2Space M] in
/-- A measurable positive weight makes all weighted slots mutually
absolutely continuous. This transfers local intrinsic readings between slots. -/
theorem weighted_slots_absolutelyContinuous {rho : M → ℝ}
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) (s t : ℝ) :
    (Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho s) ≪
      (Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t) :=
  (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' (Pointwise.measurable_wt hrho t).aemeasurable
      (Eventually.of_forall fun p ↦ (Pointwise.wt_pos (hpos p) t).ne'))

omit [T2Space M] in
/-- Coefficients of the intrinsic gradient obey the expected pointwise
operator-norm bound on each full patch. -/
theorem abs_gradientCoeff_le_ae
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I μ b rho δ hE A u) (n : ℕ) (i : Fin 2) :
    ∀ᵐ p ∂(MS.mu1 I μ b rho δ).restrict (A.patch n),
      |u.gradientCoeff n i p| ≤ invariantGradientNorm I u p *
        ‖chartFrameFib I (A.centres n) p (b i)‖ := by
  filter_upwards [gradientCoeff_eq_ae_frame_reading I μ b hu n i] with p hp
  rw [hp, ← Real.norm_eq_abs]
  exact (u.gradient p).le_opNorm _

/-- The intrinsic frame bound on a compact yields a coefficient bound
uniform in every weak representative. -/
theorem exists_gradientCoeff_bound_on_compact
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I μ b rho δ hE A u →
      ∀ᵐ p ∂(MS.mu1 I μ b rho δ).restrict S,
        |u.gradientCoeff n i p| ≤ C * invariantGradientNorm I u p := by
  have hSsource : S ⊆ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using hSA.trans (A.patch_subset_source n)
  obtain ⟨C, hC, hbound⟩ := exists_bound_norm_frame I (A.centres n) b i hS hSsource
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hcoef := ae_restrict_of_ae_restrict_of_subset hSA
    (abs_gradientCoeff_le_ae I μ b hu n i)
  filter_upwards [hcoef, ae_restrict_mem hS.measurableSet] with p hp hpS
  rw [chartFrameFib_basis_eq_frame I b _ _ (A.patch_subset_source n (hSA hpS))] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left (hbound p hpS)
    (invariantGradientNorm_nonneg I u p)).trans_eq (mul_comm _ _))

/-- The raw second coefficient is bounded by the invariant Hessian and
gradient. The connection contribution remains the actual chart-frame vector. -/
theorem abs_rawSecondCoeff_le_ae (F : C2Immersion (M := M) I)
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I μ b rho δ hE A u)
    (huLevi : HasLeviHessian I b F (MS.mu2 I μ b rho δ) A u)
    (n : ℕ) (i j : Fin 2) :
    ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict (A.patch n),
      |u.rawSecondCoeff n i j p| ≤
        invariantHessianNorm I hE u p * ‖chartFrameFib I (A.centres n) p (b i)‖ *
          ‖chartFrameFib I (A.centres n) p (b j)‖ +
        invariantGradientNorm I u p * ‖chartFrameFib I (A.centres n) p
          (InducedLeviChristoffelTransition.inducedLeviChristoffel F (A.centres n) p (b i) (b j))‖ := by
  have hgrad : ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p :=
    ((weighted_slots_absolutelyContinuous I μ b hrho hpos (2 * δ + 4) (2 * δ + 2)).restrict
      (A.patch n)).ae_le (hu.gradient_chart_reading n)
  filter_upwards [rawSecondCoeff_eq_ae_hessian_reading I b F _ huLevi n i j,
    hgrad, ae_restrict_mem (A.patch_measurable n)] with p hp hg hpatch
  have hsource := A.patch_subset_source n hpatch
  let Γ := InducedLeviChristoffelTransition.inducedLeviChristoffel F (A.centres n) p (b i) (b j)
  have hΓ : basisCovector b (fun a ↦ u.gradientCoeff n a p) Γ =
      u.gradient p (chartFrameFib I (A.centres n) p Γ) := by
    rw [hg, localCotangentField, chartCovector_chartFrameFib I hsource]
  rw [hp, hΓ]
  have hgBound : |u.gradient p (chartFrameFib I (A.centres n) p Γ)| ≤
      invariantGradientNorm I u p * ‖chartFrameFib I (A.centres n) p Γ‖ := by
    rw [← Real.norm_eq_abs]
    exact (u.gradient p).le_opNorm _
  exact (abs_add_le _ _).trans (add_le_add
    (abs_hessian_apply_le I hE u p _ _) hgBound)

/-- Compactly localized first coefficients belong to the actual weighted
gradient L² slot, by the intrinsic norm bound and the existing a.e. measurability. -/
theorem gradientCoeff_memLp_on_compact
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I μ b rho δ hE A u) (n : ℕ) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    MemLp (u.gradientCoeff n i) 2 ((MS.mu1 I μ b rho δ).restrict S) := by
  obtain ⟨C, _, hbound⟩ := exists_gradientCoeff_bound_on_compact I μ b rho δ hE A n i hS hSA
  apply ((hu.gradient_mem.restrict S).const_mul C).mono'
    ((hu.gradient_coeff_measurable n i).mono_measure (Measure.restrict_mono hSA le_rfl))
  simpa only [Real.norm_eq_abs] using hbound u hu

/-- The compact coefficient reading has a bound uniform in the entire
invariant weak carrier, measured by its global gradient slot. -/
theorem exists_gradientCoeff_L2_bound_on_compact
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I μ b rho δ hE A u →
      weakLpTerm (u.gradientCoeff n i) ((MS.mu1 I μ b rho δ).restrict S) ≤
        C * weakLpTerm (invariantGradientNorm I u) (MS.mu1 I μ b rho δ) := by
  obtain ⟨C, hC, hbound⟩ := exists_gradientCoeff_bound_on_compact I μ b rho δ hE A n i hS hSA
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hcmp : eLpNorm (u.gradientCoeff n i) 2 ((MS.mu1 I μ b rho δ).restrict S) ≤
      eLpNorm (C • invariantGradientNorm I u) 2 ((MS.mu1 I μ b rho δ).restrict S) := by
    apply eLpNorm_mono_ae_real
      ((hu.gradient_coeff_measurable n i).mono_measure (Measure.restrict_mono hSA le_rfl))
    simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul] using hbound u hu
  have hfin := (hu.gradient_mem.restrict S).const_smul C
  have hreal := ENNReal.toReal_mono hfin.eLpNorm_ne_top hcmp
  change weakLpTerm (u.gradientCoeff n i) _ ≤ weakLpTerm (C • invariantGradientNorm I u) _ at hreal
  rw [weakLpTerm_smul, abs_of_nonneg hC] at hreal
  apply hreal.trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact ENNReal.toReal_mono hu.gradient_mem.eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)

/-- The sharper localized form of the same estimate keeps the gradient norm on the compact
piece.  This is the form needed when the source carries only a compact W12 seminorm. -/
theorem exists_gradientCoeff_L2_bound_on_compact_restrict
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I μ b rho δ hE A u →
      weakLpTerm (u.gradientCoeff n i) ((MS.mu1 I μ b rho δ).restrict S) ≤
        C * weakLpTerm (invariantGradientNorm I u)
          ((MS.mu1 I μ b rho δ).restrict S) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_gradientCoeff_bound_on_compact I μ b rho δ hE A n i hS hSA
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hcmp : eLpNorm (u.gradientCoeff n i) 2
      ((MS.mu1 I μ b rho δ).restrict S) ≤
      eLpNorm (C • invariantGradientNorm I u) 2
        ((MS.mu1 I μ b rho δ).restrict S) := by
    apply eLpNorm_mono_ae_real
      ((hu.gradient_coeff_measurable n i).mono_measure (Measure.restrict_mono hSA le_rfl))
    simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul] using hbound u hu
  have hfin := (hu.gradient_mem.restrict S).const_smul C
  have hreal := ENNReal.toReal_mono hfin.eLpNorm_ne_top hcmp
  change weakLpTerm (u.gradientCoeff n i) _ ≤
    weakLpTerm (C • invariantGradientNorm I u) _ at hreal
  rw [weakLpTerm_smul, abs_of_nonneg hC] at hreal
  exact hreal

/-- The first coefficient on a fixed compact patch, as a linear map into
the weighted L² space of that same patch. -/
def gradientCoeffToL2Linear
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    InvariantWeakW22T I μ b rho δ hE A →ₗ[ℝ] Lp ℝ 2 ((MS.mu1 I μ b rho δ).restrict S) where
  toFun u := (gradientCoeff_memLp_on_compact I μ b (InvariantWeakW22T.data I μ b u)
    n i hS hSA).toLp _
  map_add' u v := by
    exact MemLp.toLp_add
      (gradientCoeff_memLp_on_compact I μ b (InvariantWeakW22T.data I μ b u) n i hS hSA)
      (gradientCoeff_memLp_on_compact I μ b (InvariantWeakW22T.data I μ b v) n i hS hSA)
  map_smul' c u := by
    exact MemLp.toLp_const_smul c
      (gradientCoeff_memLp_on_compact I μ b (InvariantWeakW22T.data I μ b u) n i hS hSA)

theorem exists_bound_gradientCoeffToL2Linear
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : InvariantWeakW22T I μ b rho δ hE A,
      ‖gradientCoeffToL2Linear I μ b rho δ hE A n i hS hSA u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_gradientCoeff_L2_bound_on_compact I μ b rho δ hE A n i hS hSA
  refine ⟨C, hC, fun u ↦ ?_⟩
  have h := hbound (InvariantWeakW22T.raw I μ b u) (InvariantWeakW22T.data I μ b u)
  change ‖(gradientCoeff_memLp_on_compact I μ b (InvariantWeakW22T.data I μ b u)
    n i hS hSA).toLp _‖ ≤ C * ‖u‖
  rw [Lp.norm_toLp]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  exact (le_add_of_nonneg_left (weakLpTerm_nonneg _ _)).trans
    (le_add_of_nonneg_right (weakLpTerm_nonneg _ _))

/-- A bounded local coefficient reader is constructed from the geometric
frame bound, rather than assumed as analytic input. -/
def gradientCoeffToL2
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    InvariantWeakW22T I μ b rho δ hE A →L[ℝ] Lp ℝ 2 ((MS.mu1 I μ b rho δ).restrict S) :=
  (gradientCoeffToL2Linear I μ b rho δ hE A n i hS hSA).mkContinuous
    (exists_bound_gradientCoeffToL2Linear I μ b rho δ hE A n i hS hSA).choose
    (exists_bound_gradientCoeffToL2Linear I μ b rho δ hE A n i hS hSA).choose_spec.2

/-- The bounded reader represents the original coefficient a.e. on its
compact patch, independently of Lp's choice of function representative. -/
theorem gradientCoeffToL2_coe_ae
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    (gradientCoeffToL2 I μ b rho δ hE A n i hS hSA u : M → ℝ)
      =ᵐ[(MS.mu1 I μ b rho δ).restrict S] (InvariantWeakW22T.raw I μ b u).gradientCoeff n i :=
  (gradientCoeff_memLp_on_compact I μ b (InvariantWeakW22T.data I μ b u) n i hS hSA).coeFn_toLp

/-- Every global graph Cauchy sequence has actual local weighted L² limits
of its first coefficients. Only the compact and its chart inclusion are inputs. -/
theorem exists_gradientCoeff_limit_of_cauchy
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n)
    {u : ℕ → InvariantWeakW22T I μ b rho δ hE A} (hu : CauchySeq u) :
    ∃ g : Lp ℝ 2 ((MS.mu1 I μ b rho δ).restrict S),
      Tendsto (fun k ↦ gradientCoeffToL2 I μ b rho δ hE A n i hS hSA (u k))
        atTop (𝓝 g) := by
  apply cauchySeq_tendsto_of_complete
  exact (gradientCoeffToL2 I μ b rho δ hE A n i hS hSA).uniformContinuous.comp_cauchySeq hu

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.abs_bilinear_apply_le_hilbertSchmidt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_bilinear_apply_le_hilbertSchmidt

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartFrameFib_basis_eq_frame

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.localCotangentField_apply_chartFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localCotangentField_apply_chartFrame

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.gradientCoeff_eq_ae_frame_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradientCoeff_eq_ae_frame_reading

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.abs_hessian_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_hessian_apply_le

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.chartCovariantTwoTensor_apply_chartFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartCovariantTwoTensor_apply_chartFrame

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.localCorrectedHessian_apply_chartFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localCorrectedHessian_apply_chartFrame

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.rawSecondCoeff_eq_ae_hessian_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawSecondCoeff_eq_ae_hessian_reading

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.weighted_slots_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_slots_absolutelyContinuous

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.abs_gradientCoeff_le_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_gradientCoeff_le_ae

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.exists_gradientCoeff_bound_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_gradientCoeff_bound_on_compact

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.abs_rawSecondCoeff_le_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_rawSecondCoeff_le_ae

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.gradientCoeff_memLp_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradientCoeff_memLp_on_compact

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.exists_gradientCoeff_L2_bound_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_gradientCoeff_L2_bound_on_compact

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.exists_gradientCoeff_L2_bound_on_compact_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_gradientCoeff_L2_bound_on_compact_restrict

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.gradientCoeffToL2Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradientCoeffToL2Linear

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.exists_bound_gradientCoeffToL2Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_gradientCoeffToL2Linear

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.gradientCoeffToL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradientCoeffToL2

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.gradientCoeffToL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradientCoeffToL2_coe_ae

/-- info: 'SteklovLean.InvariantWeakCoefficientBounds.exists_gradientCoeff_limit_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_gradientCoeff_limit_of_cauchy

end SteklovLean.InvariantWeakCoefficientBounds
