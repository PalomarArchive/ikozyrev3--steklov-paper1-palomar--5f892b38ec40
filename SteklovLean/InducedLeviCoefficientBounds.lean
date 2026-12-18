module

public import SteklovLean.InvariantWeakCoefficientBounds
public import SteklovLean.Cutoff

@[expose] public section

/-!
# Compact bounds for the actual induced connection coefficients

Local chart frames are replaced by global smooth sections with the same germ
before invoking regularity of the connection. The resulting bounds concern the
actual induced Levi–Civita correction used in the compatible weak carrier.
-/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.InducedLeviCoefficientBounds

open RiemannianGradient InducedLeviChristoffelTransition
open InvariantWeakCoefficientBounds ImmersionCoordinates ImmersionLeviCivita
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 WeakCotangentTransition
open WeakCotangentGluing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Turning the model Christoffel coefficient back into a tangent vector
recovers the covariant derivative of the actual constant-coordinate field. -/
theorem chartFrame_christoffel_eq_cov
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (c p : M) (v w : E) (hp : p ∈ (chartAt H c).source) :
    chartFrameFib I c p (chartChristoffel cov c p v w) =
      cov (chartConstantField (I := I) c w) p (chartFrameFib I c p v) := by
  rw [chartChristoffel_apply_eq_connection cov c p v w hp]
  have hf (z : E) : chartFrameFib I c p z =
      (trivializationAt E (TangentSpace I (M := M)) c).symmL ℝ p z :=
    DFunLike.congr_fun (chartFrame_eq_symmL I hp) z
  rw [hf, hf, (trivializationAt E (TangentSpace I (M := M)) c).symmL_continuousLinearMapAt hp]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- A continuous connection acting on a local coordinate field has a
continuous tangent-vector value on its full chart source. -/
theorem continuousOn_chartFrame_christoffel
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (b : Module.Basis (Fin 2) ℝ E) (c : M) (i j : Fin 2) :
    ContinuousOn (fun p ↦ (⟨p, chartFrameFib I c p (chartChristoffel cov c p (b i) (b j))⟩ :
      TangentBundle I M)) (chartAt H c).source := by
  intro p hp
  let τ := trivializationAt E (TangentSpace I (M := M)) c
  obtain ⟨X, hX, hXeq⟩ := exists_contMDiff_global_germ_frame_of_mem
    (n := (∞ : ℕ∞ω)) τ b I hp i
  obtain ⟨Y, hY, hYeq⟩ := exists_contMDiff_global_germ_frame_of_mem
    (n := (∞ : ℕ∞ω)) τ b I hp j
  have hYchart : ∀ᶠ q in 𝓝 p, chartConstantField (I := I) c (b j) q = Y q := by
    filter_upwards [hYeq, (chartAt H c).open_source.mem_nhds hp] with q hq hqc
    change chartFrameFib I c q (b j) = Y q
    exact (chartFrameFib_basis_eq_frame I b c q
      (by simpa only [extChartAt_source] using hqc) j).trans hq
  have hcovY : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun q ↦ (⟨q, cov Y q⟩ :
        TotalSpace (E →L[ℝ] E) (fun q : M ↦ TangentSpace I q →L[ℝ] TangentSpace I q))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff (hY.of_le (by norm_num)).contMDiffOn
  have hcont : ContinuousAt
      (fun q ↦ (⟨q, cov Y q (X q)⟩ : TangentBundle I M)) p :=
    hcovY.continuous.continuousAt.clm_bundle_apply hX.continuous.continuousAt
  apply (hcont.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [hXeq, hYchart.eventually_nhds,
    (chartAt H c).open_source.mem_nhds hp] with q hXq hYq hqc
  apply congrArg (TotalSpace.mk' E q)
  rw [chartFrame_christoffel_eq_cov I cov c q (b i) (b j) hqc]
  have hcovEq : cov (chartConstantField (I := I) c (b j)) q = cov Y q :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (chartConstantField_mdifferentiableAt c q (b j) hqc)
      ((hY q).mdifferentiableAt (by simp)) univ_mem hYq
  rw [hcovEq, chartFrameFib_basis_eq_frame I b c q
    (by simpa only [extChartAt_source] using hqc) i]
  exact congrArg (cov Y q) hXq

/-- Continuity of the intrinsic norm of the actual induced correction.
The immersion supplies connection regularity; no Christoffel regularity is assumed. -/
theorem continuousOn_norm_inducedLeviCorrection
    (F : C2Immersion (M := M) I) (b : Module.Basis (Fin 2) ℝ E)
    (c : M) (i j : Fin 2) :
    ContinuousOn (fun p ↦ ‖chartFrameFib I c p (inducedLeviChristoffel F c p (b i) (b j))‖)
      (chartAt H c).source := by
  have hfield : ContinuousOn (fun p ↦
      (⟨p, chartFrameFib I c p (inducedLeviChristoffel F c p (b i) (b j))⟩ :
        TangentBundle I M)) (chartAt H c).source :=
    continuousOn_chartFrame_christoffel I (inducedLeviConnection F)
      (inducedLeviConnection_contMDiff_zero F) b c i j
  have hinner := hfield.inner_bundle hfield
  apply (Real.continuous_sqrt.comp_continuousOn hinner).congr
  intro p _
  dsimp only [Function.comp_def]
  rw (transparency := .default) [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The Levi correction is bounded on every compact subset of a full chart
source, with a constant constructed from the actual continuous connection. -/
theorem exists_bound_norm_inducedLeviCorrection
    (F : C2Immersion (M := M) I) (b : Module.Basis (Fin 2) ℝ E)
    (c : M) (i j : Fin 2) {S : Set M} (hS : IsCompact S)
    (hSsource : S ⊆ (chartAt H c).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S,
      ‖chartFrameFib I c p (inducedLeviChristoffel F c p (b i) (b j))‖ ≤ C := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, le_rfl, fun p hp ↦ absurd hp (notMem_empty p)⟩
  obtain ⟨p, hp, hmax⟩ := hS.exists_isMaxOn hSne
    ((continuousOn_norm_inducedLeviCorrection I F b c i j).mono hSsource)
  exact ⟨_, norm_nonneg _, fun q hq ↦ hmax hq⟩

omit [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The actual model Christoffel readings are continuous on the full chart
source, by taking coordinates of the continuous intrinsic correction. -/
theorem continuousOn_inducedLeviChristoffel_apply
    (F : C2Immersion (M := M) I) (b : Module.Basis (Fin 2) ℝ E)
    (c : M) (i j : Fin 2) :
    ContinuousOn (fun p ↦ inducedLeviChristoffel F c p (b i) (b j))
      (chartAt H c).source := by
  let τ := trivializationAt E (TangentSpace I (M := M)) c
  have hfield : ContinuousOn (fun p ↦
      (⟨p, chartFrameFib I c p (inducedLeviChristoffel F c p (b i) (b j))⟩ :
        TangentBundle I M)) (chartAt H c).source :=
    continuousOn_chartFrame_christoffel I (inducedLeviConnection F)
      (inducedLeviConnection_contMDiff_zero F) b c i j
  have hcoords := (τ.continuousOn.comp hfield (fun p hp ↦ hp)).snd
  apply hcoords.congr
  intro p hp
  dsimp only [Function.comp_def]
  have hf (z : E) : chartFrameFib I c p z = τ.symmL ℝ p z :=
    DFunLike.congr_fun (chartFrame_eq_symmL I hp) z
  rw [hf, ← τ.continuousLinearMapAt_apply_of_mem ℝ hp, τ.continuousLinearMapAt_symmL hp]

variable (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Raw second coefficients have genuine local a.e. measurability from the
stored Hessian readings and the now-proved regularity of the actual connection. -/
theorem rawSecondCoeff_aestronglyMeasurable
    (F : C2Immersion (M := M) I) {rho : M → ℝ} {δ : ℝ}
    {hE : Module.finrank ℝ E = 2} (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I μ b rho δ hE A u)
    (huLevi : HasLeviHessian I b F (MS.mu2 I μ b rho δ) A u)
    (n : ℕ) (i j : Fin 2) :
    AEStronglyMeasurable (u.rawSecondCoeff n i j)
      ((MS.mu2 I μ b rho δ).restrict (A.patch n)) := by
  have hpatch : A.patch n ⊆ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using A.patch_subset_source n
  have hΓ (k : Fin 2) : AEStronglyMeasurable
      (fun p ↦ b.coord k (inducedLeviChristoffel F (A.centres n) p (b i) (b j)))
      ((MS.mu2 I μ b rho δ).restrict (A.patch n)) := by
    apply ContinuousOn.aestronglyMeasurable
      (s := A.patch n) _ (A.patch_measurable n)
    exact ((b.coord k).toContinuousLinearMap.continuous.comp_continuousOn
      (continuousOn_inducedLeviChristoffel_apply I F b (A.centres n) i j)).mono hpatch
  have hg (k : Fin 2) : AEStronglyMeasurable (u.gradientCoeff n k)
      ((MS.mu2 I μ b rho δ).restrict (A.patch n)) :=
    (hu.gradient_coeff_measurable n k).mono_ac
      ((weighted_slots_absolutelyContinuous I μ b hrho hpos (2 * δ + 4) (2 * δ + 2)).restrict _)
  have hmeas : AEStronglyMeasurable (fun p ↦ u.hessianCoeff n i j p +
      ∑ k : Fin 2, u.gradientCoeff n k p *
        b.coord k (inducedLeviChristoffel F (A.centres n) p (b i) (b j)))
      ((MS.mu2 I μ b rho δ).restrict (A.patch n)) :=
    (hu.hessian_coeff_measurable n i j).add
      (Finset.aestronglyMeasurable_fun_sum _ (fun k _ ↦ (hg k).mul (hΓ k)))
  apply hmeas.congr
  filter_upwards [rawSecondCoeff_eq_ae_hessian_reading I b F _ huLevi n i j,
    hu.hessian_chart_reading n, ae_restrict_mem (A.patch_measurable n)] with p hp hH hpA
  have hsource := A.patch_subset_source n hpA
  rw [hp, hH, chartFrameFib_basis_eq_frame I b _ _ hsource i,
    chartFrameFib_basis_eq_frame I b _ _ hsource j,
    IntrinsicChartNorm.localCovariant2Field_frame_reading I b hsource]
  rfl

/-- On a compact, the second weight is bounded by a constant times the
first weight. This is a local comparison, with its constant constructed from rho. -/
theorem exists_mu2_restrict_le_smul_mu1
    {rho : M → ℝ} (δ : ℝ) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {S : Set M} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ (MS.mu2 I μ b rho δ).restrict S ≤
      ENNReal.ofReal C • (MS.mu1 I μ b rho δ).restrict S := by
  obtain ⟨C, hC, hbound⟩ := Cutoff.wt_add_two_le_on_compact rho (δ + 1) hrho hpos hS
  have hbound' : ∀ p ∈ S, Pointwise.wt rho (2 * δ + 4) p ≤
      ENNReal.ofReal C * Pointwise.wt rho (2 * δ + 2) p := by
    have h1 : 2 * (δ + 1) + 2 = 2 * δ + 4 := by ring
    have h2 : 2 * (δ + 1) = 2 * δ + 2 := by ring
    rw [h1, h2] at hbound
    exact hbound
  refine ⟨C, hC, ?_⟩
  change ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho (2 * δ + 4))).restrict S ≤
    ENNReal.ofReal C •
      ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho (2 * δ + 2))).restrict S
  rw [restrict_withDensity hS.measurableSet, restrict_withDensity hS.measurableSet,
    ← withDensity_smul _ (Pointwise.measurable_wt hrho.measurable _)]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
  exact hbound' p hp

/-- The two intrinsic slots control raw second coefficients uniformly over
all compatible representatives on a fixed compact patch. -/
theorem exists_rawSecondCoeff_bound_on_compact
    (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I μ b rho δ hE A u →
      HasLeviHessian I b F (MS.mu2 I μ b rho δ) A u →
      ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict S,
        |u.rawSecondCoeff n i j p| ≤
          C * invariantHessianNorm I hE u p + D * invariantGradientNorm I u p := by
  have hSsource : S ⊆ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using hSA.trans (A.patch_subset_source n)
  obtain ⟨Ci, hCi, hbi⟩ := ClosableManifold.exists_bound_norm_frame I (A.centres n) b i hS hSsource
  obtain ⟨Cj, hCj, hbj⟩ := ClosableManifold.exists_bound_norm_frame I (A.centres n) b j hS hSsource
  obtain ⟨D, hD, hbD⟩ := exists_bound_norm_inducedLeviCorrection I F b (A.centres n) i j hS hSsource
  refine ⟨Ci * Cj, D, mul_nonneg hCi hCj, hD, fun u hu hLevi ↦ ?_⟩
  have hbound := ae_restrict_of_ae_restrict_of_subset hSA
    (abs_rawSecondCoeff_le_ae I μ b F hrho hpos hu hLevi n i j)
  filter_upwards [hbound, ae_restrict_mem hS.measurableSet] with p hp hpS
  have hsource := A.patch_subset_source n (hSA hpS)
  have hi : ‖chartFrameFib I (A.centres n) p (b i)‖ ≤ Ci := by
    rw [chartFrameFib_basis_eq_frame I b _ _ hsource i]
    exact hbi p hpS
  have hj : ‖chartFrameFib I (A.centres n) p (b j)‖ ≤ Cj := by
    rw [chartFrameFib_basis_eq_frame I b _ _ hsource j]
    exact hbj p hpS
  apply hp.trans
  apply add_le_add
  · calc
      _ ≤ invariantHessianNorm I hE u p * Ci * Cj :=
        mul_le_mul (mul_le_mul_of_nonneg_left hi (invariantHessianNorm_nonneg I hE u p)) hj
          (norm_nonneg _) (mul_nonneg (invariantHessianNorm_nonneg I hE u p) hCi)
      _ = _ := by ring
  · exact (mul_le_mul_of_nonneg_left (hbD p hpS)
      (invariantGradientNorm_nonneg I u p)).trans_eq (mul_comm _ _)

/-- On a compact chart piece, the actual covariant-Hessian frame reading is bounded by the raw
second coefficient plus a uniform connection multiple of the intrinsic gradient norm. -/
theorem exists_hessianFrame_bound_by_rawSecond_on_compact
    (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I μ b rho δ hE A u →
      HasLeviHessian I b F (MS.mu2 I μ b rho δ) A u →
      ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict S,
        |u.hessian p (chartFrameFib I (A.centres n) p (b i))
            (chartFrameFib I (A.centres n) p (b j))| ≤
          |u.rawSecondCoeff n i j p| + D * invariantGradientNorm I u p := by
  have hSsource : S ⊆ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using hSA.trans (A.patch_subset_source n)
  obtain ⟨D, hD, hbD⟩ :=
    exists_bound_norm_inducedLeviCorrection I F b (A.centres n) i j hS hSsource
  refine ⟨D, hD, fun u hu hLevi ↦ ?_⟩
  have hraw := ae_restrict_of_ae_restrict_of_subset hSA
    (rawSecondCoeff_eq_ae_hessian_reading I b F _ hLevi n i j)
  have hgradPatch : ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p :=
    ((weighted_slots_absolutelyContinuous I μ b hrho hpos (2 * δ + 4) (2 * δ + 2)).restrict
      (A.patch n)).ae_le (hu.gradient_chart_reading n)
  have hgrad := ae_restrict_of_ae_restrict_of_subset hSA hgradPatch
  filter_upwards [hraw, hgrad, ae_restrict_mem hS.measurableSet] with p hp hg hpS
  have hsource := A.patch_subset_source n (hSA hpS)
  let Γ := inducedLeviChristoffel F (A.centres n) p (b i) (b j)
  have hΓ : basisCovector b (fun a ↦ u.gradientCoeff n a p) Γ =
      u.gradient p (chartFrameFib I (A.centres n) p Γ) := by
    rw [hg, localCotangentField, chartCovector_chartFrameFib I hsource]
  have hgBound : |u.gradient p (chartFrameFib I (A.centres n) p Γ)| ≤
      invariantGradientNorm I u p * ‖chartFrameFib I (A.centres n) p Γ‖ := by
    rw [← Real.norm_eq_abs]
    exact (u.gradient p).le_opNorm _
  have hΓBound : ‖chartFrameFib I (A.centres n) p Γ‖ ≤ D := hbD p hpS
  calc
    |u.hessian p (chartFrameFib I (A.centres n) p (b i))
        (chartFrameFib I (A.centres n) p (b j))| =
        |u.rawSecondCoeff n i j p -
          u.gradient p (chartFrameFib I (A.centres n) p Γ)| := by
      congr 1
      rw [hp, hΓ]
      ring
    _ ≤ |u.rawSecondCoeff n i j p| +
        |u.gradient p (chartFrameFib I (A.centres n) p Γ)| := abs_sub _ _
    _ ≤ |u.rawSecondCoeff n i j p| +
        invariantGradientNorm I u p * ‖chartFrameFib I (A.centres n) p Γ‖ :=
      add_le_add le_rfl hgBound
    _ ≤ |u.rawSecondCoeff n i j p| + invariantGradientNorm I u p * D :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hΓBound
        (invariantGradientNorm_nonneg I u p))
    _ = |u.rawSecondCoeff n i j p| + D * invariantGradientNorm I u p := by ring

/-- Second coefficients belong to local weighted L² using the actual
connection bound and the proved compact comparison of the two weighted slots. -/
theorem rawSecondCoeff_memLp_on_compact
    (F : C2Immersion (M := M) I) {rho : M → ℝ} {δ : ℝ}
    {hE : Module.finrank ℝ E = 2} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I μ b rho δ hE A u)
    (huLevi : HasLeviHessian I b F (MS.mu2 I μ b rho δ) A u)
    (n : ℕ) (i j : Fin 2) {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    MemLp (u.rawSecondCoeff n i j) 2 ((MS.mu2 I μ b rho δ).restrict S) := by
  obtain ⟨Cw, _, hmeasure⟩ := exists_mu2_restrict_le_smul_mu1 I μ b δ hrho hpos hS
  have hg := (hu.gradient_mem.restrict S).of_measure_le_smul ENNReal.ofReal_ne_top hmeasure
  obtain ⟨C, D, _, _, hbound⟩ :=
    exists_rawSecondCoeff_bound_on_compact I μ b F rho δ hE hrho.measurable hpos A n i j hS hSA
  apply (((hu.hessian_mem.restrict S).const_mul C).add (hg.const_mul D)).mono'
    ((rawSecondCoeff_aestronglyMeasurable I μ b F hrho.measurable hpos hu huLevi n i j).mono_measure
      (Measure.restrict_mono hSA le_rfl))
  simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound u hu huLevi

/-- A physical Hessian reading in two vectors of one chart frame belongs to the compact second
weighted L2 slot. -/
theorem hessianFrame_memLp_on_compact
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I μ b rho δ hE A u) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    MemLp (fun p ↦ u.hessian p (chartFrameFib I (A.centres n) p (b i))
      (chartFrameFib I (A.centres n) p (b j))) 2 ((MS.mu2 I μ b rho δ).restrict S) := by
  have hSsource : S ⊆ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using hSA.trans (A.patch_subset_source n)
  obtain ⟨Ci, hCi, hi⟩ := ClosableManifold.exists_bound_norm_frame
    I (A.centres n) b i hS hSsource
  obtain ⟨Cj, hCj, hj⟩ := ClosableManifold.exists_bound_norm_frame
    I (A.centres n) b j hS hSsource
  have hmeas : AEStronglyMeasurable
      (fun p ↦ u.hessian p (chartFrameFib I (A.centres n) p (b i))
        (chartFrameFib I (A.centres n) p (b j)))
      ((MS.mu2 I μ b rho δ).restrict S) := by
    apply ((hu.hessian_coeff_measurable n i j).mono_measure
      (Measure.restrict_mono hSA le_rfl)).congr
    have hread := ae_restrict_of_ae_restrict_of_subset hSA (hu.hessian_chart_reading n)
    filter_upwards [hread, ae_restrict_mem hS.measurableSet] with p hp hpS
    have hsource : p ∈ (extChartAt I (A.centres n)).source := by
      simpa only [extChartAt_source] using hSsource hpS
    rw [hp, chartFrameFib_basis_eq_frame I b _ _ hsource i,
      chartFrameFib_basis_eq_frame I b _ _ hsource j,
      IntrinsicChartNorm.localCovariant2Field_frame_reading I b hsource]
  apply ((hu.hessian_mem.restrict S).const_mul (Ci * Cj)).mono' hmeas
  filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
  have hb := InvariantWeakCoefficientBounds.abs_hessian_apply_le I hE u p
    (chartFrameFib I (A.centres n) p (b i)) (chartFrameFib I (A.centres n) p (b j))
  have hfi : ‖chartFrameFib I (A.centres n) p (b i)‖ ≤ Ci := by
    rw [chartFrameFib_basis_eq_frame I b _ _
      (by simpa only [extChartAt_source] using hSsource hp) i]
    exact hi p hp
  have hfj : ‖chartFrameFib I (A.centres n) p (b j)‖ ≤ Cj := by
    rw [chartFrameFib_basis_eq_frame I b _ _
      (by simpa only [extChartAt_source] using hSsource hp) j]
    exact hj p hp
  rw [Real.norm_eq_abs]
  apply hb.trans
  calc
    _ ≤ invariantHessianNorm I hE u p * Ci * Cj :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfi (invariantHessianNorm_nonneg I hE u p)) hfj
        (norm_nonneg _) (mul_nonneg (invariantHessianNorm_nonneg I hE u p) hCi)
    _ = Ci * Cj * invariantHessianNorm I hE u p := by ring

/-- The compact physical L2 norm of one covariant-Hessian frame reading is controlled by the
corresponding raw second coefficient and the physical gradient slot.  The second-to-first weight
comparison is included in the constants. -/
theorem exists_hessianFrame_L2_bound_by_rawSecond_on_compact
    (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I μ b rho δ hE A u →
      HasLeviHessian I b F (MS.mu2 I μ b rho δ) A u →
      weakLpTerm
          (fun p ↦ u.hessian p (chartFrameFib I (A.centres n) p (b i))
            (chartFrameFib I (A.centres n) p (b j)))
          ((MS.mu2 I μ b rho δ).restrict S) ≤
        weakLpTerm (u.rawSecondCoeff n i j) ((MS.mu2 I μ b rho δ).restrict S) +
          D * weakLpTerm (invariantGradientNorm I u) ((MS.mu1 I μ b rho δ).restrict S) := by
  obtain ⟨D0, hD0, hpoint⟩ :=
    exists_hessianFrame_bound_by_rawSecond_on_compact I μ b F rho δ hE
      hrho.measurable hpos A n i j hS hSA
  obtain ⟨Cw, hCw, hmeasure⟩ := exists_mu2_restrict_le_smul_mu1 I μ b δ hrho hpos hS
  let W : ℝ := (ENNReal.ofReal Cw ^ (1 / (2 : ℝ≥0∞)).toReal).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  refine ⟨D0 * W, mul_nonneg hD0 hW, fun u hu hLevi ↦ ?_⟩
  let ν2 := (MS.mu2 I μ b rho δ).restrict S
  let ν1 := (MS.mu1 I μ b rho δ).restrict S
  let r : M → ℝ := u.rawSecondCoeff n i j
  let g : M → ℝ := invariantGradientNorm I u
  let h : M → ℝ := fun p ↦ u.hessian p (chartFrameFib I (A.centres n) p (b i))
    (chartFrameFib I (A.centres n) p (b j))
  have hr : MemLp r 2 ν2 := rawSecondCoeff_memLp_on_compact I μ b F hrho hpos hu hLevi
    n i j hS hSA
  have hg1 : MemLp g 2 ν1 := hu.gradient_mem.restrict S
  have hg2 : MemLp g 2 ν2 := hg1.of_measure_le_smul ENNReal.ofReal_ne_top hmeasure
  have hmajor : MemLp ((fun p ↦ |r p|) + D0 • g) 2 ν2 := hr.norm.add (hg2.const_smul D0)
  have hnorm : eLpNorm h 2 ν2 ≤ eLpNorm ((fun p ↦ |r p|) + D0 • g) 2 ν2 := by
    apply eLpNorm_mono_ae (hessianFrame_memLp_on_compact I μ b hu n i j hS hSA).aestronglyMeasurable
    filter_upwards [hpoint u hu hLevi] with p hp
    have hg0 : 0 ≤ g p := invariantGradientNorm_nonneg I u p
    change ‖h p‖ ≤ ‖|r p| + D0 * g p‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hD0 hg0))]
    exact hp
  have hreal := ENNReal.toReal_mono hmajor.eLpNorm_ne_top hnorm
  have htri := weakLpTerm_add_le hr.norm (hg2.const_smul D0)
  have htri' : weakLpTerm ((fun p ↦ |r p|) + D0 • g) ν2 ≤
      weakLpTerm r ν2 + D0 * weakLpTerm g ν2 := by
    apply htri.trans_eq
    rw [weakLpTerm_smul, abs_of_nonneg hD0]
    congr 1
    unfold weakLpTerm
    rw [eLpNorm_norm r hr.aestronglyMeasurable]
  have hgWeight : weakLpTerm g ν2 ≤ W * weakLpTerm g ν1 := by
    have hscaled := hg1.smul_measure (c := ENNReal.ofReal Cw) ENNReal.ofReal_ne_top
    have hm := ENNReal.toReal_mono hscaled.eLpNorm_ne_top
      (eLpNorm_mono_measure g hmeasure (p := 2))
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hg1.aestronglyMeasurable,
      smul_eq_mul, ENNReal.toReal_mul] at hm
    exact hm
  change weakLpTerm h ν2 ≤ weakLpTerm r ν2 + D0 * W * weakLpTerm g ν1
  apply hreal.trans
  apply htri'.trans
  calc
    weakLpTerm r ν2 + D0 * weakLpTerm g ν2 ≤
        weakLpTerm r ν2 + D0 * (W * weakLpTerm g ν1) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hgWeight hD0)
    _ = weakLpTerm r ν2 + D0 * W * weakLpTerm g ν1 := by ring

/-- A compact second-coefficient L² bound in terms of both global intrinsic
slots. All constants come from the frame, induced connection and weight bounds. -/
theorem exists_rawSecondCoeff_L2_bound_on_compact
    (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I μ b rho δ hE A u →
      HasLeviHessian I b F (MS.mu2 I μ b rho δ) A u →
      weakLpTerm (u.rawSecondCoeff n i j) ((MS.mu2 I μ b rho δ).restrict S) ≤
        C * weakLpTerm (invariantHessianNorm I hE u) (MS.mu2 I μ b rho δ) +
        D * weakLpTerm (invariantGradientNorm I u) (MS.mu1 I μ b rho δ) := by
  obtain ⟨C, D, hC, hD, hbound⟩ :=
    exists_rawSecondCoeff_bound_on_compact I μ b F rho δ hE hrho.measurable hpos A n i j hS hSA
  obtain ⟨Cw, _, hmeasure⟩ := exists_mu2_restrict_le_smul_mu1 I μ b δ hrho hpos hS
  let W : ℝ := (ENNReal.ofReal Cw ^ (1 / (2 : ℝ≥0∞)).toReal).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  refine ⟨C, D * W, hC, mul_nonneg hD hW, fun u hu hLevi ↦ ?_⟩
  have hg := (hu.gradient_mem.restrict S).of_measure_le_smul ENNReal.ofReal_ne_top hmeasure
  have hH := hu.hessian_mem.restrict S
  have hcompare : eLpNorm (u.rawSecondCoeff n i j) 2 ((MS.mu2 I μ b rho δ).restrict S) ≤
      eLpNorm (C • invariantHessianNorm I hE u + D • invariantGradientNorm I u) 2
        ((MS.mu2 I μ b rho δ).restrict S) := by
    apply eLpNorm_mono_ae_real
      (rawSecondCoeff_memLp_on_compact I μ b F hrho hpos hu hLevi n i j hS hSA).aestronglyMeasurable
    simpa only [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hbound u hu hLevi
  have hfinite := (hH.const_smul C).add (hg.const_smul D)
  have hreal := ENNReal.toReal_mono hfinite.eLpNorm_ne_top hcompare
  change weakLpTerm _ _ ≤ weakLpTerm _ _ at hreal
  have htriangle := weakLpTerm_add_le (hH.const_smul C) (hg.const_smul D)
  rw [weakLpTerm_smul, weakLpTerm_smul, abs_of_nonneg hC, abs_of_nonneg hD] at htriangle
  have hgWeight : weakLpTerm (invariantGradientNorm I u) ((MS.mu2 I μ b rho δ).restrict S) ≤
      W * weakLpTerm (invariantGradientNorm I u) ((MS.mu1 I μ b rho δ).restrict S) := by
    have hscaled := (hu.gradient_mem.restrict S).smul_measure
      (c := ENNReal.ofReal Cw) ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_mono hscaled.eLpNorm_ne_top
      (eLpNorm_mono_measure (invariantGradientNorm I u) hmeasure (p := 2))
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _
      (hu.gradient_mem.restrict S).aestronglyMeasurable, smul_eq_mul, ENNReal.toReal_mul] at h
    exact h
  have hgGlobal : weakLpTerm (invariantGradientNorm I u) ((MS.mu1 I μ b rho δ).restrict S) ≤
      weakLpTerm (invariantGradientNorm I u) (MS.mu1 I μ b rho δ) :=
    ENNReal.toReal_mono hu.gradient_mem.eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  have hHGlobal : weakLpTerm (invariantHessianNorm I hE u) ((MS.mu2 I μ b rho δ).restrict S) ≤
      weakLpTerm (invariantHessianNorm I hE u) (MS.mu2 I μ b rho δ) :=
    ENNReal.toReal_mono hu.hessian_mem.eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  apply (hreal.trans htriangle).trans
  apply add_le_add (mul_le_mul_of_nonneg_left hHGlobal hC)
  calc
    _ ≤ D * (W * weakLpTerm (invariantGradientNorm I u) (MS.mu1 I μ b rho δ)) :=
      mul_le_mul_of_nonneg_left
        (hgWeight.trans (mul_le_mul_of_nonneg_left hgGlobal hW)) hD
    _ = _ := by ring

/-- The actual second coefficient, as a linear map into local weighted L². -/
def rawSecondCoeffToL2Linear
    (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    CompatibleWeakW22 I b F A μ rho δ hE →ₗ[ℝ] Lp ℝ 2 ((MS.mu2 I μ b rho δ).restrict S) where
  toFun u := (rawSecondCoeff_memLp_on_compact I μ b F hrho hpos
    (InvariantWeakW22T.data I μ b u.1) u.2 n i j hS hSA).toLp _
  map_add' u v := by
    exact MemLp.toLp_add
      (rawSecondCoeff_memLp_on_compact I μ b F hrho hpos
        (InvariantWeakW22T.data I μ b u.1) u.2 n i j hS hSA)
      (rawSecondCoeff_memLp_on_compact I μ b F hrho hpos
        (InvariantWeakW22T.data I μ b v.1) v.2 n i j hS hSA)
  map_smul' c u := by
    exact MemLp.toLp_const_smul c
      (rawSecondCoeff_memLp_on_compact I μ b F hrho hpos
        (InvariantWeakW22T.data I μ b u.1) u.2 n i j hS hSA)

theorem exists_bound_rawSecondCoeffToL2Linear
    (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : CompatibleWeakW22 I b F A μ rho δ hE,
      ‖rawSecondCoeffToL2Linear I μ b F rho δ hE hrho hpos A n i j hS hSA u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, D, hC, hD, hbound⟩ :=
    exists_rawSecondCoeff_L2_bound_on_compact I μ b F rho δ hE hrho hpos A n i j hS hSA
  refine ⟨C + D, add_nonneg hC hD, fun u ↦ ?_⟩
  have h := hbound (InvariantWeakW22T.raw I μ b u.1) (InvariantWeakW22T.data I μ b u.1) u.2
  change ‖(rawSecondCoeff_memLp_on_compact I μ b F hrho hpos
    (InvariantWeakW22T.data I μ b u.1) u.2 n i j hS hSA).toLp _‖ ≤ (C + D) * ‖u.1‖
  rw [Lp.norm_toLp]
  apply h.trans
  have hG : weakLpTerm (invariantGradientNorm I (InvariantWeakW22T.raw I μ b u.1))
      (MS.mu1 I μ b rho δ) ≤ ‖u.1‖ := by
    rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
    exact (le_add_of_nonneg_left (weakLpTerm_nonneg _ _)).trans
      (le_add_of_nonneg_right (weakLpTerm_nonneg _ _))
  have hH : weakLpTerm (invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u.1))
      (MS.mu2 I μ b rho δ) ≤ ‖u.1‖ := by
    rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
    exact le_add_of_nonneg_left (add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _))
  exact (add_le_add (mul_le_mul_of_nonneg_left hH hC)
    (mul_le_mul_of_nonneg_left hG hD)).trans_eq (add_mul _ _ _).symm

/-- The second-coefficient reader is bounded by proved geometric estimates. -/
def rawSecondCoeffToL2
    (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    CompatibleWeakW22 I b F A μ rho δ hE →L[ℝ] Lp ℝ 2 ((MS.mu2 I μ b rho δ).restrict S) :=
  (rawSecondCoeffToL2Linear I μ b F rho δ hE hrho hpos A n i j hS hSA).mkContinuous
    (exists_bound_rawSecondCoeffToL2Linear I μ b F rho δ hE hrho hpos A n i j hS hSA).choose
    (exists_bound_rawSecondCoeffToL2Linear I μ b F rho δ hE hrho hpos A n i j hS hSA).choose_spec.2

/-- The Lp representative of the bounded reader is the stored coefficient
almost everywhere on the compact patch. -/
theorem rawSecondCoeffToL2_coe_ae
    (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n)
    (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    (rawSecondCoeffToL2 I μ b F rho δ hE hrho hpos A n i j hS hSA u : M → ℝ)
      =ᵐ[(MS.mu2 I μ b rho δ).restrict S] (InvariantWeakW22T.raw I μ b u.1).rawSecondCoeff n i j :=
  (rawSecondCoeff_memLp_on_compact I μ b F hrho hpos
    (InvariantWeakW22T.data I μ b u.1) u.2 n i j hS hSA).coeFn_toLp

/-- Every compatible global graph Cauchy sequence has actual local weighted
L² limits of its second coefficients, without a candidate-limit hypothesis. -/
theorem exists_rawSecondCoeff_limit_of_cauchy
    (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n)
    {u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE} (hu : CauchySeq u) :
    ∃ g : Lp ℝ 2 ((MS.mu2 I μ b rho δ).restrict S),
      Tendsto (fun k ↦ rawSecondCoeffToL2 I μ b F rho δ hE hrho hpos A n i j hS hSA (u k))
        atTop (𝓝 g) := by
  apply cauchySeq_tendsto_of_complete
  exact (rawSecondCoeffToL2 I μ b F rho δ hE hrho hpos A n i j hS hSA).uniformContinuous.comp_cauchySeq hu

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.chartFrame_christoffel_eq_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartFrame_christoffel_eq_cov

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.continuousOn_chartFrame_christoffel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_chartFrame_christoffel

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.continuousOn_norm_inducedLeviCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_norm_inducedLeviCorrection

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.exists_bound_norm_inducedLeviCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_norm_inducedLeviCorrection

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.continuousOn_inducedLeviChristoffel_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_inducedLeviChristoffel_apply

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.rawSecondCoeff_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawSecondCoeff_aestronglyMeasurable

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.exists_mu2_restrict_le_smul_mu1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_mu2_restrict_le_smul_mu1

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.exists_rawSecondCoeff_bound_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_rawSecondCoeff_bound_on_compact

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.rawSecondCoeff_memLp_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawSecondCoeff_memLp_on_compact

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.hessianFrame_memLp_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hessianFrame_memLp_on_compact

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.exists_hessianFrame_L2_bound_by_rawSecond_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_hessianFrame_L2_bound_by_rawSecond_on_compact

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.exists_hessianFrame_bound_by_rawSecond_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_hessianFrame_bound_by_rawSecond_on_compact

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.exists_rawSecondCoeff_L2_bound_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_rawSecondCoeff_L2_bound_on_compact

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.rawSecondCoeffToL2Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawSecondCoeffToL2Linear

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.exists_bound_rawSecondCoeffToL2Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_rawSecondCoeffToL2Linear

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.rawSecondCoeffToL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawSecondCoeffToL2

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.rawSecondCoeffToL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawSecondCoeffToL2_coe_ae

/-- info: 'SteklovLean.InducedLeviCoefficientBounds.exists_rawSecondCoeff_limit_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_rawSecondCoeff_limit_of_cauchy

end SteklovLean.InducedLeviCoefficientBounds
