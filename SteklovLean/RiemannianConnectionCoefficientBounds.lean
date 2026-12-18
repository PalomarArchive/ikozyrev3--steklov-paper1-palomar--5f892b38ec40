module

public import SteklovLean.RiemannianCompatibleWeakW22
public import SteklovLean.InducedLeviCoefficientBounds

@[expose] public section

/-!
# Compact coefficient bounds for the intrinsic Levi--Civita connection

This is the immersion-free counterpart of the compact estimates in
`InducedLeviCoefficientBounds`.  It compares one physical Hessian frame
reading with the raw ordered second coefficient and the intrinsic gradient.
-/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace

namespace SteklovLean.RiemannianConnectionCoefficientBounds

open GenuineWeakW22 InvariantWeakW22 ConnectionCompatibleWeakW22
open InvariantWeakCoefficientBounds WeakCotangentTransition WeakCotangentGluing

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The tangent-vector Christoffel correction has continuous norm on the
full chart source. -/
theorem continuousOn_norm_correction (centre : M) (i j : Fin 2) :
    ContinuousOn (fun p ↦ ‖chartFrameFib I centre p
      (RiemannianChartHessian.coefficients I centre p (b i) (b j))‖)
      (chartAt H centre).source := by
  have hfield : ContinuousOn (fun p ↦
      (⟨p, chartFrameFib I centre p
        (RiemannianChartHessian.coefficients I centre p (b i) (b j))⟩ :
          TangentBundle I M)) (chartAt H centre).source :=
    InducedLeviCoefficientBounds.continuousOn_chartFrame_christoffel I
      (RiemannianLeviCivita.connection (M := M) I)
      (RiemannianLeviCivita.connection_contMDiff_zero (M := M) I)
      b centre i j
  have hinner := hfield.inner_bundle hfield
  apply (Real.continuous_sqrt.comp_continuousOn hinner).congr
  intro p _
  dsimp only [Function.comp_def]
  rw (transparency := .default) [real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- The intrinsic Christoffel correction is uniformly bounded on every
compact subset of a chart source. -/
theorem exists_bound_norm_correction (centre : M) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSsource : S ⊆ (chartAt H centre).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S,
      ‖chartFrameFib I centre p
        (RiemannianChartHessian.coefficients I centre p (b i) (b j))‖ ≤ C := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, le_rfl, fun p hp ↦ absurd hp (notMem_empty p)⟩
  obtain ⟨p, hp, hmax⟩ := hS.exists_isMaxOn hSne
    ((continuousOn_norm_correction I b centre i j).mono hSsource)
  exact ⟨_, norm_nonneg _, fun q hq ↦ hmax hq⟩

omit [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)] in
/-- Reading the generic corrected Hessian on two chart basis vectors recovers
the corresponding corrected scalar coefficient. -/
theorem localCorrectedHessian_apply_chartFrame
    (Gamma : Coefficients (E := E) (M := M)) (centre p : M)
    (hp : p ∈ (extChartAt I centre).source)
    (g : Fin 2 → M → ℝ) (h : Fin 2 → Fin 2 → M → ℝ) (i j : Fin 2) :
    localCorrectedHessian I b Gamma centre g h p
        (chartFrameFib I centre p (b i)) (chartFrameFib I centre p (b j)) =
      h i j p - basisCovector b (fun a ↦ g a p)
        (Gamma centre p (b i) (b j)) := by
  have hpChart : p ∈ (chartAt H centre).source := by
    simpa only [extChartAt_source] using hp
  unfold localCorrectedHessian
  rw [← ChartDeriv.frame_eq_chartFrame I b i hpChart,
    ← ChartDeriv.frame_eq_chartFrame I b j hpChart,
    IntrinsicChartNorm.localCovariant2Field_frame_reading I b hp]
  rfl

/-- Compatibility reconstructs the raw ordered second coefficient from the
physical Hessian and the Christoffel correction. -/
theorem rawSecondCoeff_eq_ae_hessian_reading
    (Gamma : Coefficients (E := E) (M := M))
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A} (nu : Measure M)
    (hu : HasConnectionHessian I b Gamma nu A u) (n : ℕ) (i j : Fin 2) :
    ∀ᵐ p ∂nu.restrict (A.patch n), u.rawSecondCoeff n i j p =
      u.hessian p (chartFrameFib I (A.centres n) p (b i))
        (chartFrameFib I (A.centres n) p (b j)) +
      basisCovector b (fun a ↦ u.gradientCoeff n a p)
        (Gamma (A.centres n) p (b i) (b j)) := by
  filter_upwards [hu n, ae_restrict_mem (A.patch_measurable n)] with p hp hpatch
  rw [hp, localCorrectedHessian_apply_chartFrame I b Gamma _ _
    (A.patch_subset_source n hpatch)]
  ring

/-- Raw second coefficients are measurable for the actual intrinsic
Levi--Civita coefficients. -/
theorem rawSecondCoeff_aestronglyMeasurable
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I mu b rho delta hE A u)
    (hconn : HasConnectionHessian I b (RiemannianChartHessian.coefficients I)
      (MS.mu2 I mu b rho delta) A u) (n : ℕ) (i j : Fin 2) :
    AEStronglyMeasurable (u.rawSecondCoeff n i j)
      ((MS.mu2 I mu b rho delta).restrict (A.patch n)) := by
  have hpatch : A.patch n ⊆ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using A.patch_subset_source n
  have hGamma (k : Fin 2) : AEStronglyMeasurable
      (fun p ↦ b.coord k
        (RiemannianChartHessian.coefficients I (A.centres n) p (b i) (b j)))
      ((MS.mu2 I mu b rho delta).restrict (A.patch n)) := by
    apply ContinuousOn.aestronglyMeasurable (s := A.patch n) _ (A.patch_measurable n)
    exact ((b.coord k).toContinuousLinearMap.continuous.comp_continuousOn
      (RiemannianChartHessian.continuousOn_coefficients_apply I b
        (A.centres n) i j)).mono hpatch
  have hg (k : Fin 2) : AEStronglyMeasurable (u.gradientCoeff n k)
      ((MS.mu2 I mu b rho delta).restrict (A.patch n)) :=
    (hu.gradient_coeff_measurable n k).mono_ac
      ((weighted_slots_absolutelyContinuous I mu b hrho hpos
        (2 * delta + 4) (2 * delta + 2)).restrict _)
  have hmeas : AEStronglyMeasurable (fun p ↦ u.hessianCoeff n i j p +
      ∑ k : Fin 2, u.gradientCoeff n k p * b.coord k
        (RiemannianChartHessian.coefficients I (A.centres n) p (b i) (b j)))
      ((MS.mu2 I mu b rho delta).restrict (A.patch n)) :=
    (hu.hessian_coeff_measurable n i j).add
      (Finset.aestronglyMeasurable_fun_sum _ (fun k _ ↦ (hg k).mul (hGamma k)))
  apply hmeas.congr
  filter_upwards [rawSecondCoeff_eq_ae_hessian_reading I b
      (RiemannianChartHessian.coefficients I) _ hconn n i j,
    hu.hessian_chart_reading n, ae_restrict_mem (A.patch_measurable n)] with p hp hH hpA
  have hsource := A.patch_subset_source n hpA
  rw [hp, hH, chartFrameFib_basis_eq_frame I b _ _ hsource i,
    chartFrameFib_basis_eq_frame I b _ _ hsource j,
    IntrinsicChartNorm.localCovariant2Field_frame_reading I b hsource]
  rfl

/-- On a compact chart piece, a physical Hessian frame component is bounded
by its raw ordered second coefficient and a uniform multiple of `|df|`. -/
theorem exists_hessianFrame_bound_by_rawSecond_on_compact
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I mu b rho delta hE A u →
      HasConnectionHessian I b (RiemannianChartHessian.coefficients I)
        (MS.mu2 I mu b rho delta) A u →
      ∀ᵐ p ∂(MS.mu2 I mu b rho delta).restrict S,
        |u.hessian p (chartFrameFib I (A.centres n) p (b i))
            (chartFrameFib I (A.centres n) p (b j))| ≤
          |u.rawSecondCoeff n i j p| + D * invariantGradientNorm I u p := by
  have hSsource : S ⊆ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using hSA.trans (A.patch_subset_source n)
  obtain ⟨D, hD, hbD⟩ := exists_bound_norm_correction I b
    (A.centres n) i j hS hSsource
  refine ⟨D, hD, fun u hu hconn ↦ ?_⟩
  have hraw := ae_restrict_of_ae_restrict_of_subset hSA
    (rawSecondCoeff_eq_ae_hessian_reading I b
      (RiemannianChartHessian.coefficients I) _ hconn n i j)
  have hgradPatch : ∀ᵐ p ∂(MS.mu2 I mu b rho delta).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p :=
    ((weighted_slots_absolutelyContinuous I mu b hrho hpos
      (2 * delta + 4) (2 * delta + 2)).restrict (A.patch n)).ae_le
        (hu.gradient_chart_reading n)
  have hgrad := ae_restrict_of_ae_restrict_of_subset hSA hgradPatch
  filter_upwards [hraw, hgrad, ae_restrict_mem hS.measurableSet] with p hp hg hpS
  have hsource := A.patch_subset_source n (hSA hpS)
  let Gamma := RiemannianChartHessian.coefficients I (A.centres n) p (b i) (b j)
  have hGamma : basisCovector b (fun a ↦ u.gradientCoeff n a p) Gamma =
      u.gradient p (chartFrameFib I (A.centres n) p Gamma) := by
    rw [hg, localCotangentField, chartCovector_chartFrameFib I hsource]
  have hgBound : |u.gradient p (chartFrameFib I (A.centres n) p Gamma)| ≤
      invariantGradientNorm I u p * ‖chartFrameFib I (A.centres n) p Gamma‖ := by
    rw [← Real.norm_eq_abs]
    exact (u.gradient p).le_opNorm _
  have hGammaBound : ‖chartFrameFib I (A.centres n) p Gamma‖ ≤ D := hbD p hpS
  calc
    |u.hessian p (chartFrameFib I (A.centres n) p (b i))
        (chartFrameFib I (A.centres n) p (b j))| =
        |u.rawSecondCoeff n i j p -
          u.gradient p (chartFrameFib I (A.centres n) p Gamma)| := by
      congr 1
      rw [hp, hGamma]
      ring
    _ ≤ |u.rawSecondCoeff n i j p| +
        |u.gradient p (chartFrameFib I (A.centres n) p Gamma)| := abs_sub _ _
    _ ≤ |u.rawSecondCoeff n i j p| +
        invariantGradientNorm I u p * ‖chartFrameFib I (A.centres n) p Gamma‖ :=
      add_le_add le_rfl hgBound
    _ ≤ |u.rawSecondCoeff n i j p| + invariantGradientNorm I u p * D :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hGammaBound
        (invariantGradientNorm_nonneg I u p))
    _ = |u.rawSecondCoeff n i j p| + D * invariantGradientNorm I u p := by ring

/-- On a compact chart piece, the raw ordered second coefficient is bounded
by the corresponding physical Hessian frame component and a uniform multiple
of `|df|`. -/
theorem exists_rawSecondCoeff_bound_by_hessianFrame_on_compact
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I mu b rho delta hE A u →
      HasConnectionHessian I b (RiemannianChartHessian.coefficients I)
        (MS.mu2 I mu b rho delta) A u →
      ∀ᵐ p ∂(MS.mu2 I mu b rho delta).restrict S,
        |u.rawSecondCoeff n i j p| ≤
          |u.hessian p (chartFrameFib I (A.centres n) p (b i))
            (chartFrameFib I (A.centres n) p (b j))| +
          D * invariantGradientNorm I u p := by
  have hSsource : S ⊆ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using hSA.trans (A.patch_subset_source n)
  obtain ⟨D, hD, hbD⟩ := exists_bound_norm_correction I b
    (A.centres n) i j hS hSsource
  refine ⟨D, hD, fun u hu hconn ↦ ?_⟩
  have hraw := ae_restrict_of_ae_restrict_of_subset hSA
    (rawSecondCoeff_eq_ae_hessian_reading I b
      (RiemannianChartHessian.coefficients I) _ hconn n i j)
  have hgradPatch : ∀ᵐ p ∂(MS.mu2 I mu b rho delta).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p :=
    ((weighted_slots_absolutelyContinuous I mu b hrho hpos
      (2 * delta + 4) (2 * delta + 2)).restrict (A.patch n)).ae_le
        (hu.gradient_chart_reading n)
  have hgrad := ae_restrict_of_ae_restrict_of_subset hSA hgradPatch
  filter_upwards [hraw, hgrad, ae_restrict_mem hS.measurableSet] with p hp hg hpS
  have hsource := A.patch_subset_source n (hSA hpS)
  let Gamma := RiemannianChartHessian.coefficients I (A.centres n) p (b i) (b j)
  have hGamma : basisCovector b (fun a ↦ u.gradientCoeff n a p) Gamma =
      u.gradient p (chartFrameFib I (A.centres n) p Gamma) := by
    rw [hg, localCotangentField, chartCovector_chartFrameFib I hsource]
  have hgBound : |u.gradient p (chartFrameFib I (A.centres n) p Gamma)| ≤
      invariantGradientNorm I u p * ‖chartFrameFib I (A.centres n) p Gamma‖ := by
    rw [← Real.norm_eq_abs]
    exact (u.gradient p).le_opNorm _
  have hGammaBound : ‖chartFrameFib I (A.centres n) p Gamma‖ ≤ D := hbD p hpS
  calc
    |u.rawSecondCoeff n i j p| =
        |u.hessian p (chartFrameFib I (A.centres n) p (b i))
          (chartFrameFib I (A.centres n) p (b j)) +
          u.gradient p (chartFrameFib I (A.centres n) p Gamma)| := by
      congr 1
      rw [hp, hGamma]
    _ ≤ |u.hessian p (chartFrameFib I (A.centres n) p (b i))
          (chartFrameFib I (A.centres n) p (b j))| +
        |u.gradient p (chartFrameFib I (A.centres n) p Gamma)| := abs_add_le _ _
    _ ≤ |u.hessian p (chartFrameFib I (A.centres n) p (b i))
          (chartFrameFib I (A.centres n) p (b j))| +
        invariantGradientNorm I u p * ‖chartFrameFib I (A.centres n) p Gamma‖ :=
      add_le_add le_rfl hgBound
    _ ≤ |u.hessian p (chartFrameFib I (A.centres n) p (b i))
          (chartFrameFib I (A.centres n) p (b j))| +
        invariantGradientNorm I u p * D :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hGammaBound
        (invariantGradientNorm_nonneg I u p))
    _ = |u.hessian p (chartFrameFib I (A.centres n) p (b i))
          (chartFrameFib I (A.centres n) p (b j))| +
        D * invariantGradientNorm I u p := by ring

/-- The raw ordered second coefficient is locally `L²` on compact subsets of
an atlas patch. -/
theorem rawSecondCoeff_memLp_on_compact
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {A : WeakW22Atlas (M := M) I} {u : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I mu b rho delta hE A u)
    (hconn : HasConnectionHessian I b (RiemannianChartHessian.coefficients I)
      (MS.mu2 I mu b rho delta) A u)
    (n : ℕ) (i j : Fin 2) {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    MemLp (u.rawSecondCoeff n i j) 2 ((MS.mu2 I mu b rho delta).restrict S) := by
  obtain ⟨D, hD, hpoint⟩ := exists_rawSecondCoeff_bound_by_hessianFrame_on_compact
    I mu b rho delta hE hrho.measurable hpos A n i j hS hSA
  obtain ⟨Cw, _, hmeasure⟩ :=
    InducedLeviCoefficientBounds.exists_mu2_restrict_le_smul_mu1
      I mu b delta hrho hpos hS
  have hg := (hu.gradient_mem.restrict S).of_measure_le_smul ENNReal.ofReal_ne_top hmeasure
  have hh := InducedLeviCoefficientBounds.hessianFrame_memLp_on_compact
    I mu b hu n i j hS hSA
  have hmajor := hh.norm.add (hg.const_mul D)
  apply hmajor.mono'
    ((rawSecondCoeff_aestronglyMeasurable I mu b hrho.measurable hpos hu hconn n i j).mono_measure
      (Measure.restrict_mono hSA le_rfl))
  filter_upwards [hpoint u hu hconn] with p hp
  rw [Real.norm_eq_abs]
  simpa only [Pi.add_apply, Real.norm_eq_abs] using hp

/-- The compact physical `L²` norm of one intrinsic Hessian frame reading is
controlled by the matching raw second coefficient and the physical gradient
slot.  The comparison between the two weighted measures is absorbed in the
constant. -/
theorem exists_hessianFrame_L2_bound_by_rawSecond_on_compact
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I mu b rho delta hE A u →
      HasConnectionHessian I b (RiemannianChartHessian.coefficients I)
        (MS.mu2 I mu b rho delta) A u →
      weakLpTerm
          (fun p ↦ u.hessian p (chartFrameFib I (A.centres n) p (b i))
            (chartFrameFib I (A.centres n) p (b j)))
          ((MS.mu2 I mu b rho delta).restrict S) ≤
        weakLpTerm (u.rawSecondCoeff n i j)
            ((MS.mu2 I mu b rho delta).restrict S) +
          D * weakLpTerm (invariantGradientNorm I u)
            ((MS.mu1 I mu b rho delta).restrict S) := by
  obtain ⟨D0, hD0, hpoint⟩ :=
    exists_hessianFrame_bound_by_rawSecond_on_compact I mu b rho delta hE
      hrho.measurable hpos A n i j hS hSA
  obtain ⟨Cw, _, hmeasure⟩ :=
    InducedLeviCoefficientBounds.exists_mu2_restrict_le_smul_mu1
      I mu b delta hrho hpos hS
  let W : ℝ := (ENNReal.ofReal Cw ^ (1 / (2 : ℝ≥0∞)).toReal).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  refine ⟨D0 * W, mul_nonneg hD0 hW, fun u hu hconn ↦ ?_⟩
  let nu2 := (MS.mu2 I mu b rho delta).restrict S
  let nu1 := (MS.mu1 I mu b rho delta).restrict S
  let r : M → ℝ := u.rawSecondCoeff n i j
  let g : M → ℝ := invariantGradientNorm I u
  let h : M → ℝ := fun p ↦ u.hessian p
    (chartFrameFib I (A.centres n) p (b i))
    (chartFrameFib I (A.centres n) p (b j))
  have hr : MemLp r 2 nu2 := rawSecondCoeff_memLp_on_compact
    I mu b hrho hpos hu hconn n i j hS hSA
  have hg1 : MemLp g 2 nu1 := hu.gradient_mem.restrict S
  have hg2 : MemLp g 2 nu2 :=
    hg1.of_measure_le_smul ENNReal.ofReal_ne_top hmeasure
  have hmajor : MemLp ((fun p ↦ |r p|) + D0 • g) 2 nu2 :=
    hr.norm.add (hg2.const_smul D0)
  have hnorm : eLpNorm h 2 nu2 ≤
      eLpNorm ((fun p ↦ |r p|) + D0 • g) 2 nu2 := by
    apply eLpNorm_mono_ae
      (InducedLeviCoefficientBounds.hessianFrame_memLp_on_compact I mu b hu n i j hS hSA).aestronglyMeasurable
    filter_upwards [hpoint u hu hconn] with p hp
    have hg0 : 0 ≤ g p := invariantGradientNorm_nonneg I u p
    change ‖h p‖ ≤ ‖|r p| + D0 * g p‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hD0 hg0))]
    exact hp
  have hreal := ENNReal.toReal_mono hmajor.eLpNorm_ne_top hnorm
  have htri := weakLpTerm_add_le hr.norm (hg2.const_smul D0)
  have htri' : weakLpTerm ((fun p ↦ |r p|) + D0 • g) nu2 ≤
      weakLpTerm r nu2 + D0 * weakLpTerm g nu2 := by
    apply htri.trans_eq
    rw [weakLpTerm_smul, abs_of_nonneg hD0]
    congr 1
    unfold weakLpTerm
    rw [eLpNorm_norm r hr.aestronglyMeasurable]
  have hgWeight : weakLpTerm g nu2 ≤ W * weakLpTerm g nu1 := by
    have hscaled := hg1.smul_measure (c := ENNReal.ofReal Cw) ENNReal.ofReal_ne_top
    have hm := ENNReal.toReal_mono hscaled.eLpNorm_ne_top
      (eLpNorm_mono_measure g hmeasure (p := 2))
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hg1.aestronglyMeasurable,
      smul_eq_mul, ENNReal.toReal_mul] at hm
    exact hm
  change weakLpTerm h nu2 ≤ weakLpTerm r nu2 + D0 * W * weakLpTerm g nu1
  apply hreal.trans
  apply htri'.trans
  calc
    weakLpTerm r nu2 + D0 * weakLpTerm g nu2 ≤
        weakLpTerm r nu2 + D0 * (W * weakLpTerm g nu1) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hgWeight hD0)
    _ = weakLpTerm r nu2 + D0 * W * weakLpTerm g nu1 := by ring

/-- The two intrinsic slots control raw second coefficients uniformly on a
fixed compact patch. -/
theorem exists_rawSecondCoeff_bound_on_compact
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I mu b rho delta hE A u →
      HasConnectionHessian I b (RiemannianChartHessian.coefficients I)
        (MS.mu2 I mu b rho delta) A u →
      ∀ᵐ p ∂(MS.mu2 I mu b rho delta).restrict S,
        |u.rawSecondCoeff n i j p| ≤
          C * invariantHessianNorm I hE u p +
          D * invariantGradientNorm I u p := by
  have hSsource : S ⊆ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using hSA.trans (A.patch_subset_source n)
  obtain ⟨Ci, hCi, hbi⟩ := ClosableManifold.exists_bound_norm_frame
    I (A.centres n) b i hS hSsource
  obtain ⟨Cj, hCj, hbj⟩ := ClosableManifold.exists_bound_norm_frame
    I (A.centres n) b j hS hSsource
  obtain ⟨D, hD, hbD⟩ := exists_bound_norm_correction
    I b (A.centres n) i j hS hSsource
  refine ⟨Ci * Cj, D, mul_nonneg hCi hCj, hD, fun u hu hconn ↦ ?_⟩
  have hbound := ae_restrict_of_ae_restrict_of_subset hSA
    (rawSecondCoeff_eq_ae_hessian_reading I b
      (RiemannianChartHessian.coefficients I) _ hconn n i j)
  have hgradPatch : ∀ᵐ p ∂(MS.mu2 I mu b rho delta).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n)
        (u.gradientCoeff n) p :=
    ((weighted_slots_absolutelyContinuous I mu b hrho hpos
      (2 * delta + 4) (2 * delta + 2)).restrict (A.patch n)).ae_le
        (hu.gradient_chart_reading n)
  have hgrad := ae_restrict_of_ae_restrict_of_subset hSA hgradPatch
  filter_upwards [hbound, hgrad, ae_restrict_mem hS.measurableSet]
      with p hp hg hpS
  have hsource := A.patch_subset_source n (hSA hpS)
  let Gamma := RiemannianChartHessian.coefficients I
    (A.centres n) p (b i) (b j)
  have hGamma : basisCovector b (fun a ↦ u.gradientCoeff n a p) Gamma =
      u.gradient p (chartFrameFib I (A.centres n) p Gamma) := by
    rw [hg, localCotangentField, chartCovector_chartFrameFib I hsource]
  have hi : ‖chartFrameFib I (A.centres n) p (b i)‖ ≤ Ci := by
    rw [chartFrameFib_basis_eq_frame I b _ _ hsource i]
    exact hbi p hpS
  have hj : ‖chartFrameFib I (A.centres n) p (b j)‖ ≤ Cj := by
    rw [chartFrameFib_basis_eq_frame I b _ _ hsource j]
    exact hbj p hpS
  have hH := InvariantWeakCoefficientBounds.abs_hessian_apply_le
    I hE u p (chartFrameFib I (A.centres n) p (b i))
      (chartFrameFib I (A.centres n) p (b j))
  have hG : |u.gradient p (chartFrameFib I (A.centres n) p Gamma)| ≤
      invariantGradientNorm I u p *
        ‖chartFrameFib I (A.centres n) p Gamma‖ := by
    rw [← Real.norm_eq_abs]
    exact (u.gradient p).le_opNorm _
  rw [hp, hGamma]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply hH.trans
    calc
      _ ≤ invariantHessianNorm I hE u p * Ci * Cj :=
        mul_le_mul (mul_le_mul_of_nonneg_left hi
          (invariantHessianNorm_nonneg I hE u p)) hj
          (norm_nonneg _) (mul_nonneg
            (invariantHessianNorm_nonneg I hE u p) hCi)
      _ = Ci * Cj * invariantHessianNorm I hE u p := by ring
  · apply hG.trans
    exact (mul_le_mul_of_nonneg_left (hbD p hpS)
      (invariantGradientNorm_nonneg I u p)).trans_eq (mul_comm _ _)

/-- A compact intrinsic raw-second-coordinate reading is controlled by the
global Hessian and gradient slots. -/
theorem exists_rawSecondCoeff_L2_bound_on_compact
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I mu b rho delta hE A u →
      HasConnectionHessian I b (RiemannianChartHessian.coefficients I)
        (MS.mu2 I mu b rho delta) A u →
      weakLpTerm (u.rawSecondCoeff n i j)
          ((MS.mu2 I mu b rho delta).restrict S) ≤
        C * weakLpTerm (invariantHessianNorm I hE u) (MS.mu2 I mu b rho delta) +
        D * weakLpTerm (invariantGradientNorm I u) (MS.mu1 I mu b rho delta) := by
  obtain ⟨C, D, hC, hD, hbound⟩ := exists_rawSecondCoeff_bound_on_compact
    I mu b rho delta hE hrho.measurable hpos A n i j hS hSA
  obtain ⟨Cw, _, hmeasure⟩ :=
    InducedLeviCoefficientBounds.exists_mu2_restrict_le_smul_mu1
      I mu b delta hrho hpos hS
  let W : ℝ := (ENNReal.ofReal Cw ^ (1 / (2 : ℝ≥0∞)).toReal).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  refine ⟨C, D * W, hC, mul_nonneg hD hW, fun u hu hconn ↦ ?_⟩
  have hg := (hu.gradient_mem.restrict S).of_measure_le_smul
    ENNReal.ofReal_ne_top hmeasure
  have hH := hu.hessian_mem.restrict S
  have hcompare : eLpNorm (u.rawSecondCoeff n i j) 2
      ((MS.mu2 I mu b rho delta).restrict S) ≤
      eLpNorm (C • invariantHessianNorm I hE u +
        D • invariantGradientNorm I u) 2
        ((MS.mu2 I mu b rho delta).restrict S) := by
    apply eLpNorm_mono_ae_real
      (rawSecondCoeff_memLp_on_compact I mu b hrho hpos hu hconn n i j hS hSA).aestronglyMeasurable
    simpa only [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using hbound u hu hconn
  have hfinite := (hH.const_smul C).add (hg.const_smul D)
  have hreal := ENNReal.toReal_mono hfinite.eLpNorm_ne_top hcompare
  change weakLpTerm _ _ ≤ weakLpTerm _ _ at hreal
  have htriangle := weakLpTerm_add_le (hH.const_smul C) (hg.const_smul D)
  rw [weakLpTerm_smul, weakLpTerm_smul, abs_of_nonneg hC,
    abs_of_nonneg hD] at htriangle
  have hgWeight : weakLpTerm (invariantGradientNorm I u)
      ((MS.mu2 I mu b rho delta).restrict S) ≤
      W * weakLpTerm (invariantGradientNorm I u)
        ((MS.mu1 I mu b rho delta).restrict S) := by
    have hscaled := (hu.gradient_mem.restrict S).smul_measure
      (c := ENNReal.ofReal Cw) ENNReal.ofReal_ne_top
    have hm := ENNReal.toReal_mono hscaled.eLpNorm_ne_top
      (eLpNorm_mono_measure (invariantGradientNorm I u) hmeasure (p := 2))
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _
      (hu.gradient_mem.restrict S).aestronglyMeasurable, smul_eq_mul, ENNReal.toReal_mul] at hm
    exact hm
  have hgGlobal : weakLpTerm (invariantGradientNorm I u)
      ((MS.mu1 I mu b rho delta).restrict S) ≤
      weakLpTerm (invariantGradientNorm I u) (MS.mu1 I mu b rho delta) :=
    ENNReal.toReal_mono hu.gradient_mem.eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  have hHGlobal : weakLpTerm (invariantHessianNorm I hE u)
      ((MS.mu2 I mu b rho delta).restrict S) ≤
      weakLpTerm (invariantHessianNorm I hE u) (MS.mu2 I mu b rho delta) :=
    ENNReal.toReal_mono hu.hessian_mem.eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  apply (hreal.trans htriangle).trans
  apply add_le_add (mul_le_mul_of_nonneg_left hHGlobal hC)
  calc
    D * weakLpTerm (invariantGradientNorm I u)
        ((MS.mu2 I mu b rho delta).restrict S) ≤
        D * (W * weakLpTerm (invariantGradientNorm I u)
          ((MS.mu1 I mu b rho delta).restrict S)) :=
      mul_le_mul_of_nonneg_left hgWeight hD
    _ ≤ D * (W * weakLpTerm (invariantGradientNorm I u)
          (MS.mu1 I mu b rho delta)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgGlobal hW) hD
    _ = D * W * weakLpTerm (invariantGradientNorm I u)
          (MS.mu1 I mu b rho delta) := by ring

/-- The literal intrinsic raw second coefficient as a linear map into the
local weighted `L²` space. -/
def rawSecondCoeffToL2Linear
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    RiemannianCompatibleWeakW22.CompatibleWeakW22
        I mu b rho delta hE A →ₗ[ℝ]
      Lp ℝ 2 ((MS.mu2 I mu b rho delta).restrict S) where
  toFun u := (rawSecondCoeff_memLp_on_compact I mu b hrho hpos
    (InvariantWeakW22T.data I mu b u.1) u.2 n i j hS hSA).toLp _
  map_add' u v := by
    exact MemLp.toLp_add
      (rawSecondCoeff_memLp_on_compact I mu b hrho hpos
        (InvariantWeakW22T.data I mu b u.1) u.2 n i j hS hSA)
      (rawSecondCoeff_memLp_on_compact I mu b hrho hpos
        (InvariantWeakW22T.data I mu b v.1) v.2 n i j hS hSA)
  map_smul' c u := by
    exact MemLp.toLp_const_smul c
      (rawSecondCoeff_memLp_on_compact I mu b hrho hpos
        (InvariantWeakW22T.data I mu b u.1) u.2 n i j hS hSA)

theorem exists_bound_rawSecondCoeffToL2Linear
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : RiemannianCompatibleWeakW22.CompatibleWeakW22
          I mu b rho delta hE A,
        ‖rawSecondCoeffToL2Linear I mu b rho delta hE hrho hpos
          A n i j hS hSA u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, D, hC, hD, hbound⟩ :=
    exists_rawSecondCoeff_L2_bound_on_compact
      I mu b rho delta hE hrho hpos A n i j hS hSA
  refine ⟨C + D, add_nonneg hC hD, fun u ↦ ?_⟩
  have h := hbound (InvariantWeakW22T.raw I mu b u.1)
    (InvariantWeakW22T.data I mu b u.1) u.2
  change ‖(rawSecondCoeff_memLp_on_compact I mu b hrho hpos
    (InvariantWeakW22T.data I mu b u.1) u.2 n i j hS hSA).toLp _‖ ≤
      (C + D) * ‖u.1‖
  rw [Lp.norm_toLp]
  apply h.trans
  have hG : weakLpTerm
      (invariantGradientNorm I (InvariantWeakW22T.raw I mu b u.1))
      (MS.mu1 I mu b rho delta) ≤ ‖u.1‖ := by
    rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
    exact (le_add_of_nonneg_left (weakLpTerm_nonneg _ _)).trans
      (le_add_of_nonneg_right (weakLpTerm_nonneg _ _))
  have hH : weakLpTerm
      (invariantHessianNorm I hE (InvariantWeakW22T.raw I mu b u.1))
      (MS.mu2 I mu b rho delta) ≤ ‖u.1‖ := by
    rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
    exact le_add_of_nonneg_left
      (add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _))
  exact (add_le_add (mul_le_mul_of_nonneg_left hH hC)
    (mul_le_mul_of_nonneg_left hG hD)).trans_eq (add_mul _ _ _).symm

/-- The intrinsic second-coordinate reader is bounded by the global graph
norm, hence extends continuously to the completed carrier. -/
def rawSecondCoeffToL2
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    RiemannianCompatibleWeakW22.CompatibleWeakW22
        I mu b rho delta hE A →L[ℝ]
      Lp ℝ 2 ((MS.mu2 I mu b rho delta).restrict S) :=
  (rawSecondCoeffToL2Linear I mu b rho delta hE hrho hpos
    A n i j hS hSA).mkContinuous
    (exists_bound_rawSecondCoeffToL2Linear I mu b rho delta hE hrho hpos
      A n i j hS hSA).choose
    (exists_bound_rawSecondCoeffToL2Linear I mu b rho delta hE hrho hpos
      A n i j hS hSA).choose_spec.2

theorem rawSecondCoeffToL2_coe_ae
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n)
    (u : RiemannianCompatibleWeakW22.CompatibleWeakW22
      I mu b rho delta hE A) :
    (rawSecondCoeffToL2 I mu b rho delta hE hrho hpos
      A n i j hS hSA u : M → ℝ) =ᵐ[
        (MS.mu2 I mu b rho delta).restrict S]
      (InvariantWeakW22T.raw I mu b u.1).rawSecondCoeff n i j :=
  (rawSecondCoeff_memLp_on_compact I mu b hrho hpos
    (InvariantWeakW22T.data I mu b u.1) u.2 n i j hS hSA).coeFn_toLp

#print axioms continuousOn_norm_correction
#print axioms exists_bound_norm_correction
#print axioms localCorrectedHessian_apply_chartFrame
#print axioms rawSecondCoeff_eq_ae_hessian_reading
#print axioms rawSecondCoeff_aestronglyMeasurable
#print axioms exists_hessianFrame_bound_by_rawSecond_on_compact
#print axioms exists_rawSecondCoeff_bound_by_hessianFrame_on_compact
#print axioms rawSecondCoeff_memLp_on_compact
#print axioms exists_hessianFrame_L2_bound_by_rawSecond_on_compact
#print axioms exists_rawSecondCoeff_bound_on_compact
#print axioms exists_rawSecondCoeff_L2_bound_on_compact
#print axioms rawSecondCoeffToL2
#print axioms rawSecondCoeffToL2_coe_ae

end SteklovLean.RiemannianConnectionCoefficientBounds
