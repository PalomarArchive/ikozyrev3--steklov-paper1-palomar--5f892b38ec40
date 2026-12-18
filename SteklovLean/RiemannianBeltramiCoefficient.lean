module

public import SteklovLean.DetOneBeltrami
public import SteklovLean.RiemannianHarmonicConformalChart
public import Mathlib.Topology.Order.Compact
public import SteklovLean.ConformalMetricPatching

@[expose] public section

/-! The original intrinsic metric gives a genuine smooth strictly elliptic
Beltrami coefficient. Solvability of its equation remains an open obligation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Topology Matrix BigOperators
namespace SteklovLean.RiemannianBeltramiCoefficient
open RiemannianChartFlux RiemannianHarmonicConformalChart ClosableManifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (b : Basis (Fin 2) ℝ E) (c : M)

def mu (x : E) : ℂ := DetOneBeltrami.mu (coefficient I b c x)

private theorem source_mem {x : E} (hx : x ∈ chartU I c) :
    (extChartAt I c).symm x ∈ (chartAt H c).source := by
  simpa only [extChartAt_source] using
    (extChartAt I c).map_target (chartU_subset_target I c hx)

/-- Pointwise strict contraction follows from the ACTUAL metric, not a PDE input. -/
theorem norm_mu_lt_one {x : E} (hx : x ∈ chartU I c) : ‖mu I b c x‖ < 1 := by
  exact DetOneBeltrami.norm_mu_lt_one _ (flux_posDef I b c _ (source_mem I c hx))
    (fluxCoeff_symm I b c _ 1 0) (det_fluxMatrix I b c _ (source_mem I c hx))

/-- Smoothness of the actual metric supplies smoothness of the coefficient. -/
theorem smooth_mu : ContDiffOn ℝ ∞ (mu I b c) (chartU I c) := by
  have h00 := coefficient_smooth I b c 0 0
  have h11 := coefficient_smooth I b c 1 1
  have h01 := coefficient_smooth I b c 0 1
  have hden : ContDiffOn ℝ ∞
      (fun x ↦ DetOneBeltrami.denominator (coefficient I b c x)) (chartU I c) :=
    (h00.add h11).add contDiffOn_const
  have hne (x : E) (hx : x ∈ chartU I c) :
      DetOneBeltrami.denominator (coefficient I b c x) ≠ 0 :=
    (DetOneBeltrami.denominator_pos _ (flux_posDef I b c _ (source_mem I c hx))).ne'
  have hre := (h11.sub h00).div hden hne
  have him := ((contDiffOn_const (c := (-2:ℝ))).mul h01).div hden hne
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hre.prodMk him)

/-- Every original point has an actual open neighborhood with one strict
contraction constant. All objects here precede any proposed PDE solution. -/
theorem local_uniform_contraction {x : E} (hx : x ∈ chartU I c) :
    ∃ (V : Set E) (q : ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ chartU I c ∧
      0 < q ∧ q < 1 ∧ ∀ y ∈ V, ‖mu I b c y‖ ≤ q := by
  obtain ⟨q,hq0,hq1⟩ := exists_between (norm_mu_lt_one I b c hx)
  refine ⟨chartU I c ∩ (fun y ↦ ‖mu I b c y‖) ⁻¹' Iio q,q,?_,⟨hx,hq0⟩,
    inter_subset_left,lt_of_le_of_lt (norm_nonneg _) hq0,hq1,?_⟩
  · exact (smooth_mu I b c).continuousOn.norm.isOpen_inter_preimage
      (isOpen_chartU I c) isOpen_Iio
  · intro y hy
    exact hy.2.le

/-- On every compact chart subset the true coefficient has a UNIFORM strict
bound, including the empty compact. -/
theorem compact_uniform_contraction {K : Set E} (hK : IsCompact K)
    (hsub : K ⊆ chartU I c) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x ∈ K, ‖mu I b c x‖ ≤ q := by
  by_cases hne : K.Nonempty
  · obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne
      (((smooth_mu I b c).continuousOn.mono hsub).norm)
    obtain ⟨q,hq0,hq1⟩ := exists_between (norm_mu_lt_one I b c (hsub hx))
    exact ⟨q,lt_of_le_of_lt (norm_nonneg _) hq0,hq1,
      fun y hy ↦ (hmax hy).trans hq0.le⟩
  · exact ⟨1/2,by norm_num,by norm_num,fun x hx ↦ False.elim (hne ⟨x,hx⟩)⟩

/-- The exact first-order equation for actual scalar derivatives is equivalent
to the two ORIGINAL rotated-flux equations, with no surrogate matrix. -/
theorem beltrami_iff_rotated_flux (u v : E → ℝ) {x : E} (hx : x ∈ chartU I c) :
    DetOneBeltrami.dbar (fderiv ℝ u x (b 0)) (fderiv ℝ u x (b 1))
      (fderiv ℝ v x (b 0)) (fderiv ℝ v x (b 1)) =
      mu I b c x * DetOneBeltrami.dz (fderiv ℝ u x (b 0)) (fderiv ℝ u x (b 1))
        (fderiv ℝ v x (b 0)) (fderiv ℝ v x (b 1)) ↔
    fderiv ℝ v x (b 0) = -DivergenceHarmonicConformalChart.flux b (coefficient I b c) u 1 x ∧
    fderiv ℝ v x (b 1) = DivergenceHarmonicConformalChart.flux b (coefficient I b c) u 0 x := by
  have h := DetOneBeltrami.beltrami_iff (coefficient I b c x)
    (flux_posDef I b c _ (source_mem I c hx)) (fluxCoeff_symm I b c _ 1 0)
    (det_fluxMatrix I b c _ (source_mem I c hx))
    (fderiv ℝ u x (b 0)) (fderiv ℝ u x (b 1))
    (fderiv ℝ v x (b 0)) (fderiv ℝ v x (b 1))
  simpa only [mu,DivergenceHarmonicConformalChart.flux,Fin.sum_univ_two,
    coefficient,fluxMatrix,fluxCoeff_symm I b c _ 1 0] using h

/-- A genuine C2 Beltrami pair solves the ORIGINAL harmonic divergence
operator. This converse uses commuting actual mixed derivatives of v. -/
theorem divergence_eq_zero_of_beltrami {U : Set E} (hU : IsOpen U)
    (hsub : U ⊆ chartU I c) (u v : E → ℝ) (hv : ContDiffOn ℝ 2 v U)
    (hB : ∀ x ∈ U,
      DetOneBeltrami.dbar (fderiv ℝ u x (b 0)) (fderiv ℝ u x (b 1))
        (fderiv ℝ v x (b 0)) (fderiv ℝ v x (b 1)) =
      mu I b c x * DetOneBeltrami.dz (fderiv ℝ u x (b 0)) (fderiv ℝ u x (b 1))
        (fderiv ℝ v x (b 0)) (fderiv ℝ v x (b 1)))
    {x : E} (hx : x ∈ U) :
    (∑ i, fderiv ℝ (DivergenceHarmonicConformalChart.flux b (coefficient I b c) u i)
      x (b i)) = 0 := by
  have he0 : DivergenceHarmonicConformalChart.flux b (coefficient I b c) u 0 =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ v y (b 1)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((beltrami_iff_rotated_flux I b c u v (hsub hy)).mp (hB y hy)).2.symm
  have he1 : DivergenceHarmonicConformalChart.flux b (coefficient I b c) u 1 =ᶠ[𝓝 x]
      (fun y ↦ -fderiv ℝ v y (b 0)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h := ((beltrami_iff_rotated_flux I b c u v (hsub hy)).mp (hB y hy)).1
    linarith
  have hc := hv.contDiffAt (hU.mem_nhds hx)
  have hD := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h0 := hD.clm_apply (hasFDerivAt_const (b 0) x)
  have h1 := hD.clm_apply (hasFDerivAt_const (b 1) x)
  simp only [Fin.sum_univ_two]
  have hn := h0.neg
  change HasFDerivAt (fun y ↦ -fderiv ℝ v y (b 0)) _ x at hn
  rw [he0.fderiv_eq,he1.fderiv_eq,h1.fderiv,hn.fderiv]
  have hs := hc.isSymmSndFDerivAt (by norm_num) (b 0) (b 1)
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply,
    neg_apply]
  change fderiv ℝ (fderiv ℝ v) x (b 0) (b 1) +
    -(fderiv ℝ (fderiv ℝ v) x (b 1) (b 0)) = 0
  rw [hs]
  ring

/-- The actual local coefficient has a global smooth compactly supported
strict contraction extension which agrees on a WHOLE neighborhood. This is
solver preparation only: it neither changes the given metric nor solves PDE. -/
theorem exists_compact_supported_extension {x : E} (hx : x ∈ chartU I c) :
    ∃ (ν : E → ℂ) (q : ℝ), ContDiff ℝ ∞ ν ∧ HasCompactSupport ν ∧
      tsupport ν ⊆ chartU I c ∧ ν =ᶠ[𝓝 x] mu I b c ∧
      0 < q ∧ q < 1 ∧ ∀ y, ‖ν y‖ ≤ q := by
  obtain ⟨V,q,hVo,hxV,hVU,hq0,hq1,hbound⟩ := local_uniform_contraction I b c hx
  obtain ⟨χ,hχ,hχc,hχV,hχone,hχrange⟩ :=
    ConformalMetricPatching.exists_contDiff_cutoff_one_on_compact_subset_open_Icc
      (isCompact_singleton (x := x)) hVo (singleton_subset_iff.mpr hxV)
  let ν : E → ℂ := χ • mu I b c
  have hsupp : tsupport ν ⊆ V := (tsupport_smul_subset_left χ (mu I b c)).trans hχV
  have hsmooth : ContDiffOn ℝ ∞ ν V :=
    hχ.contDiffOn.smul ((smooth_mu I b c).mono hVU)
  have hglobal : ContDiff ℝ ∞ ν := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ V
    · exact hsmooth.contDiffAt (hVo.mem_nhds hy)
    · have hy' : y ∉ tsupport ν := fun h ↦ hy (hsupp h)
      have he : ν =ᶠ[𝓝 y] (fun _ ↦ (0:ℂ)) := by
        filter_upwards [(isClosed_tsupport ν).isOpen_compl.mem_nhds hy'] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨ν,q,hglobal,hχc.smul_right,hsupp.trans hVU,?_,hq0,hq1,?_⟩
  · have he : ∀ᶠ y in 𝓝 x,χ y=1 := by simpa only [nhdsSet_singleton] using hχone
    filter_upwards [he] with y hy
    change χ y • mu I b c y = mu I b c y
    rw [hy,one_smul]
  · intro y
    by_cases hy : y ∈ V
    · change ‖χ y • mu I b c y‖ ≤ q
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχrange y).1]
      exact (mul_le_mul_of_nonneg_right (hχrange y).2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hbound y hy)
    · have hzero : ν y=0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hsupp h))
      simpa only [hzero,norm_zero] using hq0.le

end SteklovLean.RiemannianBeltramiCoefficient
/-- info: 'SteklovLean.RiemannianBeltramiCoefficient.norm_mu_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBeltramiCoefficient.norm_mu_lt_one
/-- info: 'SteklovLean.RiemannianBeltramiCoefficient.smooth_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBeltramiCoefficient.smooth_mu
/-- info: 'SteklovLean.RiemannianBeltramiCoefficient.local_uniform_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBeltramiCoefficient.local_uniform_contraction
/-- info: 'SteklovLean.RiemannianBeltramiCoefficient.compact_uniform_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBeltramiCoefficient.compact_uniform_contraction
/-- info: 'SteklovLean.RiemannianBeltramiCoefficient.beltrami_iff_rotated_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBeltramiCoefficient.beltrami_iff_rotated_flux
/-- info: 'SteklovLean.RiemannianBeltramiCoefficient.divergence_eq_zero_of_beltrami' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBeltramiCoefficient.divergence_eq_zero_of_beltrami
/-- info: 'SteklovLean.RiemannianBeltramiCoefficient.exists_compact_supported_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBeltramiCoefficient.exists_compact_supported_extension
