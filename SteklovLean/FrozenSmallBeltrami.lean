module

public import SteklovLean.RiemannianBeltramiCoefficient

@[expose] public section

/-! Arbitrarily small extensions after freezing and exact matrix normalization. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix BigOperators
namespace SteklovLean.FrozenSmallBeltrami
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth scalar vanishing at the marked point has a compact smooth
extension with any prescribed positive bound, agreeing on a whole neighborhood. -/
theorem extend_zero {f : E → ℂ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hzero : f x = 0)
    {q : ℝ} (hq : 0 < q) :
    ∃ ν : E → ℂ, ContDiff ℝ ∞ ν ∧ HasCompactSupport ν ∧ tsupport ν ⊆ U ∧
      ν =ᶠ[𝓝 x] f ∧ ∀ y, ‖ν y‖ ≤ q := by
  let V := U ∩ (fun y ↦ ‖f y‖) ⁻¹' Iio q
  have hVo : IsOpen V := hf.continuousOn.norm.isOpen_inter_preimage hU isOpen_Iio
  have hxV : x ∈ V := ⟨hx, by simpa [hzero] using hq⟩
  obtain ⟨χ,hχ,hχc,hχV,hχone,hχrange⟩ :=
    ConformalMetricPatching.exists_contDiff_cutoff_one_on_compact_subset_open_Icc
      (isCompact_singleton (x := x)) hVo (singleton_subset_iff.mpr hxV)
  let ν : E → ℂ := χ • f
  have hsupp : tsupport ν ⊆ V := (tsupport_smul_subset_left χ f).trans hχV
  have hsmooth : ContDiffOn ℝ ∞ ν V := hχ.contDiffOn.smul (hf.mono inter_subset_left)
  have hglobal : ContDiff ℝ ∞ ν := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ V
    · exact hsmooth.contDiffAt (hVo.mem_nhds hy)
    · have he : ν =ᶠ[𝓝 y] (fun _ ↦ (0:ℂ)) := by
        filter_upwards [(isClosed_tsupport ν).isOpen_compl.mem_nhds
          (fun h ↦ hy (hsupp h))] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨ν,hglobal,hχc.smul_right,hsupp.trans inter_subset_left,?_,?_⟩
  · have he : ∀ᶠ y in 𝓝 x, χ y=1 := by simpa only [nhdsSet_singleton] using hχone
    filter_upwards [he] with y hy
    change χ y • f y = f y
    rw [hy,one_smul]
  · intro y
    by_cases hy : y ∈ V
    · change ‖χ y • f y‖ ≤ q
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχrange y).1]
      exact (mul_le_mul_of_nonneg_right (hχrange y).2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hy.2.le)
    · have hzero : ν y=0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hsupp h))
      simpa only [hzero,norm_zero] using hq.le

/-- Exact frozen normalized field, still parameterized by ORIGINAL source points. -/
def normalized (A : E → Matrix (Fin 2) (Fin 2) ℝ) (x y : E) :=
  ConjugateMetricMatrix.boundaryNormalizedMatrix (A x) (A y)

/-- Frozen metric normalization makes its actual Beltrami coefficient zero at
x. Smoothness and a nonzero denominator are derived locally, then the extension
has ANY chosen positive norm bound. No scalar solution or Jacobian is assumed. -/
theorem exists_small_extension {A : E → Matrix (Fin 2) (Fin 2) ℝ} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ A y i j) U)
    (hs : A x 1 0 = A x 0 1) (hd : (A x).det = 1) (h00 : 0 < A x 0 0)
    {q : ℝ} (hq : 0 < q) :
    ∃ ν : E → ℂ, ContDiff ℝ ∞ ν ∧ HasCompactSupport ν ∧ tsupport ν ⊆ U ∧
      ν =ᶠ[𝓝 x] (fun y ↦ DetOneBeltrami.mu (normalized A x y)) ∧
      ∀ y, ‖ν y‖ ≤ q := by
  have hn : normalized A x x = 1 :=
    ConjugateMetricMatrix.boundaryNormalizer_normalized (A x) hs hd h00
  have hN (i j : Fin 2) : ContDiffOn ℝ ∞ (fun y ↦ normalized A x y i j) U := by
    unfold normalized ConjugateMetricMatrix.boundaryNormalizedMatrix
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    fun_prop
  have hden : ContDiffOn ℝ ∞ (fun y ↦ DetOneBeltrami.denominator (normalized A x y)) U :=
    ((hN 0 0).add (hN 1 1)).add contDiffOn_const
  let V := U ∩ (fun y ↦ DetOneBeltrami.denominator (normalized A x y)) ⁻¹' {0}ᶜ
  have hVo : IsOpen V := hden.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hxV : x ∈ V := ⟨hx, by norm_num [hn, DetOneBeltrami.denominator]⟩
  have hf : ContDiffOn ℝ ∞ (fun y ↦ DetOneBeltrami.mu (normalized A x y)) V := by
    have hne (y : E) (hy : y ∈ V) : DetOneBeltrami.denominator (normalized A x y) ≠ 0 := hy.2
    have hre := ((hN 1 1).sub (hN 0 0)).mono (show V ⊆ U from inter_subset_left)
    have him := ((contDiffOn_const (c := (-2:ℝ))).mul (hN 0 1)).mono
      (show V ⊆ U from inter_subset_left)
    exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
      ((hre.div (hden.mono inter_subset_left) hne).prodMk
        (him.div (hden.mono inter_subset_left) hne))
  have hz : DetOneBeltrami.mu (normalized A x x) = 0 := by
    rw [hn]
    apply Complex.ext <;> simp [DetOneBeltrami.mu]
  obtain ⟨ν,hν,hνc,hνV,he,hb⟩ := extend_zero hVo hxV hf hz hq
  exact ⟨ν,hν,hνc,hνV.trans inter_subset_left,he,hb⟩
end SteklovLean.FrozenSmallBeltrami
/-- info: 'SteklovLean.FrozenSmallBeltrami.extend_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenSmallBeltrami.extend_zero
/-- info: 'SteklovLean.FrozenSmallBeltrami.exists_small_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenSmallBeltrami.exists_small_extension
