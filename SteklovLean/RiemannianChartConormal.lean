module

public import SteklovLean.RiemannianFluxRegularity

@[expose] public section

/-! # Intrinsic outward unit conormal and the true volume flux
The first chart direction is inward and the second is tangent to the boundary.
Metric orthogonalization constructs the outward unit vector. Its covector
reading, multiplied by actual boundary length, is the negative normal flux
of the same inverse metric and volume density used in the weak equation.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianChartConormal
open RiemannianChartArea RiemannianChartFlux
open ImmersionChartConormal (axis axis_coordinates)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

theorem gram_inner (p : M) (hp : p ∈ (chartAt H c).source) (i j : Fin 2) :
    chartGram I b c p i j = inner ℝ (axis (I := I) b c i p) (axis (I := I) b c j p) :=
  chartGram_eq_frame_gram I b c p hp i j

theorem gram_diag_pos (p : M) (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    0 < chartGram I b c p i i := (gram_posDef I b c p hp).diag_pos

theorem gram_entry_symm (p : M) (i j : Fin 2) :
    chartGram I b c p i j = chartGram I b c p j i :=
  ((gram_symm I b c p).apply i j).symm

def correction (p : M) : ℝ := chartGram I b c p 0 1 / chartGram I b c p 1 1

def normalEnergy (p : M) : ℝ :=
  chartGram I b c p 0 0 - chartGram I b c p 0 1 ^ 2 / chartGram I b c p 1 1

theorem det_gram (p : M) :
    (chartGram I b c p).det =
      chartGram I b c p 0 0 * chartGram I b c p 1 1 - chartGram I b c p 0 1 ^ 2 := by
  rw [Matrix.det_fin_two, gram_entry_symm I b c p 1 0]
  ring

theorem det_eq_normalEnergy (p : M) (hp : p ∈ (chartAt H c).source) :
    (chartGram I b c p).det = normalEnergy I b c p * chartGram I b c p 1 1 := by
  rw [det_gram, normalEnergy]
  have hd := (gram_diag_pos I b c p hp 1).ne'
  field_simp

theorem normalEnergy_pos (p : M) (hp : p ∈ (chartAt H c).source) :
    0 < normalEnergy I b c p := by
  have hdet := det_chartGram_pos I b (by simpa only [extChartAt_source] using hp)
  rw [det_eq_normalEnergy I b c p hp] at hdet
  exact pos_of_mul_pos_left hdet (gram_diag_pos I b c p hp 1).le

def rawConormal (p : M) : TangentSpace I p :=
  -axis b c 0 p + correction I b c p • axis b c 1 p

theorem rawConormal_energy (p : M) (hp : p ∈ (chartAt H c).source) :
    inner ℝ (rawConormal I b c p) (rawConormal I b c p) = normalEnergy I b c p := by
  have hd := (gram_diag_pos I b c p hp 1).ne'
  simp only [rawConormal, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [← gram_inner I b c p hp 0 0, ← gram_inner I b c p hp 0 1,
    ← gram_inner I b c p hp 1 0, ← gram_inner I b c p hp 1 1,
    gram_entry_symm I b c p 1 0]
  unfold correction normalEnergy
  field_simp
  ring

theorem rawConormal_orthogonal (p : M) (hp : p ∈ (chartAt H c).source) :
    inner ℝ (rawConormal I b c p) (axis b c 1 p) = 0 := by
  have hd := (gram_diag_pos I b c p hp 1).ne'
  simp only [rawConormal, inner_add_left, inner_neg_left, real_inner_smul_left]
  rw [← gram_inner I b c p hp 0 1, ← gram_inner I b c p hp 1 1]
  simp [correction, hd]

def normalScale (p : M) : ℝ := (Real.sqrt (normalEnergy I b c p))⁻¹

theorem normalScale_pos (p : M) (hp : p ∈ (chartAt H c).source) :
    0 < normalScale I b c p := inv_pos.mpr (Real.sqrt_pos.mpr (normalEnergy_pos I b c p hp))

/-- The true unit vector toward decreasing first chart coordinate. -/
def conormal (p : M) : TangentSpace I p := normalScale I b c p • rawConormal I b c p

def conormalCoeff (i : Fin 2) (p : M) : ℝ :=
  if i = 0 then -normalScale I b c p else normalScale I b c p * correction I b c p

theorem conormal_eq_coefficients (p : M) :
    conormal I b c p = conormalCoeff I b c 0 p • axis b c 0 p +
      conormalCoeff I b c 1 p • axis b c 1 p := by
  simp [conormal, rawConormal, conormalCoeff, smul_add, mul_smul]

theorem conormal_unit (p : M) (hp : p ∈ (chartAt H c).source) :
    inner ℝ (conormal I b c p) (conormal I b c p) = 1 := by
  have hE := normalEnergy_pos I b c p hp
  have hs := (Real.sqrt_pos.mpr hE).ne'
  simp only [conormal, real_inner_smul_left, real_inner_smul_right]
  rw [rawConormal_energy I b c p hp, normalScale]
  field_simp
  exact (Real.sq_sqrt hE.le).symm

theorem conormal_orthogonal (p : M) (hp : p ∈ (chartAt H c).source) :
    inner ℝ (conormal I b c p) (axis b c 1 p) = 0 := by
  rw [conormal, real_inner_smul_left, rawConormal_orthogonal I b c p hp, mul_zero]

/-- Orthogonality holds for the entire actual boundary tangent hyperplane. -/
theorem conormal_orthogonal_tangent (p : M) (hp : p ∈ (chartAt H c).source)
    (v : E) (hv : b.repr v 0 = 0) :
    inner ℝ (conormal I b c p) (chartFrameFib I c p v) = 0 := by
  have he : v = b.repr v 1 • b 1 := by
    simpa only [Fin.sum_univ_two, hv, zero_smul, zero_add] using (b.sum_repr v).symm
  rw [he]
  simp only [chartFrameFib, chartFrame_eq_symmL I hp, map_smul, real_inner_smul_right]
  change b.repr v 1 * inner ℝ (conormal I b c p) (axis b c 1 p) = 0
  rw [conormal_orthogonal I b c p hp, mul_zero]

theorem conormal_coordinates (p : M) (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    b.repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p
      (conormal I b c p)) i = conormalCoeff I b c i p := by
  rw [conormal_eq_coefficients]
  simp only [map_add, map_smul, axis_coordinates b c p hp]
  fin_cases i <;> simp

theorem conormal_outward (p : M) (hp : p ∈ (chartAt H c).source) :
    b.repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p
      (conormal I b c p)) 0 < 0 := by
  rw [conormal_coordinates I b c p hp]
  simpa [conormalCoeff] using normalScale_pos I b c p hp

theorem area_eq_normal_tangent (p : M) (hp : p ∈ (chartAt H c).source) :
    area I b c p = Real.sqrt (normalEnergy I b c p) * Real.sqrt (chartGram I b c p 1 1) := by
  rw [area, det_eq_normalEnergy I b c p hp, Real.sqrt_mul (normalEnergy_pos I b c p hp).le]

theorem inverse_normal_row (p : M) (hp : p ∈ (chartAt H c).source) (j : Fin 2) :
    (chartGram I b c p)⁻¹ 0 j =
      if j = 0 then (normalEnergy I b c p)⁻¹
      else -correction I b c p / normalEnergy I b c p := by
  have hd := (gram_diag_pos I b c p hp 1).ne'
  have hn := (normalEnergy_pos I b c p hp).ne'
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv,
    det_eq_normalEnergy I b c p hp]
  fin_cases j <;> simp [correction] <;> field_simp

/-- The sign and length factor use the same matrix as the physical weak equation. -/
theorem length_mul_conormalCoeff (p : M) (hp : p ∈ (chartAt H c).source) (j : Fin 2) :
    Real.sqrt (chartGram I b c p 1 1) * conormalCoeff I b c j p = -fluxCoeff I b c 0 j p := by
  have hn := (Real.sqrt_pos.mpr (normalEnergy_pos I b c p hp)).ne'
  have hsq := Real.sq_sqrt (normalEnergy_pos I b c p hp).le
  rw [fluxCoeff, inverse_normal_row I b c p hp j, area_eq_normal_tangent I b c p hp]
  rw [← hsq]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  fin_cases j <;> simp [conormalCoeff, normalScale] <;> field_simp

theorem flux_eq_conormal (p : M) (hp : p ∈ (chartAt H c).source)
    (ℓ : TangentSpace I p →ₗ[ℝ] ℝ) :
    -(∑ j : Fin 2, fluxCoeff I b c 0 j p * ℓ (chartFrameFib I c p (b j))) =
      Real.sqrt (chartGram I b c p 1 1) * ℓ (conormal I b c p) := by
  have haxis (j : Fin 2) : chartFrameFib I c p (b j) = axis b c j p := by
    exact DFunLike.congr_fun (chartFrame_eq_symmL I hp) (b j)
  simp only [conormal_eq_coefficients, map_add, map_smul, smul_eq_mul, haxis,
    Fin.sum_univ_two, mul_add]
  have h0 := congrArg (fun t ↦ t * ℓ (axis b c 0 p)) (length_mul_conormalCoeff I b c p hp 0)
  have h1 := congrArg (fun t ↦ t * ℓ (axis b c 1 p)) (length_mul_conormalCoeff I b c p hp 1)
  nlinarith only [h0, h1]

variable [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

theorem contMDiffAt_correction (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (correction I b c) p :=
  (RiemannianFluxRegularity.contMDiffAt_gram I b c p hp 0 1).div₀
    (RiemannianFluxRegularity.contMDiffAt_gram I b c p hp 1 1) (gram_diag_pos I b c p hp 1).ne'

theorem contMDiffAt_normalEnergy (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (normalEnergy I b c) p := by
  have h01 := RiemannianFluxRegularity.contMDiffAt_gram I b c p hp 0 1
  have h11 := RiemannianFluxRegularity.contMDiffAt_gram I b c p hp 1 1
  have h := (RiemannianFluxRegularity.contMDiffAt_gram I b c p hp 0 0).sub
    ((h01.mul h01).div₀ h11 (gram_diag_pos I b c p hp 1).ne')
  simp only [Pi.div_apply, Pi.mul_apply] at h
  unfold normalEnergy
  simp only [pow_two]
  exact h

theorem contMDiffAt_normalScale (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (normalScale I b c) p := by
  have hE := normalEnergy_pos I b c p hp
  have hs := (Real.contDiffAt_sqrt (n := 1) hE.ne').contMDiffAt.comp p
    (contMDiffAt_normalEnergy I b c p hp)
  exact hs.inv₀ (Real.sqrt_pos.mpr hE).ne'

/-- C¹ conormal coefficients follow from the actual C¹ metric. -/
theorem contMDiffAt_conormalCoeff (p : M) (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (conormalCoeff I b c i) p := by
  fin_cases i
  · change ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun q ↦ -normalScale I b c q) p
    exact (contMDiffAt_normalScale I b c p hp).neg
  · change ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun q ↦ normalScale I b c q * correction I b c q) p
    exact (contMDiffAt_normalScale I b c p hp).mul (contMDiffAt_correction I b c p hp)

theorem exists_bound_conormalCoeff {S : Set M} (hS : IsCompact S)
    (hSsource : S ⊆ (chartAt H c).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, ∀ i : Fin 2, ‖conormalCoeff I b c i p‖ ≤ B := by
  have hc (i : Fin 2) : ContinuousOn (conormalCoeff I b c i) S :=
    fun p hp ↦ (contMDiffAt_conormalCoeff I b c p (hSsource hp) i).continuousAt.continuousWithinAt
  obtain ⟨B0, hB0⟩ := hS.exists_bound_of_continuousOn (hc 0)
  obtain ⟨B1, hB1⟩ := hS.exists_bound_of_continuousOn (hc 1)
  refine ⟨max 0 (max B0 B1), le_max_left _ _, ?_⟩
  intro p hp i
  fin_cases i
  · exact (hB0 p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB1 p hp).trans ((le_max_right _ _).trans (le_max_right _ _))

end SteklovLean.RiemannianChartConormal

/-- info: 'SteklovLean.RiemannianChartConormal.conormal_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartConormal.conormal_unit

/-- info: 'SteklovLean.RiemannianChartConormal.conormal_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartConormal.conormal_outward

/-- info: 'SteklovLean.RiemannianChartConormal.flux_eq_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartConormal.flux_eq_conormal

/-- info: 'SteklovLean.RiemannianChartConormal.contMDiffAt_conormalCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartConormal.contMDiffAt_conormalCoeff
