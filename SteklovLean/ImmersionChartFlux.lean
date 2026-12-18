module

public import SteklovLean.FullChartMetricConormal

@[expose] public section

/-! # The induced area density and the outward metric flux
The matrix consists of the original immersion's chart coefficients. Its
normal inverse row, multiplied by area density, is the negative of the
original outward conormal coefficients multiplied by boundary length density.
-/
noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ImmersionChartFlux
open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric ImmersionChartConormal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- The actual induced Gram matrix, using the original chart axes. -/
def gram (p : M) : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ metricCoeff F b c i j p

/-- The positive area coefficient on the valid chart source. -/
def area (p : M) : ℝ := Real.sqrt (gram F b c p).det

theorem det_gram (p : M) :
    (gram F b c p).det = metricCoeff F b c 0 0 p * metricCoeff F b c 1 1 p -
      metricCoeff F b c 0 1 p ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [gram, metricCoeff_symm F b c p 1 0, pow_two]

/-- The determinant splits into the actual normal energy and tangential energy. -/
theorem det_gram_eq_normalEnergy (p : M) (hp : p ∈ (chartAt H c).source) :
    (gram F b c p).det = normalEnergy F b c p * metricCoeff F b c 1 1 p := by
  rw [det_gram, normalEnergy]
  have hd := (metricCoeff_diag_pos F b c p hp 1).ne'
  field_simp

theorem det_gram_pos (p : M) (hp : p ∈ (chartAt H c).source) :
    0 < (gram F b c p).det := by
  rw [det_gram_eq_normalEnergy F b c p hp]
  exact mul_pos (normalEnergy_pos F b c p hp) (metricCoeff_diag_pos F b c p hp 1)

theorem area_pos (p : M) (hp : p ∈ (chartAt H c).source) : 0 < area F b c p :=
  Real.sqrt_pos.mpr (det_gram_pos F b c p hp)

theorem area_sq (p : M) (hp : p ∈ (chartAt H c).source) :
    area F b c p ^ 2 = (gram F b c p).det := Real.sq_sqrt (det_gram_pos F b c p hp).le

theorem area_eq_normal_tangent (p : M) (hp : p ∈ (chartAt H c).source) :
    area F b c p = Real.sqrt (normalEnergy F b c p) *
      Real.sqrt (metricCoeff F b c 1 1 p) := by
  rw [area, det_gram_eq_normalEnergy F b c p hp,
    Real.sqrt_mul (normalEnergy_pos F b c p hp).le]

theorem area_mul_normalScale (p : M) (hp : p ∈ (chartAt H c).source) :
    area F b c p * normalScale F b c p = Real.sqrt (metricCoeff F b c 1 1 p) := by
  rw [area_eq_normal_tangent F b c p hp, normalScale]
  have hn := (Real.sqrt_pos.mpr (normalEnergy_pos F b c p hp)).ne'
  field_simp

/-- The actual matrix inverse has the normal row prescribed by the Schur complement. -/
theorem inverse_normal_row (p : M) (hp : p ∈ (chartAt H c).source) (j : Fin 2) :
    (gram F b c p)⁻¹ 0 j =
      if j = 0 then (normalEnergy F b c p)⁻¹
      else -correction F b c p / normalEnergy F b c p := by
  have hd := (metricCoeff_diag_pos F b c p hp 1).ne'
  have hn := (normalEnergy_pos F b c p hp).ne'
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv,
    det_gram_eq_normalEnergy F b c p hp]
  fin_cases j <;> simp [gram, correction] <;> field_simp

/-- This fixes the sign and measure coefficient needed by the geometric Green identity. -/
theorem length_mul_conormalCoeff (p : M) (hp : p ∈ (chartAt H c).source) (j : Fin 2) :
    Real.sqrt (metricCoeff F b c 1 1 p) * conormalCoeff F b c j p =
      -area F b c p * (gram F b c p)⁻¹ 0 j := by
  have hn := (Real.sqrt_pos.mpr (normalEnergy_pos F b c p hp)).ne'
  have hsq := Real.sq_sqrt (normalEnergy_pos F b c p hp).le
  rw [inverse_normal_row F b c p hp j, area_eq_normal_tangent F b c p hp]
  rw [← hsq]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  fin_cases j <;> simp [conormalCoeff, normalScale] <;> field_simp

/-- The divergence normal row acts on the same covector as the original conormal. -/
theorem flux_eq_conormal (p : M) (hp : p ∈ (chartAt H c).source)
    (ell : TangentSpace I p →ₗ[ℝ] ℝ) :
    -(area F b c p * ∑ j : Fin 2, (gram F b c p)⁻¹ 0 j * ell (axis b c j p)) =
      Real.sqrt (metricCoeff F b c 1 1 p) * ell (conormal F b c p) := by
  rw [conormal_eq_coefficients]
  simp only [map_add, map_smul, smul_eq_mul, Fin.sum_univ_two, mul_add]
  have h0 := congrArg (fun t ↦ t * ell (axis b c 0 p))
    (length_mul_conormalCoeff F b c p hp 0)
  have h1 := congrArg (fun t ↦ t * ell (axis b c 1 p))
    (length_mul_conormalCoeff F b c p hp 1)
  nlinarith only [h0, h1]

section Regularity
variable [IsManifold I 2 M]

/-- C2 of the immersion gives C1 of the actual determinant, with no stronger metric input. -/
theorem contMDiffAt_det_gram (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun q ↦ (gram F b c q).det) p := by
  have h01 := contMDiffAt_metricCoeff F b c p hp 0 1
  have h := ((contMDiffAt_metricCoeff F b c p hp 0 0).mul
    (contMDiffAt_metricCoeff F b c p hp 1 1)).sub (h01.mul h01)
  simpa only [det_gram, pow_two, Pi.mul_apply] using h

/-- The same area coefficient is C1 at every valid chart point. -/
theorem contMDiffAt_area (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (area F b c) p :=
  (Real.contDiffAt_sqrt (n := 1) (det_gram_pos F b c p hp).ne').contMDiffAt.comp p
    (contMDiffAt_det_gram F b c p hp)

end Regularity

section Induced

/-- Installing the original induced metric identifies this matrix with the
existing volume construction; it is not a second choice of volume density. -/
theorem gram_eq_chartGram (p : M) (hp : p ∈ (chartAt H c).source) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    gram F b c p = chartGram I b c p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  ext i j
  rw [chartGram_apply]
  change metricCoeff F b c i j p =
    firstFundamentalForm F p (chartFrame I c p (b i)) (chartFrame I c p (b j))
  rw [chartFrame_eq_symmL I hp]
  rfl

/-- The coefficient in the pre-existing Riemannian chart measure is exactly area. -/
theorem riemannianChartDensity_eq {y : E} (hy : y ∈ (extChartAt I c).target) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    riemannianChartDensity I b c y =
      ENNReal.ofReal (area F b c ((extChartAt I c).symm y)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change riemannianChartDensity I b c y = ENNReal.ofReal (area F b c ((extChartAt I c).symm y))
  rw [riemannianChartDensity_of_mem I b c hy,
    ← gram_eq_chartGram F b c _ (by simpa only [extChartAt_source] using (extChartAt I c).map_target hy)]
  rfl

end Induced
end SteklovLean.ImmersionChartFlux

/-- info: 'SteklovLean.ImmersionChartFlux.gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.gram

/-- info: 'SteklovLean.ImmersionChartFlux.area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.area

/-- info: 'SteklovLean.ImmersionChartFlux.det_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.det_gram

/-- info: 'SteklovLean.ImmersionChartFlux.det_gram_eq_normalEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.det_gram_eq_normalEnergy

/-- info: 'SteklovLean.ImmersionChartFlux.det_gram_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.det_gram_pos

/-- info: 'SteklovLean.ImmersionChartFlux.area_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.area_pos

/-- info: 'SteklovLean.ImmersionChartFlux.area_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.area_sq

/-- info: 'SteklovLean.ImmersionChartFlux.area_eq_normal_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.area_eq_normal_tangent

/-- info: 'SteklovLean.ImmersionChartFlux.area_mul_normalScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.area_mul_normalScale

/-- info: 'SteklovLean.ImmersionChartFlux.inverse_normal_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.inverse_normal_row

/-- info: 'SteklovLean.ImmersionChartFlux.length_mul_conormalCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.length_mul_conormalCoeff

/-- info: 'SteklovLean.ImmersionChartFlux.flux_eq_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.flux_eq_conormal

/-- info: 'SteklovLean.ImmersionChartFlux.contMDiffAt_det_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.contMDiffAt_det_gram

/-- info: 'SteklovLean.ImmersionChartFlux.contMDiffAt_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.contMDiffAt_area

/-- info: 'SteklovLean.ImmersionChartFlux.gram_eq_chartGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.gram_eq_chartGram

/-- info: 'SteklovLean.ImmersionChartFlux.riemannianChartDensity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFlux.riemannianChartDensity_eq
