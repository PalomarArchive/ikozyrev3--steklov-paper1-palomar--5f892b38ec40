module

public import SteklovLean.ImmersionMetricDerivatives
public import SteklovLean.ChartDirectionalDerivative

@[expose] public section

/-! # Derivatives of the original induced area and divergence coefficients
All derivatives are taken along the actual manifold chart axes. Metric
compatibility of the constructed Levi connection supplies their values;
the immersion is only C2 and its induced metric is only required to be C1.
-/
noncomputable section
open Bundle Manifold Set Filter Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ImmersionFluxDerivatives
open ImmersionCoordinates ImmersionChartConormal ImmersionChartFlux
open ImmersionMetricDerivatives ChartDirectionalDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- The actual determinant derivative follows from metric compatibility. -/
theorem D_det (p : M) (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    D I b c i (fun q ↦ (gram F b c q).det) p =
      2 * (gram F b c p).det * (gamma F b c 0 i 0 p + gamma F b c 1 i 1 p) := by
  have hg (j k : Fin 2) :=
    (contMDiffAt_metricCoeff F b c p hp j k).mdifferentiableAt (by norm_num)
  have he : (fun q ↦ (gram F b c q).det) =
      (fun q ↦ metricCoeff F b c 0 0 q * metricCoeff F b c 1 1 q -
        metricCoeff F b c 0 1 q * metricCoeff F b c 0 1 q) := by
    funext q
    simp only [det_gram, pow_two]
  have hs := ChartDirectionalDerivative.sub I b c ((hg 0 0).mul (hg 1 1))
    ((hg 0 1).mul (hg 0 1)) i
  simp only [Pi.mul_apply] at hs
  rw [he, hs]
  change D I b c i (fun q ↦ metricCoeff F b c 0 0 q * metricCoeff F b c 1 1 q) p -
    D I b c i (fun q ↦ metricCoeff F b c 0 1 q * metricCoeff F b c 0 1 q) p = _
  rw [ChartDirectionalDerivative.mul I b c (hg 0 0) (hg 1 1),
    ChartDirectionalDerivative.mul I b c (hg 0 1) (hg 0 1)]
  simp only [D, mvfderiv_metricCoeff F b c p hp, Fin.sum_univ_two,
    metricCoeff_symm F b c p 1 0, det_gram]
  ring

/-- Differentiating area squared avoids any stronger regularity assumption. -/
theorem D_area (p : M) (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    D I b c i (area F b c) p =
      area F b c p * (gamma F b c 0 i 0 p + gamma F b c 1 i 1 p) := by
  have he : (fun q ↦ area F b c q * area F b c q) =ᶠ[𝓝 p]
      (fun q ↦ (gram F b c q).det) := by
    filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
    simpa only [pow_two] using area_sq F b c q hq
  have hd := ChartDirectionalDerivative.congr I b c he i
  have ha := (contMDiffAt_area F b c p hp).mdifferentiableAt (by norm_num)
  rw [ChartDirectionalDerivative.mul I b c ha ha, D_det F b c p hp,
    ← area_sq F b c p hp] at hd
  have hpos := area_pos F b c p hp
  nlinarith only [hd, hpos]

/-- The area-weighted inverse of the original induced metric. -/
def fluxCoeff (j k : Fin 2) (p : M) : ℝ :=
  area F b c p * (gram F b c p)⁻¹ j k

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- Its adjugate expression is an identity for the actual metric inverse. -/
theorem fluxCoeff_eq_adjugate_div (p : M) (hp : p ∈ (chartAt H c).source)
    (j k : Fin 2) :
    fluxCoeff F b c j k p = (gram F b c p).adjugate j k / area F b c p := by
  have ha := (area_pos F b c p hp).ne'
  rw [fluxCoeff, Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← area_sq F b c p hp]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- C1 of every divergence coefficient follows already from C2 of the immersion. -/
theorem contMDiffAt_fluxCoeff (p : M) (hp : p ∈ (chartAt H c).source)
    (j k : Fin 2) : ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fluxCoeff F b c j k) p := by
  have hadj : ContMDiffAt I 𝓘(ℝ, ℝ) 1
      (fun q ↦ (gram F b c q).adjugate j k) p := by
    fin_cases j <;> fin_cases k <;> simp only [Matrix.adjugate_fin_two, gram]
    · exact contMDiffAt_metricCoeff F b c p hp 1 1
    · exact (contMDiffAt_metricCoeff F b c p hp 0 1).neg
    · exact (contMDiffAt_metricCoeff F b c p hp 1 0).neg
    · exact contMDiffAt_metricCoeff F b c p hp 0 0
  apply (hadj.div₀ (contMDiffAt_area F b c p hp) (area_pos F b c p hp).ne').congr_of_eventuallyEq
  filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
  exact fluxCoeff_eq_adjugate_div F b c q hq j k

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
theorem area_mul_fluxCoeff (p : M) (hp : p ∈ (chartAt H c).source) (j k : Fin 2) :
    area F b c p * fluxCoeff F b c j k p = (gram F b c p).adjugate j k := by
  have ha := (area_pos F b c p hp).ne'
  rw [fluxCoeff_eq_adjugate_div F b c p hp]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- A differentiated product identity for the actual inverse-metric coefficients. -/
theorem area_mul_D_fluxCoeff (p : M) (hp : p ∈ (chartAt H c).source)
    (i j k : Fin 2) :
    area F b c p * D I b c i (fluxCoeff F b c j k) p =
      D I b c i (fun q ↦ (gram F b c q).adjugate j k) p -
        D I b c i (area F b c) p * fluxCoeff F b c j k p := by
  have he : (fun q ↦ area F b c q * fluxCoeff F b c j k q) =ᶠ[𝓝 p]
      (fun q ↦ (gram F b c q).adjugate j k) := by
    filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
    exact area_mul_fluxCoeff F b c q hq j k
  have hd := ChartDirectionalDerivative.congr I b c he i
  rw [ChartDirectionalDerivative.mul I b c
    ((contMDiffAt_area F b c p hp).mdifferentiableAt (by norm_num))
    ((contMDiffAt_fluxCoeff F b c p hp j k).mdifferentiableAt (by norm_num))] at hd
  linarith only [hd]

/-- The adjugate derivative is determined by the actual metric compatibility equation. -/
theorem D_adjugate (p : M) (hp : p ∈ (chartAt H c).source) (i j k : Fin 2) :
    D I b c i (fun q ↦ (gram F b c q).adjugate j k) p =
      2 * (gamma F b c 0 i 0 p + gamma F b c 1 i 1 p) * (gram F b c p).adjugate j k -
        (∑ l, gamma F b c j i l p * (gram F b c p).adjugate l k) -
        ∑ l, gamma F b c k i l p * (gram F b c p).adjugate j l := by
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, Matrix.adjugate_fin_two, gram, ChartDirectionalDerivative.neg] <;>
    simp only [D, mvfderiv_metricCoeff F b c p hp,
      Fin.sum_univ_two, metricCoeff_symm F b c p 1 0] <;> ring

/-- The inverse-metric flux derivative is derived, not required as an input. -/
theorem D_fluxCoeff (p : M) (hp : p ∈ (chartAt H c).source) (i j k : Fin 2) :
    D I b c i (fluxCoeff F b c j k) p =
      (gamma F b c 0 i 0 p + gamma F b c 1 i 1 p) * fluxCoeff F b c j k p -
        (∑ l, gamma F b c j i l p * fluxCoeff F b c l k p) -
        ∑ l, gamma F b c k i l p * fluxCoeff F b c j l p := by
  apply mul_left_cancel₀ (area_pos F b c p hp).ne'
  rw [area_mul_D_fluxCoeff F b c p hp, D_adjugate F b c p hp, D_area F b c p hp]
  simp only [← area_mul_fluxCoeff F b c p hp, Fin.sum_univ_two]
  ring

/-- Torsion freedom cancels the connection trace in the contracted divergence. -/
theorem divergence_fluxCoeff (p : M) (hp : p ∈ (chartAt H c).source) (j : Fin 2) :
    (∑ i, D I b c i (fluxCoeff F b c i j) p) =
      -(∑ i, ∑ k, fluxCoeff F b c i k p * gamma F b c j i k p) := by
  simp only [D_fluxCoeff F b c p hp, Fin.sum_univ_two,
    gamma_symm F b c p hp 0 1 0, gamma_symm F b c p hp 1 1 0]
  ring

/-- The same identity in genuine fixed-chart partial derivatives, valid also on the boundary. -/
theorem divergence_fluxCoeff_chart (p : M) (hp : p ∈ (chartAt H c).source) (j : Fin 2) :
    (∑ i, fderivWithin ℝ ((fluxCoeff F b c i j) ∘ (extChartAt I c).symm)
      (range I) (extChartAt I c p) (b i)) =
      -(∑ i, ∑ k, fluxCoeff F b c i k p * gamma F b c j i k p) := by
  have hd (i : Fin 2) := eq_fderivWithin I b c hp
    ((contMDiffAt_fluxCoeff F b c p hp i j).mdifferentiableAt (by norm_num)) i
  simpa only [hd] using divergence_fluxCoeff F b c p hp j

end SteklovLean.ImmersionFluxDerivatives

/-- info: 'SteklovLean.ImmersionFluxDerivatives.D_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.D_det

/-- info: 'SteklovLean.ImmersionFluxDerivatives.D_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.D_area

/-- info: 'SteklovLean.ImmersionFluxDerivatives.fluxCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.fluxCoeff

/-- info: 'SteklovLean.ImmersionFluxDerivatives.fluxCoeff_eq_adjugate_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.fluxCoeff_eq_adjugate_div

/-- info: 'SteklovLean.ImmersionFluxDerivatives.contMDiffAt_fluxCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.contMDiffAt_fluxCoeff

/-- info: 'SteklovLean.ImmersionFluxDerivatives.area_mul_fluxCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.area_mul_fluxCoeff

/-- info: 'SteklovLean.ImmersionFluxDerivatives.area_mul_D_fluxCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.area_mul_D_fluxCoeff

/-- info: 'SteklovLean.ImmersionFluxDerivatives.D_adjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.D_adjugate

/-- info: 'SteklovLean.ImmersionFluxDerivatives.D_fluxCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.D_fluxCoeff

/-- info: 'SteklovLean.ImmersionFluxDerivatives.divergence_fluxCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.divergence_fluxCoeff

/-- info: 'SteklovLean.ImmersionFluxDerivatives.divergence_fluxCoeff_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDerivatives.divergence_fluxCoeff_chart
