module

public import SteklovLean.RiemannianChristoffelIdentification
public import SteklovLean.RiemannianFluxRegularity

@[expose] public section

/-! # Derivatives of the intrinsic inverse-metric flux

This is the immersion-free counterpart of `ImmersionFluxDerivatives`.
The explicit Koszul coefficients have already been identified with the
constructed Levi--Civita connection on the chart interior.
-/

noncomputable section

open Bundle Manifold Set Filter Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianFluxDerivatives

open ChartDirectionalDerivative RiemannianChartArea RiemannianChartFlux
open RiemannianMetricChristoffel
open InducedLeviChristoffelTransition ImmersionChartConormal

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- The displayed metric derivative is the manifold derivative of the same
Gram coefficient along the corresponding chart axis. -/
theorem D_chartGram (p : M) (hp : p ∈ (chartAt H c).source)
    (hy : extChartAt I c p ∈ ClosableManifold.chartU I c) (i j k : Fin 2) :
    D I b c i (fun q ↦ chartGram I b c q j k) p =
      metricDerivative I b c p i j k := by
  rw [RiemannianChristoffelIdentification.metricDerivative_eq_mvfderiv_inner
    I b c p hp hy i j k]
  have he : (fun q ↦ chartGram I b c q j k) =ᶠ[𝓝 p]
      (fun q ↦ inner ℝ
        (chartConstantField (I := I) c (b j) q)
        (chartConstantField (I := I) c (b k) q)) := by
    filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
    simp only [chartConstantField, chartGram_apply, chartFrameFib]
  unfold D
  have hd :
      mfderiv I 𝓘(ℝ, ℝ) (fun q ↦ chartGram I b c q j k) p =
        mfderiv I 𝓘(ℝ, ℝ) (fun q ↦ inner ℝ
          (chartConstantField (I := I) c (b j) q)
          (chartConstantField (I := I) c (b k) q)) p :=
    he.mfderiv_eq
  have haxis : axis b c i p = chartConstantField (I := I) c (b i) p := by
    simp only [axis, chartConstantField, chartFrameFib, chartFrame_eq_symmL I hp]
    rfl
  rw [haxis]
  exact congrArg (fun L ↦ L (chartConstantField (I := I) c (b i) p)) hd

/-- Pairing the explicit Christoffel vector with a chart-frame vector
contracts its output coordinate against the Gram matrix. -/
theorem inner_onBasis_frame (p : M) (hp : p ∈ (chartAt H c).source)
    (i j k : Fin 2) :
    inner ℝ
        (chartFrameFib I c p (onBasis I b c p i j))
        (chartFrameFib I c p (b k)) =
      ∑ l, component I b c p l i j * chartGram I b c p l k := by
  let tau := trivializationAt E (TangentSpace I (M := M)) c
  have hcf (z : E) : chartFrameFib I c p z = tau.symmL ℝ p z :=
    DFunLike.congr_fun (chartFrame_eq_symmL I hp) z
  rw [hcf]
  simp only [onBasis, map_sum, sum_inner, map_smul, real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro l _
  rw [chartGram_apply, ← hcf (b l), real_inner_comm]

/-- Metric compatibility written only with the explicit intrinsic
Christoffel components. -/
theorem metricDerivative_eq_component (p : M)
    (hp : p ∈ (chartAt H c).source)
    (hy : extChartAt I c p ∈ ClosableManifold.chartU I c) (i j k : Fin 2) :
    metricDerivative I b c p i j k =
      (∑ l, component I b c p l i j * chartGram I b c p l k) +
        ∑ l, component I b c p l i k * chartGram I b c p j l := by
  have h₁ := RiemannianChristoffelIdentification.two_mul_inner_coefficients_basis
    I b c p hp hy i j k
  have h₂ := RiemannianChristoffelIdentification.two_mul_inner_coefficients_basis
    I b c p hp hy i k j
  rw [RiemannianChristoffelIdentification.coefficients_apply_basis_eq_onBasis
      I b c p hp hy i j,
    inner_onBasis_frame I b c p hp i j k] at h₁
  rw [RiemannianChristoffelIdentification.coefficients_apply_basis_eq_onBasis
      I b c p hp hy i k,
    inner_onBasis_frame I b c p hp i k j] at h₂
  have hsym :
      (∑ l, component I b c p l i k * chartGram I b c p j l) =
        ∑ l, component I b c p l i k * chartGram I b c p l j := by
    apply Finset.sum_congr rfl
    intro l _
    rw [RiemannianChartFlux.gram_symm I b c p |>.apply j l]
  rw [hsym]
  rw [metricDerivative_symm I b c p i k j] at h₂
  linarith

/-- The determinant derivative is twice the determinant times the trace of
the intrinsic Christoffel coefficient. -/
theorem D_det (p : M) (hp : p ∈ (chartAt H c).source)
    (hy : extChartAt I c p ∈ ClosableManifold.chartU I c) (i : Fin 2) :
    D I b c i (fun q ↦ (chartGram I b c q).det) p =
      2 * (chartGram I b c p).det *
        (component I b c p 0 i 0 + component I b c p 1 i 1) := by
  have hg (j k : Fin 2) :=
    (RiemannianFluxRegularity.contMDiffAt_gram I b c p hp j k).mdifferentiableAt
      (by norm_num)
  have he : (fun q ↦ (chartGram I b c q).det) =
      (fun q ↦ chartGram I b c q 0 0 * chartGram I b c q 1 1 -
        chartGram I b c q 0 1 * chartGram I b c q 0 1) := by
    funext q
    rw [Matrix.det_fin_two, RiemannianChartFlux.gram_symm I b c q |>.apply 1 0]
  have hs := ChartDirectionalDerivative.sub I b c ((hg 0 0).mul (hg 1 1))
    ((hg 0 1).mul (hg 0 1)) i
  simp only [Pi.mul_apply] at hs
  rw [he, hs]
  change D I b c i
      (fun q ↦ chartGram I b c q 0 0 * chartGram I b c q 1 1) p -
    D I b c i (fun q ↦ chartGram I b c q 0 1 * chartGram I b c q 0 1) p = _
  rw [ChartDirectionalDerivative.mul I b c (hg 0 0) (hg 1 1),
    ChartDirectionalDerivative.mul I b c (hg 0 1) (hg 0 1)]
  simp_rw [D_chartGram I b c p hp hy]
  simp_rw [metricDerivative_eq_component I b c p hp hy]
  simp only [Fin.sum_univ_two, Matrix.det_fin_two]
  rw [RiemannianChartFlux.gram_symm I b c p |>.apply 1 0]
  ring

/-- Differentiating the square of the intrinsic area density requires only
the installed C¹ metric. -/
theorem D_area (p : M) (hp : p ∈ (chartAt H c).source)
    (hy : extChartAt I c p ∈ ClosableManifold.chartU I c) (i : Fin 2) :
    D I b c i (area I b c) p =
      area I b c p *
        (component I b c p 0 i 0 + component I b c p 1 i 1) := by
  have he : (fun q ↦ area I b c q * area I b c q) =ᶠ[𝓝 p]
      (fun q ↦ (chartGram I b c q).det) := by
    filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
    simpa only [pow_two] using RiemannianChartFlux.area_sq I b c q hq
  have hd := ChartDirectionalDerivative.congr I b c he i
  have ha := (RiemannianFluxRegularity.contMDiffAt_area I b c p hp).mdifferentiableAt
    (by norm_num)
  rw [ChartDirectionalDerivative.mul I b c ha ha,
    D_det I b c p hp hy i, ← RiemannianChartFlux.area_sq I b c p hp] at hd
  have hpos := RiemannianChartArea.area_pos I b c p hp
  nlinarith only [hd, hpos]

/-- Multiplying the intrinsic flux by the area density recovers the
adjugate Gram matrix. -/
theorem area_mul_fluxCoeff (p : M) (hp : p ∈ (chartAt H c).source)
    (j k : Fin 2) :
    area I b c p * fluxCoeff I b c j k p = (chartGram I b c p).adjugate j k := by
  have ha := (RiemannianChartArea.area_pos I b c p hp).ne'
  rw [RiemannianChartFlux.fluxCoeff_eq_adjugate_div I b c p hp]
  field_simp

/-- Differentiated product identity for the area-weighted inverse metric. -/
theorem area_mul_D_fluxCoeff (p : M) (hp : p ∈ (chartAt H c).source)
    (i j k : Fin 2) :
    area I b c p * D I b c i (fluxCoeff I b c j k) p =
      D I b c i (fun q ↦ (chartGram I b c q).adjugate j k) p -
        D I b c i (area I b c) p * fluxCoeff I b c j k p := by
  have he : (fun q ↦ area I b c q * fluxCoeff I b c j k q) =ᶠ[𝓝 p]
      (fun q ↦ (chartGram I b c q).adjugate j k) := by
    filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
    exact area_mul_fluxCoeff I b c q hq j k
  have hd := ChartDirectionalDerivative.congr I b c he i
  rw [ChartDirectionalDerivative.mul I b c
    ((RiemannianFluxRegularity.contMDiffAt_area I b c p hp).mdifferentiableAt
      (by norm_num))
    ((RiemannianFluxRegularity.contMDiffAt_fluxCoeff I b c p hp j k).mdifferentiableAt
      (by norm_num))] at hd
  linarith only [hd]

/-- Derivative of the adjugate, expressed through intrinsic Christoffel
components. -/
theorem D_adjugate (p : M) (hp : p ∈ (chartAt H c).source)
    (hy : extChartAt I c p ∈ ClosableManifold.chartU I c)
    (i j k : Fin 2) :
    D I b c i (fun q ↦ (chartGram I b c q).adjugate j k) p =
      2 * (component I b c p 0 i 0 + component I b c p 1 i 1) *
          (chartGram I b c p).adjugate j k -
        (∑ l, component I b c p j i l * (chartGram I b c p).adjugate l k) -
        ∑ l, component I b c p k i l * (chartGram I b c p).adjugate j l := by
  have hD (r s : Fin 2) :
      D I b c i (fun q ↦ chartGram I b c q r s) p =
        (∑ l, component I b c p l i r * chartGram I b c p l s) +
          ∑ l, component I b c p l i s * chartGram I b c p r l :=
    (D_chartGram I b c p hp hy i r s).trans
      (metricDerivative_eq_component I b c p hp hy i r s)
  fin_cases j <;> fin_cases k
  · simp only [Matrix.adjugate_fin_two]
    change D I b c i (fun q ↦ chartGram I b c q 1 1) p = _
    rw [hD 1 1]
    simp [Fin.sum_univ_two, Matrix.adjugate_fin_two]
    rw [RiemannianChartFlux.gram_symm I b c p |>.apply 1 0]
    ring
  · simp only [Matrix.adjugate_fin_two]
    change D I b c i (fun q ↦ -chartGram I b c q 0 1) p = _
    rw [ChartDirectionalDerivative.neg, hD 0 1]
    simp [Fin.sum_univ_two, Matrix.adjugate_fin_two]
    rw [RiemannianChartFlux.gram_symm I b c p |>.apply 1 0]
    ring
  · simp only [Matrix.adjugate_fin_two]
    change D I b c i (fun q ↦ -chartGram I b c q 1 0) p = _
    rw [ChartDirectionalDerivative.neg, hD 1 0]
    simp [Fin.sum_univ_two, Matrix.adjugate_fin_two]
    ring
  · simp only [Matrix.adjugate_fin_two]
    change D I b c i (fun q ↦ chartGram I b c q 0 0) p = _
    rw [hD 0 0]
    simp [Fin.sum_univ_two, Matrix.adjugate_fin_two]
    rw [RiemannianChartFlux.gram_symm I b c p |>.apply 1 0]
    ring

/-- Derivative of the intrinsic area-weighted inverse metric. -/
theorem D_fluxCoeff (p : M) (hp : p ∈ (chartAt H c).source)
    (hy : extChartAt I c p ∈ ClosableManifold.chartU I c)
    (i j k : Fin 2) :
    D I b c i (fluxCoeff I b c j k) p =
      (component I b c p 0 i 0 + component I b c p 1 i 1) *
          fluxCoeff I b c j k p -
        (∑ l, component I b c p j i l * fluxCoeff I b c l k p) -
        ∑ l, component I b c p k i l * fluxCoeff I b c j l p := by
  apply mul_left_cancel₀ (RiemannianChartArea.area_pos I b c p hp).ne'
  rw [area_mul_D_fluxCoeff I b c p hp,
    D_adjugate I b c p hp hy, D_area I b c p hp hy]
  simp only [← area_mul_fluxCoeff I b c p hp,
    Fin.sum_univ_two]
  ring

/-- Torsion symmetry cancels the connection trace in the contracted
divergence. -/
theorem divergence_fluxCoeff (p : M) (hp : p ∈ (chartAt H c).source)
    (hy : extChartAt I c p ∈ ClosableManifold.chartU I c) (j : Fin 2) :
    (∑ i, D I b c i (fluxCoeff I b c i j) p) =
      -(∑ i, ∑ k, fluxCoeff I b c i k p * component I b c p j i k) := by
  simp only [D_fluxCoeff I b c p hp hy, Fin.sum_univ_two,
    RiemannianMetricChristoffel.component_symm I b c p 0 1,
    RiemannianMetricChristoffel.component_symm I b c p 1 1]
  rw [RiemannianChartFlux.fluxCoeff_symm I b c p 1 0]
  ring

/-- The contracted identity in ordinary partial derivatives on the open
chart test domain. -/
theorem divergence_fluxCoeff_interior {z : E}
    (hz : z ∈ ClosableManifold.chartU I c) (j : Fin 2) :
    (∑ i, fderiv ℝ ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm) z (b i)) =
      -(∑ i, ∑ k, fluxCoeff I b c i k ((extChartAt I c).symm z) *
        component I b c ((extChartAt I c).symm z) j i k) := by
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  have hpartial (i : Fin 2) :
      fderiv ℝ ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm) z (b i) =
        D I b c i (fluxCoeff I b c i j) ((extChartAt I c).symm z) := by
    rw [ChartDirectionalDerivative.eq_fderivWithin I b c hp
      ((RiemannianFluxRegularity.contMDiffAt_fluxCoeff I b c _ hp i j).mdifferentiableAt
        (by norm_num)),
      (extChartAt I c).right_inv hz.1,
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz.2)]
  simp_rw [hpartial]
  have hy : extChartAt I c ((extChartAt I c).symm z) ∈
      ClosableManifold.chartU I c := by
    rw [(extChartAt I c).right_inv hz.1]
    exact hz
  exact divergence_fluxCoeff I b c _ hp hy j

end SteklovLean.RiemannianFluxDerivatives

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianFluxDerivatives.metricDerivative_eq_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFluxDerivatives.metricDerivative_eq_component

/-- info: 'SteklovLean.RiemannianFluxDerivatives.D_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFluxDerivatives.D_det

/-- info: 'SteklovLean.RiemannianFluxDerivatives.divergence_fluxCoeff_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFluxDerivatives.divergence_fluxCoeff_interior
