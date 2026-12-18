module

public import SteklovLean.ImmersionChartFluxCalculus
public import SteklovLean.ImmersionFluxHessianTrace
public import SteklovLean.CoordinateWeakSecondDerivatives
public import SteklovLean.CoordinateWeakHessianTrace

@[expose] public section

/-! # Divergence-free chart flux of actual minimal ambient coordinates

The scalar is the restriction of an ambient coordinate of the original C2
immersion. The coefficients are its induced area-weighted inverse metric.
Minimality, rather than a supplied divergence equation, makes this C1 flux
divergence-free on the honest open chart test domain.
-/

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.MinimalCoordinateChartFlux
open ImmersionCoordinates ImmersionPullbackMetric ImmersionChartFlux
open ImmersionFluxDerivatives ImmersionChartFluxCalculus ImmersionMetricDerivatives
open CoordinateWeakD2 CoordinateWeakSecondDerivatives ClosableManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- The genuine area-weighted coordinate flux in an arbitrary chart basis. -/
def coordinateFlux (a : Fin 3) (i : Fin 2) (z : E) : ℝ :=
  ∑ j, fluxCoeff F b c i j ((extChartAt I c).symm z) *
    fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b j)

omit [T2Space M] in
/-- Only C2 regularity of the immersion is used to obtain C1 flux. -/
theorem contDiffOn_coordinateFlux (a : Fin 3) (i : Fin 2) :
    ContDiffOn ℝ 1 (coordinateFlux F b c a i) (chartU I c) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hf : ContDiffOn ℝ 2 (chartRep I c (F.immersionCoordinate a)) (chartU I c) :=
    fun z hz ↦ (contDiffAt_coordinate_chartRep F a c hz).contDiffWithinAt
  have hd := hf.fderiv_of_isOpen (isOpen_chartU I c) (m := 1) (by norm_num)
  apply ContDiffOn.sum
  intro j _
  exact (contDiffOn_fluxCoeff F b c i j).mul (hd.clm_apply contDiffOn_const)

private theorem second_eq (a : Fin 3) {z : E} (hz : z ∈ chartU I c) (i j : Fin 2) :
    fderiv ℝ (fun w ↦ fderiv ℝ (chartRep I c (F.immersionCoordinate a)) w (b j)) z (b i) =
      coordinateChartTensor F a c ((extChartAt I c).symm z) (b j) (b i) +
        ∑ k, gamma F b c k j i ((extChartAt I c).symm z) *
          fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b k) := by
  rw [← coordinateChartRawSecond_comp_symm_eq_fderiv F a c hz]
  simp only [coordinateChartRawSecond, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.postcomp_apply, coordinateChartFirst_comp_symm F a c hz]
  congr 1
  rw [← b.sum_repr (InducedLeviChristoffelTransition.inducedLeviChristoffel F c
    ((extChartAt I c).symm z) (b j) (b i))]
  simp only [map_sum, map_smul, smul_eq_mul, gamma]

/-- The ordinary divergence is exactly the induced area times the intrinsic
coordinate Hessian trace. This intermediate formula retains the original tensor. -/
theorem divergence_eq_contraction (a : Fin 3) {z : E} (hz : z ∈ chartU I c) :
    (∑ i, fderiv ℝ (coordinateFlux F b c a i) z (b i)) =
      ∑ i, ∑ j, fluxCoeff F b c i j ((extChartAt I c).symm z) *
        coordinateChartTensor F a c ((extChartAt I c).symm z) (b j) (b i) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hf := contDiffAt_coordinate_chartRep F a c hz
  have hd (j : Fin 2) : DifferentiableAt ℝ
      (fun w ↦ fderiv ℝ (chartRep I c (F.immersionCoordinate a)) w (b j)) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      |>.clm_apply (differentiableAt_const _)
  have hA (i j : Fin 2) :=
    ((contDiffOn_fluxCoeff F b c i j).contDiffAt ((isOpen_chartU I c).mem_nhds hz)).differentiableAt
      (by norm_num)
  have hprod (i : Fin 2) : fderiv ℝ (coordinateFlux F b c a i) z (b i) =
      ∑ j, (fderiv ℝ ((fluxCoeff F b c i j) ∘ (extChartAt I c).symm) z (b i) *
          fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b j) +
        fluxCoeff F b c i j ((extChartAt I c).symm z) *
          fderiv ℝ (fun w ↦ fderiv ℝ (chartRep I c (F.immersionCoordinate a)) w (b j)) z (b i)) := by
    unfold coordinateFlux
    have hs := fderiv_fun_sum (u := Finset.univ) (fun j _ ↦ (hA i j).mul (hd j))
    dsimp only [Pi.mul_apply, Function.comp_apply] at hs
    rw [hs]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_mul (hA i j) (hd j)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Function.comp_apply]
    ring
  simp_rw [hprod, second_eq F b c a hz]
  have h0 := divergence_fluxCoeff_interior F b c hz 0
  have h1 := divergence_fluxCoeff_interior F b c hz 1
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  simp only [Fin.sum_univ_two] at h0 h1 ⊢
  simp only [gamma_symm F b c _ hp 0 1 0, gamma_symm F b c _ hp 1 1 0] at h0 h1 ⊢
  linear_combination
    (fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 0)) * h0 +
    (fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 1)) * h1

/-- Minimality forces zero divergence for every original ambient coordinate. -/
theorem divergence_eq_zero (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (a : Fin 3) {z : E} (hz : z ∈ chartU I c) :
    (∑ i, fderiv ℝ (coordinateFlux F b c a i) z (b i)) = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let p := (extChartAt I c).symm z
  let : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  let : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  have hp : p ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  have ht := IntrinsicChartNorm.inverseGram_trace_eq_intrinsicTrace
    (trivializationAt E (TangentSpace I) c) b
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hp)
    (coordinateIntrinsicHessian F a p)
  simp_rw [ImmersionFluxHessianTrace.inverse_gramOp_apply F b c p hp] at ht
  have hztrace := CoordinateWeakHessianTrace.pullbackIntrinsicHessianTrace_coordinate_eq_zero_of_minimal
    I F hE hminimal a p
  change IntrinsicHessianTrace.intrinsicTrace (coordinateIntrinsicHessian F a p) = 0 at hztrace
  rw [hztrace] at ht
  rw [divergence_eq_contraction F b c a hz]
  change (∑ i, ∑ j, (area F b c p * (gram F b c p)⁻¹ i j) *
    coordinateIntrinsicHessian F a p (chartFrameFib I c p (b j))
      (chartFrameFib I c p (b i))) = 0
  simp_rw [coordinateIntrinsicHessian_symm F a p]
  rw [show (0 : ℝ) = area F b c p * 0 by ring, ← ht]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, chartFrameFib,
    chartFrame_eq_symmL I hp, RiemannianGradient.frame]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc]
  rfl

end SteklovLean.MinimalCoordinateChartFlux

/-- info: 'SteklovLean.MinimalCoordinateChartFlux.coordinateFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalCoordinateChartFlux.coordinateFlux

/-- info: 'SteklovLean.MinimalCoordinateChartFlux.contDiffOn_coordinateFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalCoordinateChartFlux.contDiffOn_coordinateFlux

/-- info: 'SteklovLean.MinimalCoordinateChartFlux.divergence_eq_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalCoordinateChartFlux.divergence_eq_contraction

/-- info: 'SteklovLean.MinimalCoordinateChartFlux.divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalCoordinateChartFlux.divergence_eq_zero
