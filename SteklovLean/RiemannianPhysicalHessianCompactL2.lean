module

public import SteklovLean.RiemannianPhysicalHessianNormMeasurable
public import SteklovLean.RiemannianCompactChartPhysicalL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Topology Manifold BigOperators
namespace SteklovLean.RiemannianPhysicalHessianCompactL2
open ImmersionCoordinates ImmersionPullbackMetric InducedCorrectedHessianBundle
open WeakCorrectedHessianGluing RiemannianGradient
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

set_option maxHeartbeats 800000 in
/-- The physical Hilbert-Schmidt reading of a model L2 tensor is L2 on any
compact in the full chart target, including boundary, without a centre-neighborhood premise. -/
theorem model_reading (μ : Measure E)
    (b : Basis (Fin 2) ℝ E) (hE : finrank ℝ E = 2) (c : M)
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) (hB : MemLp B 2 (μ.restrict K)) :
    MemLp (fun y ↦ intrinsicHessianHilbertSchmidtNorm (I := I) hE
      (fun p ↦ GenuineWeakW22.chartCovariant2 I c p (B y)) ((extChartAt I c).symm y)) 2 (μ.restrict K) := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
  let τ := trivializationAt E (TangentSpace I (M := M)) c
  let v := fun i y ↦ ((tangentCoordChange I ((extChartAt I c).symm y) c
      ((extChartAt I c).symm y)).comp
      (tangentModelEquiv (I := I) ((extChartAt I c).symm y)).toContinuousLinearMap)
        (gramSchmidtFrameFin2 τ b i ((extChartAt I c).symm y))
  have hv (i : Fin 2) : ContinuousOn (v i) K := by
    apply ((RiemannianPhysicalHessianNormMeasurable.frame_coordinates I b c i).mono hKT).congr
    intro y hy
    dsimp only [v, τ]
    symm
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core]
    rfl
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hv 0)
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hv 1)
  let C := max 1 (max C0 C1)
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hbound (i : Fin 2) (y : E) (hy : y ∈ K) : ‖v i y‖ ≤ C := by
    fin_cases i
    · exact (hC0 y hy).trans ((le_max_left C0 C1).trans (le_max_right 1 _))
    · exact (hC1 y hy).trans ((le_max_right C0 C1).trans (le_max_right 1 _))
  apply hB.norm.of_le_mul
    (RiemannianPhysicalHessianNormMeasurable.model_reading I μ b hE c B hK.measurableSet hKT hB.aestronglyMeasurable)
    (c := 2 * C ^ 2)
  apply ae_restrict_of_forall_mem hK.measurableSet
  intro y hy
  have hn : 0 ≤ intrinsicHessianHilbertSchmidtNorm (I := I) hE
    (fun p ↦ GenuineWeakW22.chartCovariant2 I c p (B y)) ((extChartAt I c).symm y) := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hn, norm_norm]
  have hp : (extChartAt I c).symm y ∈ τ.baseSet := by
    change (extChartAt I c).symm y ∈ (chartAt H c).source
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
  rw [intrinsicHessianHilbertSchmidtNorm_eq_frame hE _ _
    (gramSchmidtOrthonormalBasisFin2 τ b hp)]
  simp only [gramSchmidtOrthonormalBasisFin2_apply, GenuineWeakW22.chartCovariant2]
  change Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (B y (v i y) (v j y))^2) ≤ _
  have hb (i j : Fin 2) : ‖B y (v i y) (v j y)‖ ≤ ‖B y‖*C ^ 2 := by
    calc
      _ ≤ ‖B y‖*‖v i y‖*‖v j y‖ := (B y).le_opNorm₂ _ _
      _ ≤ ‖B y‖*C*C := by gcongr; exact hbound _ y hy; exact hbound _ y hy
      _ = _ := by ring
  have hsq (i j : Fin 2) : (B y (v i y) (v j y))^2 ≤ (‖B y‖*C ^ 2)^2 := by
    have hh := hb i j
    rw [Real.norm_eq_abs] at hh
    nlinarith [sq_abs (B y (v i y) (v j y)), abs_nonneg (B y (v i y) (v j y))]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hsq i j))
  simp only [Fin.sum_univ_two] at hh ⊢
  nlinarith

/-- A model tensor L2 on a full chart compact yields its actual physical
Hilbert-Schmidt norm in Riemannian L2 on the entire physical inverse compact. -/
theorem physical (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (hE : finrank ℝ E = 2) (c : M)
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) (hB : MemLp B 2 (μ.restrict K)) :
    let A := fun p ↦ GenuineWeakW22.chartCovariant2 I c p (B (extChartAt I c p))
    MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE A) 2
      ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K)) := by
  intro A
  apply RiemannianCompactChartPhysicalL2.transfer I μ b c _ hK hKT (fun _ _ ↦ Real.sqrt_nonneg _)
  apply (model_reading I μ b hE c B hK hKT hB).ae_eq
  apply ae_restrict_of_forall_mem hK.measurableSet
  intro y hy
  unfold intrinsicHessianHilbertSchmidtNorm
  dsimp only [A]
  rw [(extChartAt I c).right_inv (hKT hy)]

end SteklovLean.RiemannianPhysicalHessianCompactL2

/-- info: 'SteklovLean.RiemannianPhysicalHessianCompactL2.model_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHessianCompactL2.model_reading

/-- info: 'SteklovLean.RiemannianPhysicalHessianCompactL2.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHessianCompactL2.physical
