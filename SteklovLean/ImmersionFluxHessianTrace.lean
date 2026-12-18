module

public import SteklovLean.ImmersionChartFlux
public import SteklovLean.ChoiceFreeWeakHessianTrace
public import SteklovLean.InvariantWeakLaplacian

@[expose] public section

/-! # The flux inverse matrix is the original Hessian-contraction inverse
All conclusions install the actual induced metric. The pre-existing Gram
operator and weak Hessian trace are retained and identified with the matrix
whose normal row supplies the boundary flux.
-/
noncomputable section
open Bundle Manifold Set Module Function
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ImmersionFluxHessianTrace
open ImmersionCoordinates ImmersionPullbackMetric
open GenuineWeakW22 ChoiceFreeWeakHessianTrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E)

omit [FiniteDimensional ℝ E] in
/-- The original coordinate Gram operator is multiplication by the actual induced matrix. -/
theorem gramOp_apply (c p : M) (v : Fin 2 → ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    RiemannianGradient.gramOp (trivializationAt E (TangentSpace I) c) b p v =
      (ImmersionChartFlux.gram F b c p).mulVec v := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  funext i
  rw [RiemannianGradient.gramOp_apply]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Inversion gives exactly the same coordinate operation on every valid chart point. -/
theorem inverse_gramOp_apply (c p : M) (hp : p ∈ (chartAt H c).source) (v : Fin 2 → ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    Ring.inverse (RiemannianGradient.gramOp (trivializationAt E (TangentSpace I) c) b p) v =
      (ImmersionChartFlux.gram F b c p)⁻¹.mulVec v := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let G := RiemannianGradient.gramOp (trivializationAt E (TangentSpace I) c) b p
  have hG : IsUnit G := RiemannianGradient.isUnit_gramOp _ b (by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp)
  have hdet : IsUnit (ImmersionChartFlux.gram F b c p).det :=
    isUnit_iff_ne_zero.mpr (ImmersionChartFlux.det_gram_pos F b c p hp).ne'
  have hi : Injective (ImmersionChartFlux.gram F b c p).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr hdet)
  apply hi
  rw [← gramOp_apply F b c p, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  change G (Ring.inverse G v) = v
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hG]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Each coefficient in the existing inverse-Gram Hessian formula is this matrix entry. -/
theorem inverseGramEntry_eq (c p : M) (hp : p ∈ (chartAt H c).source) (i j : Fin 2) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    IntrinsicChartNorm.inverseGramEntry (trivializationAt E (TangentSpace I) c) b p i j =
      (ImmersionChartFlux.gram F b c p)⁻¹ i j := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change (Ring.inverse (RiemannianGradient.gramOp (trivializationAt E (TangentSpace I) c) b p)
    (Pi.single j 1)) i = _
  rw [inverse_gramOp_apply F b c p hp]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- The original weak Hessian contraction uses the same inverse matrix as the flux.
No equation for a harmonic function or Green identity is assumed. -/
theorem atlasHessianTrace_eq (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (n : ℕ) (p : M) (hp : p ∈ A.patch n) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    atlasHessianTrace I b A u n p =
      ∑ i, ∑ j, (ImmersionChartFlux.gram F b (A.centres n) p)⁻¹ i j * u.hessianCoeff n i j p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change (∑ i, (Ring.inverse
    (RiemannianGradient.gramOp (trivializationAt E (TangentSpace I) (A.centres n)) b p)
      (fun j ↦ u.hessianCoeff n i j p)) i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [inverse_gramOp_apply F b (A.centres n) p
    (by simpa only [extChartAt_source] using A.patch_subset_source n hp)]
  rfl

variable [IsManifold I ∞ M]

/-- Every original invariant weak Hessian has this matrix contraction almost everywhere.
Its compatibility reading is taken from the original carrier, not added as an input. -/
theorem weakIntrinsicHessianTrace_ae_eq (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u : InvariantWeakW22.InvariantWeakW22T I μ b rho δ hE A,
      IntrinsicHessianTrace.weakIntrinsicHessianTrace I A (InvariantWeakW22.InvariantWeakW22T.raw I μ b u)
        =ᵐ[(MS.mu2 I μ b rho δ).restrict (A.patch n)]
      fun p ↦ ∑ i, ∑ j, (ImmersionChartFlux.gram F b (A.centres n) p)⁻¹ i j *
        (InvariantWeakW22.InvariantWeakW22T.raw I μ b u).hessianCoeff n i j p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro u
  have he := weakIntrinsicHessianTrace_ae_eq_atlasTrace I b (MS.mu2 I μ b rho δ) A
    (InvariantWeakW22.InvariantWeakW22T.raw I μ b u) n
    (InvariantWeakW22.InvariantWeakW22T.data I μ b u).hessian_chart_reading
  filter_upwards [he, MeasureTheory.ae_restrict_mem (μ := MS.mu2 I μ b rho δ)
    (A.patch_measurable n)] with p hp hpA
  exact hp.trans (atlasHessianTrace_eq F b A _ n p hpA)

end SteklovLean.ImmersionFluxHessianTrace

/-- info: 'SteklovLean.ImmersionFluxHessianTrace.gramOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxHessianTrace.gramOp_apply

/-- info: 'SteklovLean.ImmersionFluxHessianTrace.inverse_gramOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxHessianTrace.inverse_gramOp_apply

/-- info: 'SteklovLean.ImmersionFluxHessianTrace.inverseGramEntry_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxHessianTrace.inverseGramEntry_eq

/-- info: 'SteklovLean.ImmersionFluxHessianTrace.atlasHessianTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxHessianTrace.atlasHessianTrace_eq

/-- info: 'SteklovLean.ImmersionFluxHessianTrace.weakIntrinsicHessianTrace_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxHessianTrace.weakIntrinsicHessianTrace_ae_eq
