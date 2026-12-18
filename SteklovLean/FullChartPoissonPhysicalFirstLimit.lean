module

public import SteklovLean.FullChartPoissonFirstFamilyConvergence
public import SteklovLean.InvariantWeakPhysicalFirstLimit
public import SteklovLean.SmoothCompactInducedHessianSub

@[expose] public section

/-! # The physical H1/2 estimate for the actual weak Poisson limit -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartPoissonPhysicalFirstLimit
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartAffineWeakJet FullChartBoundaryPartition FullChartH32PoissonApproximation
open FullChartH32PoissonPlateauPush FullChartPoissonCarrierCoordinateJet
open FullChartPoissonCarrierCauchy FullChartPoissonFiniteTrace
open FullChartPoissonFirstFamilyConvergence
open FiniteCircleSobolevSynthesis FullChartPhysicalSobolevSpace
open SmoothCompactInducedHessianFields SmoothCompactInducedHessianSub

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)
abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

theorem finitePoissonScalar_compactSupport (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    HasCompactSupport (finitePoissonScalar e C P Q R a ha scale g N) :=
  HasCompactSupport.finset_sum (fun i _ ↦
    surfacePlateauLocalPoisson_compactSupport e C P Q R (ha i) scale g N i)

/-- The fixed finite union of patch cores supports every scalar approximation. -/
theorem finitePoissonScalar_tsupport (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    tsupport (finitePoissonScalar e C P Q R a ha scale g N) ⊆ ⋃ i, (P i).core := by
  apply closure_minimal ?_ (isCompact_iUnion (fun i ↦ (P i).compact_core)).isClosed
  intro p hp
  by_contra hK
  apply hp
  change (∑ i, surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i) p = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  exact hK (mem_iUnion.mpr ⟨i, (P i).region_subset_core
    (surfacePlateauLocalPoisson_support e C P Q R (ha i) scale g N i hs)⟩)

/-- The sharper support statement needed for global Green: the finite sum is
still supported in the union of the open boundary-patch regions.  This does
not follow by closing the pointwise support inside that open union; it follows
instead from the finite-union estimate for topological supports. -/
theorem finitePoissonScalar_tsupport_region (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    tsupport (finitePoissonScalar e C P Q R a ha scale g N) ⊆ ⋃ i, (P i).region := by
  classical
  unfold finitePoissonScalar
  refine Finset.sum_induction
    (fun i ↦ surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i)
    (fun f ↦ tsupport f ⊆ ⋃ i, (P i).region) ?_ ?_ ?_
  · intro f₁ f₂ h₁ h₂
    exact (tsupport_add f₁ f₂).trans (union_subset h₁ h₂)
  · simpa only [tsupport_zero] using (empty_subset (⋃ i, (P i).region))
  · intro i _hi
    exact (surfacePlateauLocalPoisson_support e C P Q R
      (ha i) scale g N i).trans (subset_iUnion (fun j ↦ (P j).region) i)

set_option maxHeartbeats 10000000 in
/-- The finite compatible sum stores the genuine differential of its literal
smooth scalar. This identification is made before taking a weak limit. -/
theorem raw_poissonCarrierSum_gradient (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e)
      (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N).1).gradient =
        fun p ↦ mvfderiv (I e) (finitePoissonScalar e C P Q R a ha scale g N) p := by
  intro metric instMetric instContinuous
  let f := fun i ↦ surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i
  let fs := finitePoissonScalar e C P Q R a ha scale g N
  have hfs := finitePoissonScalar_contMDiff e C P Q R a ha scale g N
  have hfsc := finitePoissonScalar_compactSupport e C P Q R a ha scale g N
  have hsum : (fun p ↦ ∑ i, f i p) = fs := by
    funext p
    exact (Finset.sum_apply p Finset.univ f).symm
  have hs : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 (fun p ↦ ∑ i, f i p) := by
    rw [hsum]
    exact hfs
  have hsc : HasCompactSupport (fun p ↦ ∑ i, f i p) := by rw [hsum]; exact hfsc
  have H := ofSmoothCompact_finset_sum (I e) μ (halfSpaceBasis e) rho δ hE hrho hpos F
    (C.fullAtlas (I e)) Finset.univ f
    (fun i ↦ surfacePlateauLocalPoisson_contMDiff e C P Q R (ha i) scale g N i)
    (fun i ↦ surfacePlateauLocalPoisson_compactSupport e C P Q R (ha i) scale g N i) hs hsc
  have H' := ofSmoothCompact_congr (I e) μ (halfSpaceBasis e) rho δ hE hrho hpos F
    (C.fullAtlas (I e)) (fun p ↦ ∑ i, f i p) fs hs hfs hsc hfsc hsum
  have he : poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N =
      ofSmoothCompact (I e) (halfSpaceBasis e) μ rho δ hE hrho hpos F
        (C.fullAtlas (I e)) fs hfs hfsc := H.trans H'
  rw [he]
  rfl

set_option maxHeartbeats 10000000 in
/-- The actual weak W22 limit has a global physical L2 scalar and covector
bounded at H1/2 boundary scale, and both vanish off the fixed compact union a.e. -/
theorem exists_limit_physical_first_bound {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ B : ℝ, 0 ≤ B ∧
      ∀ g : Data r (3 / 2),
        let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
        let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := ⟨metric.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let ν := Pointwise.riemannianMeasure (M := M) (I e) μ (halfSpaceBasis e)
        ∃ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
          let q := InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1
          Tendsto (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g) atTop (𝓝 u) ∧
          MemLp q.fn 2 ν ∧ MemLp (invariantGradientNorm (I e) q) 2 ν ∧
          weakLpTerm q.fn ν + weakLpTerm (invariantGradientNorm (I e) q) ν ≤
            B * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ∧
          ∀ᵐ p ∂ν, p ∉ ⋃ i, (P i).core → q.fn p = 0 ∧ q.gradient p = 0 := by
  obtain ⟨a, ha, B, hB, hlim⟩ :=
    exists_limit_with_first_bound e μ C F rho δ hE hrho hpos P Q R hscale
  refine ⟨a, ha, 2 * B, mul_nonneg (by norm_num) hB, fun g ↦ ?_⟩
  intro metric instMetric instContinuous ν
  let : IsContMDiffRiemannianBundle (I e) 1 E (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_riemannianMeasure (I e) μ (halfSpaceBasis e)
  obtain ⟨u, hu, hbound⟩ := hlim g
  let U := fun N ↦ poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N
  let f := fun N ↦ finitePoissonScalar e C P Q R a ha scale g N
  have hv (N : ℕ) : (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) (U N).1).fn = f N :=
    raw_poissonCarrierSum_fn e μ C F rho δ hE hrho hpos P Q R a ha scale g N
  have hg (N : ℕ) : (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) (U N).1).gradient =
      fun p ↦ mvfderiv (I e) (f N) p :=
    raw_poissonCarrierSum_gradient e μ C F rho δ hE hrho hpos P Q R a ha scale g N
  have hgn (N : ℕ) : invariantGradientNorm (I e)
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) (U N).1) = Pointwise.dfNorm (I e) (f N) := by
    funext p
    change ‖(InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) (U N).1).gradient p‖ = _
    rw [hg]
    rfl
  have hf (N : ℕ) : ContMDiff (I e) 𝓘(ℝ, ℝ) 1 (f N) :=
    (finitePoissonScalar_contMDiff e C P Q R a ha scale g N).of_le (by norm_num)
  have hfc (N : ℕ) : HasCompactSupport (f N) :=
    finitePoissonScalar_compactSupport e C P Q R a ha scale g N
  have hU : Tendsto (fun N ↦ (U N).1) atTop (𝓝 u.1) :=
    (compatibleSubmodule (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE).subtypeL.continuous.tendsto u |>.comp hu
  have hvM (N : ℕ) : MemLp (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) (U N).1).fn 2 ν := by
    rw [hv]
    exact (hf N).continuous.memLp_of_hasCompactSupport (hfc N)
  have hgM (N : ℕ) : MemLp (invariantGradientNorm (I e)
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) (U N).1)) 2 ν := by
    rw [hgn]
    exact (ContGrad.continuous_dfNorm_of_contMDiff (I e) (hf N)).memLp_of_hasCompactSupport
      (ContGrad.hasCompactSupport_dfNorm (I e) (hfc N))
  have hb (N : ℕ) : weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) (U N).1).fn ν +
      weakLpTerm (invariantGradientNorm (I e)
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) (U N).1)) ν ≤
      B * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ := by
    rw [hv, hgn]
    exact hbound N
  obtain ⟨hvm, hgm, hb⟩ := InvariantWeakPhysicalFirstLimit.physical_memLp_and_bound
    (I e) μ (halfSpaceBasis e) hrho.measurable hpos hU hvM hgM
    (mul_nonneg hB (norm_nonneg _)) hb
  refine ⟨u, hu, hvm, hgm, hb.trans_eq (by ring), ?_⟩
  apply InvariantWeakPhysicalFirstLimit.ae_zero_off (I e) μ (halfSpaceBasis e)
    hrho.measurable hpos hU
  · intro N
    apply Eventually.of_forall
    intro p hp
    rw [hv]
    exact image_eq_zero_of_notMem_tsupport
      (fun hs ↦ hp (finitePoissonScalar_tsupport e C P Q R a ha scale g N hs))
  · intro N
    apply Eventually.of_forall
    intro p hp
    rw [hg]
    have hnot : p ∉ tsupport (f N) :=
      fun hs ↦ hp (finitePoissonScalar_tsupport e C P Q R a ha scale g N hs)
    apply ContinuousLinearMap.ext
    intro v
    rw [ContGrad.mvfderiv_eq_inner_grad, ContGrad.grad_eq_zero_of_notMem_tsupport (I e) hnot]
    simp

end SteklovLean.FullChartPoissonPhysicalFirstLimit

section AxiomCheck

/-- info: 'SteklovLean.FullChartPoissonPhysicalFirstLimit.finitePoissonScalar_compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonPhysicalFirstLimit.finitePoissonScalar_compactSupport

/-- info: 'SteklovLean.FullChartPoissonPhysicalFirstLimit.finitePoissonScalar_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonPhysicalFirstLimit.finitePoissonScalar_tsupport

/-- info: 'SteklovLean.FullChartPoissonPhysicalFirstLimit.raw_poissonCarrierSum_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonPhysicalFirstLimit.raw_poissonCarrierSum_gradient

/-- info: 'SteklovLean.FullChartPoissonPhysicalFirstLimit.exists_limit_physical_first_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonPhysicalFirstLimit.exists_limit_physical_first_bound

end AxiomCheck
