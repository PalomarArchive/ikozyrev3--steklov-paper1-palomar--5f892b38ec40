module

public import SteklovLean.FullChartPoissonFirstCoordinateEstimate
public import SteklovLean.FullChartPoissonFiniteFamilyEstimate

@[expose] public section

/-! # Physical first-order bounds for genuine finite Poisson lifts -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartPoissonFirstPhysicalEstimate
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartCompactPartition FullChartFinitePatchAdapter FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22LpExtensionOperator
open FullChartBoundaryPhysicalEstimate FullChartPoissonPhysicalEstimate
open FullChartH32PoissonPlateauPush FullChartPoissonCarrierCoordinateJet
open FullChartBoundaryPartition FullChartH32PoissonApproximation
open FiniteCircleSobolevSynthesis FullChartPhysicalSobolevSpace
open FinitePoissonClassicalJet FinitePoissonPlateauCompactEnergy
open FullChartReflectedCoordinateJetBound HalfSpacePlateauFirstEnergy
open FullChartPoissonFirstCoordinateEstimate FullChartPoissonFiniteFamilyEstimate

def reflectedFirstNormSum (J : PlaneJet) : ℝ :=
  ‖reflectedLp 0 J.1‖ +
    (‖reflectedLp (normalMultiplicity₁ 0) (J.2.1 0)‖ +
      ‖reflectedLp (normalMultiplicity₁ 1) (J.2.1 1)‖)

def firstReflectionConstantSq : ℝ :=
  (reflectedJetL2Constant 0).toReal ^ 2 + (reflectedJetL2Constant 1).toReal ^ 2

theorem firstReflectionConstantSq_nonneg : 0 ≤ firstReflectionConstantSq := by
  unfold firstReflectionConstantSq
  positivity

/-- Reflection of the three first-order readings keeps the first-order energy. -/
theorem reflectedFirstNormSum_sq_le {J : PlaneJet} {q : CoordinatePlane → ℝ}
    (hmatch : CoordinateJetMatchesWithin J q) :
    reflectedFirstNormSum J ^ 2 ≤
      3 * firstReflectionConstantSq * upperWithinFirstLpEnergy q := by
  have hv : (J.1 : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane] q :=
    hmatch.mono fun _ hx ↦ hx.1
  have hf (i : Fin 2) : (J.2.1 i : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane]
      HalfSpaceWithinGreen.withinPartial q i := hmatch.mono fun _ hx ↦ hx.2.1 i
  have h0 := norm_reflectedLp_sq_le_upper 0 J.1
  have h1 := norm_reflectedLp_sq_le_upper (normalMultiplicity₁ 0) (J.2.1 0)
  have h2 := norm_reflectedLp_sq_le_upper (normalMultiplicity₁ 1) (J.2.1 1)
  rw [eLpNorm_congr_ae hv] at h0
  rw [eLpNorm_congr_ae (hf 0)] at h1
  rw [eLpNorm_congr_ae (hf 1)] at h2
  simp only [reflectedFirstNormSum, firstReflectionConstantSq, upperWithinFirstLpEnergy,
    Fin.sum_univ_two]
  norm_num [normalMultiplicity₁] at h1 h2 ⊢
  let v := ‖reflectedLp 0 J.1‖
  let f0 := ‖reflectedLp 1 (J.2.1 0)‖
  let f1 := ‖reflectedLp 0 (J.2.1 1)‖
  have hsq : (v + (f0 + f1)) ^ 2 ≤ 3 * (v ^ 2 + f0 ^ 2 + f1 ^ 2) := by
    nlinarith [sq_nonneg (v - f0), sq_nonneg (v - f1), sq_nonneg (f0 - f1)]
  have hc0 : 0 ≤ (reflectedJetL2Constant 0).toReal ^ 2 := sq_nonneg _
  have hc1 : 0 ≤ (reflectedJetL2Constant 1).toReal ^ 2 := sq_nonneg _
  nlinarith [hsq,
    mul_nonneg hc0 (sq_nonneg (eLpNorm (HalfSpaceWithinGreen.withinPartial q 0) 2
      (volume.restrict upperHalfPlane)).toReal),
    mul_nonneg hc1 (sq_nonneg (eLpNorm q 2 (volume.restrict upperHalfPlane)).toReal),
    mul_nonneg hc1 (sq_nonneg (eLpNorm (HalfSpaceWithinGreen.withinPartial q 1) 2
      (volume.restrict upperHalfPlane)).toReal)]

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

set_option maxHeartbeats 10000000 in
/-- The compact physical value and intrinsic differential need only three reflected readings. -/
theorem exists_core_first_le_reflected {a : ℝ} (ha : 0 < a) (scale : ℝ) (i : Fin r) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : Data r (3 / 2)) (N : ℕ),
      let u := weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R ha scale g N i
      let J := coordinateJet e μ C F rho δ hE hrho hpos (P i).chartIndex
        (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
        (P i).smooth_cutoff (P i).modelPoint
        (u : UniformSpace.Completion (CompatibleWeakW22
          (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
      weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
        weakLpTerm (invariantGradientNorm (I e)
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) ≤
        A * reflectedFirstNormSum J := by
  intro metric instMetric instContinuous
  let Pc := asCompactPatch (I e) C (P i)
  obtain ⟨A0, hA0, h0⟩ := exists_value_term_le e μ C F rho δ hE hrho hpos
    (P i).chartIndex Pc (by rfl) (P i).compact_core
    (core_subset_compactRegion e C P i) (P i).modelPoint (P i).modelPoint_mem_frontier
  obtain ⟨A1, hA1, h1⟩ := exists_gradient_term_le e μ C F rho δ hE hrho hpos
    (P i).chartIndex Pc (by rfl) (P i).compact_core
    (core_subset_compactRegion e C P i) (P i).modelPoint (P i).modelPoint_mem_frontier
  refine ⟨A0 + A1, add_nonneg hA0 hA1, fun g N ↦ ?_⟩
  intro u J
  have hvread : FullChartBoundaryH2Rellich.value e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u) = reflectedLp 0 J.1 := by
    change reflectedLp 0
      ((coordinateJet e μ C F rho δ hE hrho hpos (P i).chartIndex
        (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
        (P i).smooth_cutoff (P i).modelPoint)
          (CompatibleQuadraticHilbert.equiv (I e) μ (halfSpaceBasis e) F rho δ hE
            (C.fullAtlas (I e))
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u))).1 = _
    rw [CompatibleQuadraticHilbert.equiv_ofRaw]
  have hfread (k : Fin 2) : FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint k
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u) = reflectedLp (normalMultiplicity₁ k) (J.2.1 k) := by
    change reflectedLp (normalMultiplicity₁ k)
      (((coordinateJet e μ C F rho δ hE hrho hpos (P i).chartIndex
        (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
        (P i).smooth_cutoff (P i).modelPoint)
          (CompatibleQuadraticHilbert.equiv (I e) μ (halfSpaceBasis e) F rho δ hE
            (C.fullAtlas (I e))
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u))).2.1 k) = _
    rw [CompatibleQuadraticHilbert.equiv_ofRaw]
  have hv : weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
      ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) ≤
      A0 * ‖reflectedLp 0 J.1‖ := by
    simpa only [Pc, asCompactPatch, hvread] using h0 u
  have hg : weakLpTerm (invariantGradientNorm (I e)
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
      ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) ≤
      A1 * (‖reflectedLp (normalMultiplicity₁ 0) (J.2.1 0)‖ +
      ‖reflectedLp (normalMultiplicity₁ 1) (J.2.1 1)‖) := by
    simpa only [Pc, asCompactPatch, hfread] using h1 u
  unfold reflectedFirstNormSum
  nlinarith [mul_nonneg hA1 (norm_nonneg (reflectedLp 0 J.1)),
    mul_nonneg hA0 (add_nonneg
      (norm_nonneg (reflectedLp (normalMultiplicity₁ 0) (J.2.1 0)))
      (norm_nonneg (reflectedLp (normalMultiplicity₁ 1) (J.2.1 1))))]

set_option maxHeartbeats 10000000 in
/-- One actual collar has the physical core H1/2 estimate and the complete
W22 estimate needed for convergence of those same finite lifts. -/
theorem exists_core_joint_bounds {scale : ℝ} (hscale : 0 < scale) (i : Fin r) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        let u := weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R ha scale g N i
        (weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
            ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
          weakLpTerm (invariantGradientNorm (I e)
            (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
            ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) ≤
          B1 * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖) ∧
        localPoissonCoreEnergy e μ C F rho δ hE hrho hpos P Q R ha scale g N i ≤ B2 * ‖g i‖ := by
  intro metric instMetric instContinuous
  obtain ⟨a, ha, D1, D2, hD1, hD2, hcoord⟩ := exists_joint_bounds e C P Q R hscale i
  obtain ⟨A1, hA1, hfirst⟩ :=
    exists_core_first_le_reflected e μ C F rho δ hE hrho hpos P Q R ha scale i
  obtain ⟨A2, hA2, hsecond⟩ :=
    exists_w22_term_surfacePlateauPoisson_le_reflectedJet
      e μ C F rho δ hE hrho hpos P Q R ha scale i
  let c1 := 3 * firstReflectionConstantSq * D1
  let c2 := 7 * sevenReflectionConstantSq * D2
  have hc1 : 0 ≤ c1 := mul_nonneg
    (mul_nonneg (by norm_num) firstReflectionConstantSq_nonneg) hD1
  have hc2 : 0 ≤ c2 := mul_nonneg
    (mul_nonneg (by norm_num) sevenReflectionConstantSq_nonneg) hD2
  refine ⟨a, ha, A1 * Real.sqrt c1, A2 * Real.sqrt c2,
    mul_nonneg hA1 (Real.sqrt_nonneg _), mul_nonneg hA2 (Real.sqrt_nonneg _), ?_⟩
  intro g N u
  let J := coordinateJet e μ C F rho δ hE hrho hpos (P i).chartIndex
    (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
    (P i).smooth_cutoff (P i).modelPoint
    (u : UniformSpace.Completion (CompatibleWeakW22
      (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
    (unscaledFinitePoisson ha g N i)
  have hmatch : CoordinateJetMatchesWithin J q :=
    coordinateJet_surfacePlateauLocalPoisson_ae e μ C F rho δ hE hrho hpos
      P Q R ha scale g N i u rfl
  have hs1 : reflectedFirstNormSum J ^ 2 ≤
      c1 * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
    calc
      _ ≤ 3 * firstReflectionConstantSq * upperWithinFirstLpEnergy q := reflectedFirstNormSum_sq_le hmatch
      _ ≤ 3 * firstReflectionConstantSq *
          (D1 * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hcoord g N).1
          (mul_nonneg (by norm_num) firstReflectionConstantSq_nonneg)
      _ = _ := by ring
  have hs2 : reflectedCoordinateJetNormSum J ^ 2 ≤ c2 * ‖g i‖ ^ 2 :=
    reflectedCoordinateJetNormSum_sq_le_of_upperWithinJetLpEnergy hmatch (hcoord g N).2
  have hn1 : reflectedFirstNormSum J ≤ Real.sqrt c1 *
      ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ := by
    have hsqrt := Real.sq_sqrt hc1
    have ht : 0 ≤ Real.sqrt c1 * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ := by positivity
    have hn : 0 ≤ reflectedFirstNormSum J := by unfold reflectedFirstNormSum; positivity
    nlinarith
  have hn2 : reflectedCoordinateJetNormSum J ≤ Real.sqrt c2 * ‖g i‖ := by
    have hsqrt := Real.sq_sqrt hc2
    have ht : 0 ≤ Real.sqrt c2 * ‖g i‖ := by positivity
    have hn : 0 ≤ reflectedCoordinateJetNormSum J := by unfold reflectedCoordinateJetNormSum; positivity
    nlinarith
  constructor
  · exact (hfirst g N).trans ((mul_le_mul_of_nonneg_left hn1 hA1).trans_eq (by ring))
  · have hh : localPoissonCoreEnergy e μ C F rho δ hE hrho hpos P Q R ha scale g N i ≤
        A2 * reflectedCoordinateJetNormSum J := by
      simpa only [localPoissonCoreEnergy, reflectedCoordinateJetNormSum] using hsecond g N
    exact hh.trans ((mul_le_mul_of_nonneg_left hn2 hA2).trans_eq (by ring))

end SteklovLean.FullChartPoissonFirstPhysicalEstimate

section AxiomCheck

/-- info: 'SteklovLean.FullChartPoissonFirstPhysicalEstimate.reflectedFirstNormSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstPhysicalEstimate.reflectedFirstNormSum

/-- info: 'SteklovLean.FullChartPoissonFirstPhysicalEstimate.firstReflectionConstantSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstPhysicalEstimate.firstReflectionConstantSq

/-- info: 'SteklovLean.FullChartPoissonFirstPhysicalEstimate.firstReflectionConstantSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstPhysicalEstimate.firstReflectionConstantSq_nonneg

/-- info: 'SteklovLean.FullChartPoissonFirstPhysicalEstimate.reflectedFirstNormSum_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstPhysicalEstimate.reflectedFirstNormSum_sq_le

/-- info: 'SteklovLean.FullChartPoissonFirstPhysicalEstimate.exists_core_first_le_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstPhysicalEstimate.exists_core_first_le_reflected

/-- info: 'SteklovLean.FullChartPoissonFirstPhysicalEstimate.exists_core_joint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstPhysicalEstimate.exists_core_joint_bounds

end AxiomCheck
