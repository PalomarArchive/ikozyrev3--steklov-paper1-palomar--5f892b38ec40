module

public import SteklovLean.FullChartBoundaryPhysicalEstimate
public import SteklovLean.FullChartPoissonCarrierCoordinateJet
public import SteklovLean.FullChartReflectedCoordinateJetBound

@[expose] public section

/-!
# Physical `W²,²` estimate for one finite Poisson carrier

This file applies the compact physical boundary-chart estimate to the exact finite-cover patch
and the canonical smooth compact Poisson carrier.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartPoissonPhysicalEstimate

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartCompactPartition FullChartFinitePatchAdapter
open FullChartAffineWeakJet FullChartBoundaryDensity
open HalfSpaceW22Extension HalfSpaceW22LpExtensionOperator
open FullChartBoundaryH2Rellich FullChartBoundaryPhysicalEstimate
open FullChartH32PoissonPlateauPush FullChartPoissonCarrierCoordinateJet
open FullChartBoundaryPartition FullChartH32PoissonApproximation
open FiniteCircleSobolevSynthesis
open FinitePoissonClassicalJet FinitePoissonPlateauCompactEnergy
open FullChartReflectedCoordinateJetBound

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

/-- The whole compact core of a finite boundary patch lies in the plateau of its compact-patch
adapter, not merely the smaller open covering region. -/
theorem core_subset_compactRegion (i : Fin r) :
    (P i).core ⊆ (asCompactPatch (I e) C (P i)).region := by
  intro p hp
  apply mem_interior_iff_mem_nhds.mpr
  have hps : p ∈ (extChartAt (I e) (C.centres (P i).chartIndex)).source :=
    (P i).core_subset_source hp
  have hps' : p ∈ (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source := by
    simpa only [extChartAt_source] using hps
  have hone : (asCompactPatch (I e) C (P i)).physical =ᶠ[𝓝 p] 1 := by
    have hpush := FullChartCompactPush.push_eventually_eq (I e)
      (C.centres (P i).chartIndex) (w := (P i).cutoff) hps'
    have hcut := (P i).cutoff_one_on_core p hp
    exact hpush.trans (hcut.comp_tendsto
      ((contMDiffAt_extChartAt' (n := ∞) hps').continuousAt))
  exact hone

set_option maxHeartbeats 2000000

/-- The exact seven-slot right-hand side of the physical estimate is definitionally the
reflection of the coordinate jet of the compatible carrier. -/
theorem exists_w22_term_surfacePlateauPoisson_le_reflectedJet
    {a : ℝ} (ha : 0 < a) (scale : ℝ) (i : Fin r) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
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
        weakLpTerm
          (invariantGradientNorm (I e) (InvariantWeakW22T.raw (I e) μ
            (halfSpaceBasis e) u.1))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
        weakLpTerm
          (invariantHessianNorm (I e) hE (InvariantWeakW22T.raw (I e) μ
            (halfSpaceBasis e) u.1))
          ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) ≤
        A * (‖reflectedLp 0 J.1‖ +
          (∑ k : Fin 2, ∑ l : Fin 2,
            ‖reflectedLp (normalMultiplicity₂ k l) (J.2.2 k l)‖) +
          ∑ k : Fin 2, ‖reflectedLp (normalMultiplicity₁ k) (J.2.1 k)‖) := by
  intro metric instMetric instContinuous
  let Pc := asCompactPatch (I e) C (P i)
  obtain ⟨A, hA, hphys⟩ := exists_w22_term_le e μ C F rho δ hE hrho hpos
    (P i).chartIndex Pc (by rfl) (P i).compact_core
    (core_subset_compactRegion e C P i) (P i).modelPoint (P i).modelPoint_mem_frontier
  refine ⟨A, hA, fun g N ↦ ?_⟩
  let u := weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R ha scale g N i
  let J := coordinateJet e μ C F rho δ hE hrho hpos (P i).chartIndex
    (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
    (P i).smooth_cutoff (P i).modelPoint
    (u : UniformSpace.Completion (CompatibleWeakW22
      (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  have hv : FullChartBoundaryH2Rellich.value e μ C F rho δ hE hrho hpos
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
  have hf (k : Fin 2) : FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos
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
  have hs (k l : Fin 2) : FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint k l
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u) = reflectedLp (normalMultiplicity₂ k l) (J.2.2 k l) := by
    change reflectedLp (normalMultiplicity₂ k l)
      (((coordinateJet e μ C F rho δ hE hrho hpos (P i).chartIndex
        (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
        (P i).smooth_cutoff (P i).modelPoint)
          (CompatibleQuadraticHilbert.equiv (I e) μ (halfSpaceBasis e) F rho δ hE
            (C.fullAtlas (I e))
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u))).2.2 k l) = _
    rw [CompatibleQuadraticHilbert.equiv_ofRaw]
  simpa only [Pc, asCompactPatch, hv, hf, hs] using hphys u

/-- A plateau-localized finite Poisson lift has uniformly bounded physical `W²,²` energy
on the whole compact core of its boundary patch.  The constant is independent of the Fourier
truncation and the boundary datum. -/
theorem exists_w22_term_surfacePlateauPoisson_le_boundaryNorm
    {scale : ℝ} (hscale : 0 < scale) (i : Fin r) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Data r (3 / 2)) (N : ℕ),
      let u := weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R ha scale g N i
      weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
        weakLpTerm
          (invariantGradientNorm (I e) (InvariantWeakW22T.raw (I e) μ
            (halfSpaceBasis e) u.1))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) +
        weakLpTerm
          (invariantHessianNorm (I e) hE (InvariantWeakW22T.raw (I e) μ
            (halfSpaceBasis e) u.1))
          ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict (P i).core) ≤
        K * ‖g i‖ := by
  intro metric instMetric instContinuous
  obtain ⟨a, ha, B, hB, hupper⟩ :=
    exists_upperWithinJetLpEnergy_coordinatePlateauFinitePoisson_le_boundaryNorm
      e C P Q R hscale i
  obtain ⟨A, hA, hphysical⟩ :=
    exists_w22_term_surfacePlateauPoisson_le_reflectedJet
      e μ C F rho δ hE hrho hpos P Q R ha scale i
  let c : ℝ := 7 * sevenReflectionConstantSq * B
  refine ⟨a, ha, A * Real.sqrt c,
    mul_nonneg hA (Real.sqrt_nonneg c), fun g N ↦ ?_⟩
  let u := weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R ha scale g N i
  let J := coordinateJet e μ C F rho δ hE hrho hpos (P i).chartIndex
    (P i).compact_buffer (P i).buffer_subset_target (P i).cutoff
    (P i).smooth_cutoff (P i).modelPoint
    (u : UniformSpace.Completion (CompatibleWeakW22
      (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  let q := scaledPlateauProduct (coordinatePlateauMultiplier e C P Q R i) scale
    (unscaledFinitePoisson ha g N i)
  have hufn : (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn =
      surfacePlateauLocalPoisson e C P Q R ha scale g N i := rfl
  have hmatch : CoordinateJetMatchesWithin J q :=
    coordinateJet_surfacePlateauLocalPoisson_ae e μ C F rho δ hE hrho hpos
      P Q R ha scale g N i u hufn
  have hsq : reflectedCoordinateJetNormSum J ^ 2 ≤ c * ‖g i‖ ^ 2 := by
    simpa only [c, q, mul_assoc] using
      reflectedCoordinateJetNormSum_sq_le_of_upperWithinJetLpEnergy hmatch (hupper g N)
  have hc : 0 ≤ c := by
    exact mul_nonneg (mul_nonneg (by norm_num) sevenReflectionConstantSq_nonneg) hB
  have hsum : 0 ≤ reflectedCoordinateJetNormSum J := by
    unfold reflectedCoordinateJetNormSum
    positivity
  have hsqrt : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc
  have htarget : 0 ≤ Real.sqrt c * ‖g i‖ :=
    mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _)
  have hlinear : reflectedCoordinateJetNormSum J ≤ Real.sqrt c * ‖g i‖ := by
    nlinarith
  calc
    _ ≤ A * reflectedCoordinateJetNormSum J := by
      simpa only [u, J, reflectedCoordinateJetNormSum] using hphysical g N
    _ ≤ A * (Real.sqrt c * ‖g i‖) := by gcongr
    _ = (A * Real.sqrt c) * ‖g i‖ := by ring

end SteklovLean.FullChartPoissonPhysicalEstimate

section AxiomCheck

/-- info: 'SteklovLean.FullChartPoissonPhysicalEstimate.core_subset_compactRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonPhysicalEstimate.core_subset_compactRegion

/-- info: 'SteklovLean.FullChartPoissonPhysicalEstimate.exists_w22_term_surfacePlateauPoisson_le_reflectedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonPhysicalEstimate.exists_w22_term_surfacePlateauPoisson_le_reflectedJet

/-- info: 'SteklovLean.FullChartPoissonPhysicalEstimate.exists_w22_term_surfacePlateauPoisson_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonPhysicalEstimate.exists_w22_term_surfacePlateauPoisson_le_boundaryNorm

end AxiomCheck
