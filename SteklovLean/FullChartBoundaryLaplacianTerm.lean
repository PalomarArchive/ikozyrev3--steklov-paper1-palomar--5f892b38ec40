module

public import SteklovLean.FullChartBoundaryCutoffCommutator

@[expose] public section

/-!
# The centered boundary Laplacian term

This file places the cutoff-times-intrinsic-Laplacian term in the actual
centered boundary coordinates and factors it through the single global
completed Laplacian.  It is the principal right-hand-side contribution in
the boundary Garding estimate.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryLaplacianTerm

open FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartInteriorPrincipalPart AffineHaarWeakTransport
open ImmersionCoordinates BoundaryInteriorAtlas
open HalfSpaceW22Extension HalfSpaceW22SeamClosure FullChartBoundaryH2Rellich

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "A" => C.fullAtlas I
local notation "Q" => CompatibleQuadraticHilbert.Space I μ b F rho δ hE A

/-- The cutoff-Laplacian contribution in the same centered coordinate plane
as the genuine boundary jet. -/
def centeredBoundaryLaplacianCutoffOperator (P : Patch I C) :
    Q →L[ℝ] Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  (transportL2 μ (volume : Measure CoordinatePlane)
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ
      P.compact_buffer.measurableSet).toContinuousLinearMap.comp
        (completedLaplacianCutoffOperator I μ b C F rho δ hE
          P.chartIndex P.cutoff hrho hpos P.compact_buffer
            P.buffer_subset_target P.smooth_cutoff))

/-- All centered localization operations after evaluating the global
completed Laplacian. -/
def centeredBoundaryLaplacianPostOperator (P : Patch I C) :
    Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) →L[ℝ]
      Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  let S := (extChartAt I (C.centres P.chartIndex)).symm '' P.buffer
  let restrictLaplacian :
      Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) →L[ℝ]
        Lp ℝ 2 ((MS.mu0 I μ b rho (δ + 2)).restrict S) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using
        (Measure.restrict_le_self :
          (MS.mu0 I μ b rho (δ + 2)).restrict S ≤ MS.mu0 I μ b rho (δ + 2)))
  (transportL2 μ (volume : Measure CoordinatePlane)
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ
      P.compact_buffer.measurableSet).toContinuousLinearMap.comp
      ((WeakLocalMultiplier.compactMultiplier (μ := μ) P.compact_buffer
        (laplacianCutoffCoeff_continuousOn I b C F P.chartIndex P.cutoff
          P.buffer_subset_target P.smooth_cutoff)).comp
        ((CompactChartL2Transport.chartLpToHaarL2 I μ b
          (C.centres P.chartIndex) rho hrho hpos (2 * (δ + 2))
            P.compact_buffer P.buffer_subset_target).comp restrictLaplacian)))

/-- The centered boundary term is exactly fixed postprocessing of the one
global completed intrinsic Laplacian. -/
theorem centeredBoundaryLaplacianCutoffOperator_eq_post_comp (P : Patch I C) :
    centeredBoundaryLaplacianCutoffOperator
      e μ C F rho δ hE hrho hpos P =
    (centeredBoundaryLaplacianPostOperator e μ C F rho δ hrho hpos P).comp
      ((CompatibleWeakLaplacian.completedLaplacianToW02
        I μ b F rho δ hE A).comp
          (CompatibleQuadraticHilbert.equiv
            I μ b F rho δ hE A).toContinuousLinearMap) := by
  rfl

/-- Quantitative control of the centered principal contribution by the
global completed Laplacian norm. -/
theorem norm_centeredBoundaryLaplacianCutoffOperator_le (P : Patch I C)
    (x : Q) :
    ‖centeredBoundaryLaplacianCutoffOperator
      e μ C F rho δ hE hrho hpos P x‖ ≤
      ‖centeredBoundaryLaplacianPostOperator
        e μ C F rho δ hrho hpos P‖ *
      ‖CompatibleWeakLaplacian.completedLaplacianToW02
        I μ b F rho δ hE A
          (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x)‖ := by
  rw [centeredBoundaryLaplacianCutoffOperator_eq_post_comp]
  exact (centeredBoundaryLaplacianPostOperator
    e μ C F rho δ hrho hpos P).le_opNorm _

/-- The centered operator retains the literal cutoff-area-times-Laplacian
representative in the actual boundary affine coordinates. -/
theorem centeredBoundaryLaplacianCutoffOperator_coe_ae (P : Patch I C)
    (x : Q) :
    (centeredBoundaryLaplacianCutoffOperator
      e μ C F rho δ hE hrho hpos P x : CoordinatePlane → ℝ) =ᵐ[volume]
      P.buffer.indicator (fun w ↦
        laplacianCutoffCoeff I b C F P.chartIndex P.cutoff w *
          ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
            CompatibleWeakLaplacian.completedLaplacianToW02
              I μ b F rho δ hE A
                (CompatibleQuadraticHilbert.equiv
                  I μ b F rho δ hE A x)) : M → ℝ)
            ((extChartAt I (C.centres P.chartIndex)).symm w)) ∘
        (affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm := by
  have hlocal := completedLaplacianCutoffOperator_coe_ae
    I μ b C F rho δ hE P.chartIndex P.cutoff hrho hpos
      P.compact_buffer P.buffer_subset_target P.smooth_cutoff x
  have hzero := RestrictedL2ZeroExtension.zeroExtension_coe_ae μ
    P.compact_buffer.measurableSet
    (completedLaplacianCutoffOperator I μ b C F rho δ hE
      P.chartIndex P.cutoff hrho hpos P.compact_buffer
        P.buffer_subset_target P.smooth_cutoff x) hlocal
  have htransport := transportL2_coe_ae μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    (RestrictedL2ZeroExtension.zeroExtension μ P.compact_buffer.measurableSet
      (completedLaplacianCutoffOperator I μ b C F rho δ hE
        P.chartIndex P.cutoff hrho hpos P.compact_buffer
          P.buffer_subset_target P.smooth_cutoff x)) hzero
  rw [centeredBoundaryLaplacianCutoffOperator,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact htransport

end SteklovLean.FullChartBoundaryLaplacianTerm

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryLaplacianTerm.centeredBoundaryLaplacianCutoffOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLaplacianTerm.centeredBoundaryLaplacianCutoffOperator

/-- info: 'SteklovLean.FullChartBoundaryLaplacianTerm.centeredBoundaryLaplacianPostOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLaplacianTerm.centeredBoundaryLaplacianPostOperator

/-- info: 'SteklovLean.FullChartBoundaryLaplacianTerm.centeredBoundaryLaplacianCutoffOperator_eq_post_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLaplacianTerm.centeredBoundaryLaplacianCutoffOperator_eq_post_comp

/-- info: 'SteklovLean.FullChartBoundaryLaplacianTerm.norm_centeredBoundaryLaplacianCutoffOperator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLaplacianTerm.norm_centeredBoundaryLaplacianCutoffOperator_le

/-- info: 'SteklovLean.FullChartBoundaryLaplacianTerm.centeredBoundaryLaplacianCutoffOperator_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLaplacianTerm.centeredBoundaryLaplacianCutoffOperator_coe_ae

end AxiomCheck
