module

public import SteklovLean.RiemannianHessianNormCoefficientBounds
public import SteklovLean.WeakW12CompactNorm

@[expose] public section

/-!
# Coordinate transfer for intrinsic raw second coefficients

The weighted `L²` norm of a raw ordered second coefficient on a compact
chart piece is bounded by the Haar `L²` norm of its literal chart reading.
The result uses the actual intrinsic Levi--Civita compatibility only to
supply the required local `L²` membership.
-/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Module
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianRawSecondCoordinateTransfer

open GenuineWeakW22 InvariantWeakW22 ConnectionCompatibleWeakW22
open RiemannianConnectionCoefficientBounds InvariantFieldChartLimits

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)

/-- Compact weighted second coefficients transfer to their exact chart
readings with a constant depending only on the chart piece and weight. -/
theorem exists_rawSecondCoeff_le_chartReading
    (rho : M → ℝ) (delta : ℝ) (hE : finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSA : S ⊆ A.patch n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeakW22Raw I A,
      InvariantWeakW22Data I mu b rho delta hE A u →
      HasConnectionHessian I b (RiemannianChartHessian.coefficients I)
        (MS.mu2 I mu b rho delta) A u →
      weakLpTerm (u.rawSecondCoeff n i j)
          ((MS.mu2 I mu b rho delta).restrict S) ≤
        C * weakLpTerm (rawSecondChartReading I u n i j)
          (mu.restrict (extChartAt I (A.centres n) '' S)) := by
  let c := A.centres n
  let Z : Set E := extChartAt I c '' S
  have hSs : S ⊆ (extChartAt I c).source := hSA.trans (A.patch_subset_source n)
  have hZ : IsCompact Z :=
    hS.image_of_continuousOn ((continuousOn_extChartAt c).mono hSs)
  have hZT : Z ⊆ (extChartAt I c).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (extChartAt I c).map_source (hSs hp)
  obtain ⟨C, hC, hweighted⟩ := WeakW12CompactNorm.exists_weighted_restrict_le_chart
    I mu b c hrho hpos hZ hZT hS hSs (2 * delta + 4)
  refine ⟨C, hC, fun u hu hconn ↦ ?_⟩
  let f : M → ℝ := u.rawSecondCoeff n i j
  have hf : MemLp f 2 ((MS.mu2 I mu b rho delta).restrict S) :=
    rawSecondCoeff_memLp_on_compact I mu b hrho hpos hu hconn n i j hS hSA
  have hw := hweighted f hf
  change weakLpTerm f ((MS.mu2 I mu b rho delta).restrict S) ≤ _
  have hcoord : (fun y ↦ f ((extChartAt I c).symm y)) =
      rawSecondChartReading I u n i j := rfl
  have hmu : MS.mu2 I mu b rho delta =
      (Pointwise.riemannianMeasure I mu b).withDensity
        (Pointwise.wt rho (2 * delta + 4)) := rfl
  rw [hmu]
  simpa only [hcoord, Z, c] using hw

#print axioms exists_rawSecondCoeff_le_chartReading

end SteklovLean.RiemannianRawSecondCoordinateTransfer
