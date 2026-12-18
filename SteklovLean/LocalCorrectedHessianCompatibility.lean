module

public import SteklovLean.InteriorChartTensorWeakTransport
public import SteklovLean.WeakCorrectedHessianGluing

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped Topology ContDiff Manifold BigOperators
namespace SteklovLean.LocalCorrectedHessianCompatibility
open WeakDeriv WeakCotangentTransition WeakCorrectedHessianTransition
open CovariantHessianTransition InducedLeviChristoffelTransition ImmersionCoordinates
open InteriorCoordinateTransition WeakCorrectedHessianGluing InducedCorrectedHessianBundle
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two independently chosen local second weak families of the same scalar
have compatible corrected Hessians near each interior overlap point. The
transported weak graph is derived from the source, not supplied as a premise. -/
theorem exists_overlap (F : C2Immersion (M := M) I) (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {S T : Set E} (hS : IsOpen S) (hT : IsOpen T)
    (Hsource : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (ClosableManifold.chartRep I x' q)
      (g i) (h i j) (b i) (b j) S)
    (Htarget : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (ClosableManifold.chartRep I x q)
      (g' i) (h' i j) (b i) (b j) T)
    {z0 : E} (hz0 : z0 ∈ (transition I x' x).source) (hzS : z0 ∈ S)
    (hzT : transition I x' x z0 ∈ T) :
    ∃ K : Set E, IsOpen K ∧ transition I x' x z0 ∈ K ∧ K ⊆ T ∧
      K ⊆ (transition I x' x).target ∧
    ∀ᵐ z ∂(mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
      z ∈ interior K →
        correctedChartHessian
            (basisCovector b (fun i ↦ g' i z))
            (basisBilinear b (fun i j ↦ h' i j z))
            (inducedLeviChristoffel F x ((extChartAt I x).symm z)) =
          pullbackBilinear (extCoordChangeFirst (I := I) x' x z)
            (correctedChartHessian
              (basisCovector b (fun i ↦ g i
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
              (basisBilinear b (fun i j ↦ h i j
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
              (inducedLeviChristoffel F x' ((extChartAt I x).symm z))) := by
  obtain ⟨V, hV, hzV, hVt, hchain⟩ := InteriorChartTensorWeakTransport.exists_target_region
    I mu b x' x q g h hS Hsource hz0 hzS
  let K := V ∩ T
  have hKt : K ⊆ (transition I x' x).target := fun y hy ↦ hVt hy.1
  have hKo : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target :=
    fun y hy ↦ (hKt hy).1
  have hKi : K ⊆ interior (range I) := by
    intro y hy
    exact ((chart_domains I x' x).2 (hKt hy)).2
  refine ⟨K, hV.inter hT, ⟨hzV, hzT⟩, inter_subset_right, hKt, ?_⟩
  apply corrected_basisBilinear_inducedLevi_eq_ae_of_weak_unique F mu b x x' q g g' h h' hKo hKi
    (fun i j ↦ (Htarget i j).restrict inter_subset_right)
  intro i j
  have hc := (hchain (b i) (b j)).restrict (show K ⊆ V from inter_subset_left)
  exact hc.restrict_measure (measurableSet_ext_coord_change_source (I := I) x' x) hKo

/-- The same local compatibility as equality of actual intrinsic tangent-fibre bilinear forms. -/
theorem exists_intrinsic_overlap (F : C2Immersion (M := M) I) (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {S T : Set E} (hS : IsOpen S) (hT : IsOpen T)
    (Hsource : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (ClosableManifold.chartRep I x' q)
      (g i) (h i j) (b i) (b j) S)
    (Htarget : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (ClosableManifold.chartRep I x q)
      (g' i) (h' i j) (b i) (b j) T)
    {z0 : E} (hz0 : z0 ∈ (transition I x' x).source) (hzS : z0 ∈ S)
    (hzT : transition I x' x z0 ∈ T) :
    ∃ K : Set E, IsOpen K ∧ transition I x' x z0 ∈ K ∧ K ⊆ T ∧
      K ⊆ (transition I x' x).target ∧
    ∀ᵐ z ∂mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target,
      z ∈ interior K →
        localCorrectedHessianFromChart F b x g' h' ((extChartAt I x).symm z) =
          localCorrectedHessianFromChart F b x' g h ((extChartAt I x).symm z) := by
  obtain ⟨K, hK, hzK, hKT, hKt, hcoord⟩ := exists_overlap F mu b x x' q g g' h h' hS hT
    Hsource Htarget hz0 hzS hzT
  have hKint : K ⊆ interior (range I) := fun y hy ↦ ((chart_domains I x' x).2 (hKt hy)).2
  refine ⟨K, hK, hzK, hKT, hKt, ?_⟩
  filter_upwards [hcoord,
    ae_restrict_mem (measurableSet_ext_coord_change_target (I := I) x x')] with z hzEq hzT
  intro hzK
  have hzint : z ∈ interior (range I) := hKint (interior_subset hzK)
  have hzInv : z ∈ ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    simpa only [ext_coord_change_source_eq_target (I := I) x' x] using hzT
  have hzInvInt : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range x' x hzInv hzint
  have hwrap := chartCovariantTwoTensor_eq_of_coordChange
    (I := I) F x' x hzInvInt
      (correctedChartHessian
        (basisCovector b (fun i ↦ g i
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (basisBilinear b (fun i j ↦ h i j
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (InducedLeviChristoffelTransition.inducedLeviChristoffel F x'
          ((extChartAt I x).symm z)))
      (correctedChartHessian
        (basisCovector b (fun i ↦ g' i z))
        (basisBilinear b (fun i j ↦ h' i j z))
        (InducedLeviChristoffelTransition.inducedLeviChristoffel F x
          ((extChartAt I x).symm z))) (hzEq hzK)
  have hzx : z ∈ (extChartAt I x).target := ext_coord_change_target_subset x x' hzT
  have hrev :
      ((extChartAt I x').symm.trans (extChartAt I x)).symm z =
        extChartAt I x' ((extChartAt I x).symm z) := rfl
  rw [hrev] at hwrap
  simpa only [localCorrectedHessianFromChart, localCorrectedHessian,
    (extChartAt I x).right_inv hzx, Function.comp_apply] using hwrap

end SteklovLean.LocalCorrectedHessianCompatibility

/-- info: 'SteklovLean.LocalCorrectedHessianCompatibility.exists_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalCorrectedHessianCompatibility.exists_overlap

/-- info: 'SteklovLean.LocalCorrectedHessianCompatibility.exists_intrinsic_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalCorrectedHessianCompatibility.exists_intrinsic_overlap
