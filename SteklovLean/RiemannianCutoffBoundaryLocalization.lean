module

public import SteklovLean.RiemannianBoundaryL2Localization

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianCutoffBoundaryLocalization
open BoundaryInteriorAtlas FullChartAffineWeakJet
open FullChartBoundaryParameter FullChartBoundaryTransition RiemannianPhysicalBoundaryMeasure
open RiemannianGlobalBoundaryMeasure
open FullChartPhysicalBoundaryMeasure (isCompact_coordinate_image)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- A compact full-chart cutoff constructs its own physical boundary piece
and bounded line reading. Neither a piece nor a trace comparison is an input. -/
theorem exists_localization (C : CountableChartCover (M := M) I)
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p)) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I))
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (ψ : E → ℝ) (hψ : Continuous ψ) (hs : tsupport ψ ∩ range I ⊆ K) :
    ∃ L : BoundaryL2 e C g hb →L[ℝ] BoundaryLinePeriodization.LineL2,
      ∀ (v : BoundaryL2 e C g hb) (f : M → ℝ),
        (v : M → ℝ) =ᵐ[boundaryMeasure e C g hb] f →
        (L v : ℝ → ℝ) =ᵐ[volume] fun t ↦ ψ (linePoint e z t) * f (physicalPoint e z c t) := by
  let S := ((extChartAt I c).symm '' K) ∩ (I).boundary M
  have hS : IsCompact S :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)).inter_right
      ((I).isClosed_boundary (n := ∞) (by simp))
  have hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source := by
    rintro p ⟨⟨y,hy,rfl⟩,_⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
  have hSb : S ⊆ (I).boundary M := inter_subset_right
  let χ := fun t ↦ ψ (linePoint e z t)
  have hχ : Continuous χ := hψ.comp (contDiff_linePoint e z).continuous
  have hχS : tsupport χ ⊆ boundaryCoordinate e z c '' S := by
    apply closure_minimal
    · intro t ht
      have hy : linePoint e z t ∈ K := hs ⟨subset_tsupport ψ ht, linePoint_mem_range e z hz t⟩
      have hD : t ∈ parameterDomain e z c := hKT hy
      refine ⟨physicalPoint e z c t, ⟨⟨linePoint e z t, hy, rfl⟩,
        physicalPoint_isBoundaryPoint e z c hz hD⟩, ?_⟩
      exact boundaryCoordinate_physicalPoint e z c hD
    · exact (isCompact_coordinate_image e z c hS hSc).isClosed
  obtain ⟨L,_,_,_,hL⟩ := RiemannianBoundaryL2Localization.exists_lineLocalization
    e C g hb z c hz hS hSc hSb χ hχ hχS
  exact ⟨L,hL⟩

end SteklovLean.RiemannianCutoffBoundaryLocalization

/-- info: 'SteklovLean.RiemannianCutoffBoundaryLocalization.exists_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCutoffBoundaryLocalization.exists_localization
