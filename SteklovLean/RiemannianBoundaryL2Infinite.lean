module

public import SteklovLean.IntervalL2Infinite
public import SteklovLean.RiemannianBoundaryPieceL2
public import SteklovLean.RestrictedL2ZeroExtension

@[expose] public section

/-!
# Infinite-dimensional intrinsic boundary L²

The positive intrinsic length density and one genuine boundary chart
interval embed the existing infinite-dimensional interval L² into the
physical boundary space. No immersion or spectral assumption is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianBoundaryL2Infinite
open BoundaryInteriorAtlas FullChartBoundaryParameter FullChartBoundaryTransition
open RiemannianBoundaryLengthMeasure RiemannianGlobalBoundaryMeasure
open RiemannianBoundaryPieceL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

omit [T2Space M] [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] in
/-- The genuine positive metric speed preserves infinite dimension on
every nondegenerate compact parameter interval of a physical boundary chart. -/
theorem length_not_finiteDimensional (z : E) (c : M)
    (hz : z ∈ frontier (range I)) (a b : ℝ) (hab : a < b)
    (hD : Icc a b ⊆ parameterDomain e z c) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (lengthMeasure e z c g (Icc a b))) := by
  intro hfinite
  let : FiniteDimensional ℝ (Lp ℝ 2 (lengthMeasure e z c g (Icc a b))) := hfinite
  obtain ⟨lo, hi, _hlo, _hlh, _hlower, hupper⟩ :=
    exists_lengthMeasure_comparison e z c g hz isCompact_Icc hD
  let A := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.ofReal_ne_top hupper
  have hA : Injective A := by
    intro u v huv
    have hu := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2)
      ENNReal.ofReal_ne_top hupper u
    have hv := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2)
      ENNReal.ofReal_ne_top hupper v
    change (A u : ℝ → ℝ) =ᵐ[lengthMeasure e z c g (Icc a b)] (u : ℝ → ℝ) at hu
    rw [huv] at hu
    apply Lp.ext
    exact (ae_lengthMeasure_iff e z c g hz measurableSet_Icc hD _).mp (hu.symm.trans hv)
  exact IntervalL2Infinite.not_finiteDimensional a b hab
    (FiniteDimensional.of_injective A.toLinearMap hA)

/-- A nonempty compact physical boundary has infinite-dimensional L2 for
its actual induced length measure. One genuine chart interval, its metric
measure equivalence and the old isometric zero extension suffice. -/
theorem not_finiteDimensional
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hne : ((I).boundary M).Nonempty) :
    ¬ FiniteDimensional ℝ (BoundaryL2 e C g hb) := by
  intro hfinite
  let : FiniteDimensional ℝ (BoundaryL2 e C g hb) := hfinite
  obtain ⟨c, hc⟩ := hne
  let z := extChartAt I c c
  have hz : z ∈ frontier (range I) :=
    coordinates_mem_model_boundary e c (mem_chart_source _ c) hc
  have ht : z ∈ (extChartAt I c).target := mem_extChartAt_target c
  obtain ⟨a, b, _h0, hnhds, hD⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((isOpen_parameterDomain e z c hz).mem_nhds (zero_mem_parameterDomain e z c ht))
  have hab : a < b := (Icc_mem_nhds_iff.mp hnhds).1.trans (Icc_mem_nhds_iff.mp hnhds).2
  let S := physicalPoint e z c '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image_of_continuousOn
    (fun t ht ↦ (contMDiffAt_physicalPoint_smooth e z c hz (hD ht)).continuousAt.continuousWithinAt)
  have hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source := by
    rintro _ ⟨t, ht, rfl⟩
    exact physicalPoint_mem_source e z c (hD ht)
  have hSb : S ⊆ (I).boundary M := by
    rintro _ ⟨t, ht, rfl⟩
    exact physicalPoint_isBoundaryPoint e z c hz (hD ht)
  have hTS : boundaryCoordinate e z c '' S = Icc a b := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      simpa only [boundaryCoordinate_physicalPoint e z c (hD ht)] using ht
    · intro t ht
      exact ⟨physicalPoint e z c t, ⟨t, ht, rfl⟩,
        boundaryCoordinate_physicalPoint e z c (hD ht)⟩
  let Z := RestrictedL2ZeroExtension.zeroExtension (𝕜 := ℝ) (boundaryMeasure e C g hb) hS.measurableSet
  let : FiniteDimensional ℝ (Lp ℝ 2 ((boundaryMeasure e C g hb).restrict S)) :=
    FiniteDimensional.of_injective Z.toLinearMap Z.injective
  let J := pieceEquiv e C g hb z c hz hS hSc hSb
  have hparam := FiniteDimensional.of_injective J.toLinearMap J.injective
  rw [hTS] at hparam
  exact length_not_finiteDimensional e g z c hz a b hab hD hparam

end SteklovLean.RiemannianBoundaryL2Infinite

/-- info: 'SteklovLean.RiemannianBoundaryL2Infinite.length_not_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryL2Infinite.length_not_finiteDimensional

/-- info: 'SteklovLean.RiemannianBoundaryL2Infinite.not_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryL2Infinite.not_finiteDimensional
