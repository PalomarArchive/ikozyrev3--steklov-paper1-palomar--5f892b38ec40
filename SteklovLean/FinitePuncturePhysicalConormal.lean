module

public import SteklovLean.ConformalNormalDerivativeFormula
public import SteklovLean.FinitePunctureOldChartHarmonicity

@[expose] public section

/-! # The physical conormal is preserved by the actual end filling

The constructed metric equals the original metric on the physical boundary.
Aligned old charts and the identity differential then transport the actual
outward normal derivative, without assuming a conormal compatibility field.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.FinitePuncturePhysicalConormal
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions FinitePunctureStandingGeometry
open FinitePunctureConformalMetricOverlap FinitePunctureConformalHarmonicity
open FinitePunctureCutoffFamily FinitePunctureSmoothEmbedding FinitePunctureOldChartGeometry
open ConformalNormalDerivativeFormula ConformalSmoothNormalTrace FullChartAffineWeakJet
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

variable
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))

/-- In corresponding tangent coordinates the filled metric is literally the
original metric at every physical boundary point. -/
theorem inner_at_boundary (q : M) (hq : q ∈ (𝓡∂ 2).boundary M)
    (v w : TangentSpace (𝓡∂ 2) q) :
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data).inner (ofOriginal q) v w =
    g.inner q v w := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  rw [← compactifiedRestrictionMetric_inner_eq_filled p R geom hp hpInv g μ hconformal hμ r ρ data,
    compactifiedRestrictionMetric_inner p R geom hp hpInv g μ hconformal hμ r ρ data]
  obtain ⟨U, _hU, hbU, hUone⟩ := geom.exists_open_boundaryNeighborhood_eq_one r ρ data
  rw [hUone (hbU hq)]
  exact one_mul _

/-- Restricting a smooth scalar from the actual filled surface preserves its
outward normal derivative on the original physical boundary. -/
theorem normalDerivative_ofOriginal (w : Filling (M := M) (J := J) → ℝ)
    (hw :
      letI : TopologicalSpace (Filling (M := M) (J := J)) :=
        fillingTopology p R
      letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
      letI : ChartedSpace (EuclideanHalfSpace 2)
          (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
          geom.source_disjoint
      letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
        halfSpaceFillingIsManifold_of_smoothPunctureCharts
          p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
      letI : CompactSpace (Filling (M := M) (J := J)) :=
        geom.compactSpace_filling
      letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
        (𝓡∂ 2).secondCountableTopology
      letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
        ChartedSpace.secondCountable_of_sigmaCompact
          (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
      letI : MeasurableSpace (Filling (M := M) (J := J)) :=
        borel (Filling (M := M) (J := J))
      letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w)
    (q : M) (hq : q ∈ (𝓡∂ 2).boundary M) :
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  normalDerivativeRaw (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2)
      (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data) w (ofOriginal q) =
    normalDerivativeRaw (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2) g
      (w ∘ ofOriginal) q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  have hd : mvfderiv (𝓡∂ 2) (w ∘ ofOriginal) q =
      mvfderiv (𝓡∂ 2) w (ofOriginal q) := by
    unfold mvfderiv
    rw [mfderiv_comp q (hw.mdifferentiable (by simp) (ofOriginal q))
      ((contMDiff_ofOriginal p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv).mdifferentiable (by simp) q),
      mfderiv_ofOriginal_eq_id p R geom.radius_pos geom.target_eq geom.source_disjoint q]
    rfl
  have hframe (v : Model2) :
      chartFrameFib (𝓡∂ 2) (ofOriginal q : Filling (M := M) (J := J)) (ofOriginal q) v =
        chartFrameFib (𝓡∂ 2) q q v := by
    unfold chartFrameFib
    rw [chartFrame_ofOriginal p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv q q]
  rw [normalDerivativeRaw_eq, normalDerivativeRaw_eq]
  dsimp only
  simp_rw [hframe, inner_at_boundary p R geom hp hpInv g μ hconformal hμ r ρ data q hq, hd]
  rfl

end SteklovLean.FinitePuncturePhysicalConormal

/-- info: 'SteklovLean.FinitePuncturePhysicalConormal.inner_at_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePuncturePhysicalConormal.inner_at_boundary

/-- info: 'SteklovLean.FinitePuncturePhysicalConormal.normalDerivative_ofOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePuncturePhysicalConormal.normalDerivative_ofOriginal
