module

public import SteklovLean.Palomar.Paper1.Bridge.GraphExhaustion

@[expose] public section

/-! B2.6: actual smooth puncture geometry and corrected modes are constructed outputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold Set
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean RegularEndArticleCarrier RegularEndSmoothConformalEnd RegularEndConformalEmbedding
open ConformalArticleAsymptoticExtraction ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity ConformalPhysicalInteractionMap
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

theorem exists_article_geometry :
    ∃ A : ∀ _ : Unit, ArticleSmoothPunctureData (articleGraphEnd S),
      ∃ geom : Geometry (fun l ↦ (A l).puncture)
          (fun l ↦ (targetRadius (A l).D)⁻¹),
        metricAtOne geom.metric =
          HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric
            (surfaceC2Immersion S) ∧
        Nonempty (CorrectedModes (fun _ : Unit ↦ 1) geom) := by
  obtain ⟨K, hK, hcover⟩ := graphTail_compact_cover S
  apply RegularEndArticleStandardSpectral.exists_correctedModes_geometry_of_articleRegularEndCover
    (J := Unit) (surfaceC2Immersion S) (surfaceExteriorFBMS S) (fun _ : Unit ↦ articleGraphEnd S)
    (fun _ ↦ 1) hK
  · apply eq_univ_of_forall
    intro p
    have hp : p ∈ K ∪ (articleGraphEnd S).endSet := by rw [hcover]; trivial
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (mem_iUnion.mpr ⟨(), hp⟩)
  · intro l k hlk
    exact False.elim (hlk (Subsingleton.elim l k))

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.exists_article_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.exists_article_geometry
