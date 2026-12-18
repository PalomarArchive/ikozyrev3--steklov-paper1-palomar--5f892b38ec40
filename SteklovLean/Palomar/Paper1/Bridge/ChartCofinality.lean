module

public import SteklovLean.Palomar.Paper1.Bridge.PunctureGeometry
public import SteklovLean.PunctureCompactExhaustion

@[expose] public section

/-! Compact exhaustion makes any two actual puncture charts cofinal at zero. -/
noncomputable section
set_option autoImplicit false
open Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean FinitePunctureCompactness CompactComplementEnds
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

def punctureEndsEquiv : Unit ≃ SourceEnd M :=
  let g := punctureStanding S P
  PunctureCompactExhaustion.puncturesEquivEnds _ _ _
    g.truncationRadius_pos g.truncationRadius_lt g.target_eq g.truncatedCore_compact
    (fun _ _ h ↦ g.source_disjoint h) g.atInfinity

theorem puncture_small_avoids_compact (K : Set M) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ r < P.radius ∧
      ∀ z ∈ ball (0 : ℂ) r \ {0}, P.chart.symm z ∉ K := by
  let g := punctureStanding S P
  obtain ⟨n, hn⟩ := PunctureCompactExhaustion.compacta_cofinal
    (fun _ : Unit ↦ P.chart) (fun _ ↦ P.radius) g.truncationRadius
    g.truncationRadius_pos g.truncationRadius_lt g.target_eq g.truncatedCore_compact
    g.atInfinity ⟨K, hK⟩
  let r := PunctureCompactExhaustion.radius g.truncationRadius n ()
  have hr : 0 < r := PunctureCompactExhaustion.radius_pos _ g.truncationRadius_pos n ()
  have hrR : r < P.radius :=
    PunctureCompactExhaustion.radius_lt _ _ g.truncationRadius_pos g.truncationRadius_lt n ()
  refine ⟨r, hr, hrR, fun z hz hzk ↦ ?_⟩
  have hzt : z ∈ P.chart.target := by
    rw [P.target_eq]
    exact ⟨ball_subset_ball hrR.le hz.1, hz.2⟩
  have hh := hn hzk () (P.chart.map_target hzt)
  rw [P.chart.right_inv hzt] at hh
  exact (not_le_of_gt (show ‖z‖ < r by simpa only [mem_ball, dist_zero_right] using hz.1)) hh

theorem puncture_charts_cofinal (Q : Puncture S) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball (0 : ℂ) r \ {0},
      Q.chart.symm z ∈ P.chart.source ∧ ‖P.chart (Q.chart.symm z)‖ < ε := by
  let δ := min ε (P.radius / 2)
  have hδ : 0 < δ := lt_min hε (half_pos P.radius_pos)
  have hδR : δ < P.radius := (min_le_right _ _).trans_lt (half_lt_self P.radius_pos)
  let K := P.core ∪ {q ∈ P.chart.source | δ ≤ ‖P.chart q‖}
  obtain ⟨r, hr, _, havoid⟩ := puncture_small_avoids_compact S Q K (P.truncations δ hδ hδR)
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  have hn := havoid z hz
  have hs : Q.chart.symm z ∈ P.chart.source := by
    rw [P.complement]
    exact fun h ↦ hn (Or.inl h)
  refine ⟨hs, ?_⟩
  have hsmall : ‖P.chart (Q.chart.symm z)‖ < δ := by
    apply lt_of_not_ge
    exact fun h ↦ hn (Or.inr ⟨hs, h⟩)
  exact hsmall.trans_le (min_le_left _ _)

end Palomar.Paper1.Bridge
