module

public import SteklovLean.Palomar.Paper1.Bridge.GrowthDictionary

@[expose] public section

/-! Admissibility of globally harmonic fields is independent of the actual puncture. -/
noncomputable section
set_option autoImplicit false
open Manifold Set Metric Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalPunctureCoordinateOverlap ConformalPunctureCoordinateGerms
open ConformalPunctureCoordinateInvariance
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P Q : Puncture S)

def punctureOverlap (order : Unit → ℕ) : ConformalCoordinateGermOverlap order where
  toFun := fun _ ↦ punctureChange S P Q
  invFun := fun _ ↦ punctureChange S Q P
  to_conformal := fun _ ↦ punctureChange_conformalGerm S P Q
  inv_conformal := fun _ ↦ punctureChange_conformalGerm S Q P
  left_inv := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
      (punctureChange_eventually_leftInverse S P Q)
    refine ⟨fun _ ↦ r, fun _ ↦ hr, fun _ z hz ↦ ?_⟩
    exact h (by simpa only [mem_ball, dist_zero_right] using hz.1)
  right_inv := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
      (punctureChange_eventually_leftInverse S Q P)
    refine ⟨fun _ ↦ r, fun _ ↦ hr, fun _ z hz ↦ ?_⟩
    exact h (by simpa only [mem_ball, dist_zero_right] using hz.1)

theorem puncture_reading_germ_eq (u : M → ℝ) :
    ∃ T : Unit → ℝ, (∀ l, 0 < T l) ∧ ∀ l,
      EqOn (pullbackReadings (punctureOverlap S P Q (fun _ ↦ 1)).toFun
        (punctureReading S P u) l) (punctureReading S Q u l)
        (ball (0 : ℂ) (T l) \ {0}) := by
  obtain ⟨r, hr, htail⟩ := puncture_charts_cofinal S P Q 1 (by norm_num)
  refine ⟨fun _ ↦ r, fun _ ↦ hr, fun _ z hz ↦ ?_⟩
  have hs := (htail z hz).1
  have hz0 : z ≠ 0 := by simpa using hz.2
  change u (P.chart.symm (punctureChange S P Q z)) = u (Q.chart.symm z)
  rw [punctureChange, Function.update_of_ne hz0]
  exact congrArg u (P.chart.left_inv hs)

theorem admissible_iff_any_puncture (u : M → ℝ) :
    Admissible S P u ↔ Admissible S Q u := by
  by_cases hu : Harmonic S.position u
  · rw [admissible_iff_germ S P u hu, admissible_iff_germ S Q u hu]
    exact (admissibleGerm_iff_conformalOverlap _ (punctureOverlap S P Q (fun _ ↦ 1))
      (punctureReading S P u)).trans
        (hasCoefficientsGerm_congr _ (puncture_reading_germ_eq S P Q u))
  · exact ⟨fun h ↦ False.elim (hu h.1), fun h ↦ False.elim (hu h.1)⟩

end Palomar.Paper1.Bridge
