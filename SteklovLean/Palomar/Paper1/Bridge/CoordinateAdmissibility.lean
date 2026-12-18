module

public import SteklovLean.Palomar.Paper1.Bridge.GrowthTransport

@[expose] public section

/-! B3.9: all actual coordinate functions are admissible in every public puncture. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean RegularEndSmoothConformalEnd RegularEndConformalEmbedding
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

theorem coordinate_admissible_any_puncture (i : Fin 3) :
    Admissible S P (fun q ↦ S.position q i) := by
  obtain ⟨A, geom, hm, _⟩ := exists_article_geometry S
  let P₀ := geometryPuncture S geom hm
  obtain ⟨c, hc⟩ := finite_smooth_original_coordinate_hasCoefficients
    (fun _ : Unit ↦ articleGraphEnd S) A (EuclideanSpace.proj i)
  have hP₀ : Admissible S P₀ (fun q ↦ S.position q i) := by
    obtain ⟨B, hB⟩ := hc ()
    refine ⟨S.minimal i, WithLp.toLp 2 (c ()), B, fun z hz hzR ↦ ?_⟩
    have hzt : z ∈ ball (0 : ℂ) (targetRadius (A ()).D)⁻¹ \ {0} := by
      refine ⟨?_, by simpa using norm_pos_iff.mp hz⟩
      have hR : ‖z‖ < P₀.radius := hzR.trans (half_lt_self P₀.radius_pos)
      change ‖z‖ < (targetRadius (A ()).D)⁻¹ at hR
      simpa only [mem_ball, dist_zero_right] using hR
    have h := hB z hzt
    change |S.position ((A ()).puncture.symm z) i -
      HigherOrderPuncturePrincipalParts.principalPart 1 (c ()) z| ≤ B at h
    change |S.position ((A ()).puncture.symm z) i - principal (WithLp.toLp 2 (c ())) z| ≤ B
    simpa only [principal_one] using h
  exact (admissible_iff_any_puncture S P₀ P _).mp hP₀

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.coordinate_admissible_any_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.coordinate_admissible_any_puncture
