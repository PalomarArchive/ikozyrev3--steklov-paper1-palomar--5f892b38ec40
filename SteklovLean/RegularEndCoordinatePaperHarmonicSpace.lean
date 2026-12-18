module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.RegularEndPlanarSpecialization
public import SteklovLean.ConformalSmoothHarmonicSpace

@[expose] public section

/-! # Ambient coordinates in the conformal paper's harmonic space

An exterior FBMS is smooth, while the reusable low-level immersion carrier
stores only the C2 regularity needed for its geometric constructions.  This
file adds the article's global smoothness as an explicit premise and combines
it with minimality and the finite-family regular-end construction.  The
result is literal membership of all three original ambient coordinates in
`paperHarmonicSpace` at constant order one.
-/

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndCoordinatePaperHarmonicSpace

open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita
open ImmersionMinimalCoordinates
open RegularEndArticleCarrier RegularEndOrderOneAdmissibility
open ConformalGlobalAdmissibleSpace ConformalSmoothHarmonicSpace
open RiemannianCoordinateLaplacian

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H}
  [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- Minimality makes every original ambient coordinate intrinsically
harmonic for the explicit immersion-induced metric. -/
theorem intrinsicLaplacianOf_immersionCoordinate_eq_zero
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) (i : Fin 3) (q : M) :
    intrinsicLaplacianOf I (pullbackContMDiffRiemannianMetric F)
      (C2Immersion.immersionCoordinate F i) q = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ))
      (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 (WithLp 2 (ℝ × ℝ))
      (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hgrad := (ContGrad.contMDiff_grad_of_contMDiff_two I
    (C2Immersion.immersionCoordinate_contMDiff_two F i) q).mdifferentiableAt one_ne_zero
  have hagree := inducedLeviConnection_agree_at F
    (RiemannianLeviCivita.connection (M := M) I)
    (RiemannianLeviCivita.connection_metric (M := M) I)
    (RiemannianLeviCivita.connection_torsion_eq_zero (M := M) I) hgrad
  have hzero := all_coordinateLaplacians_eq_zero_of_minimal F hE hminimal i q
  unfold intrinsicLaplacianOf CovariantHessian.laplacian CovariantHessian.hessian
  rw [← hagree]
  simpa only [CovariantHessian.laplacian, CovariantHessian.hessian] using hzero

/-- If the original immersion is globally smooth, so are all its ambient
coordinate functions.  This is the smoothness premise present in the
article's notion of an exterior FBMS and absent from the deliberately C2
low-level carrier. -/
theorem immersionCoordinate_contMDiff_top
    (hSmooth : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun) (i : Fin 3) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (C2Immersion.immersionCoordinate F i) := by
  exact (ambientCoordinate i).contMDiff.comp hSmooth

/-- For any finite family of article regular ends, every original ambient
coordinate belongs to the literal smooth harmonic space `H` with constant
end order one. -/
theorem immersionCoordinate_mem_paperHarmonicSpace
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (data : ∀ l : J, ArticleOrderOneEndData (G l))
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE)
    (hSmooth : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (i : Fin 3) :
    C2Immersion.immersionCoordinate F i ∈
      paperHarmonicSpace I (fun _ : J ↦ 1) (fun l ↦ (data l).radius)
        (fun l ↦ (data l).puncture) (pullbackContMDiffRiemannianMetric F) := by
  rw [mem_paperHarmonicSpace_iff]
  refine ⟨immersionCoordinate_contMDiff_top hSmooth i, ?_, ?_⟩
  · exact intrinsicLaplacianOf_immersionCoordinate_eq_zero hE hminimal i
  · simpa [chartReadings, ambientLinearReading,
      C2Immersion.immersionCoordinate] using
      finite_original_coordinate_hasCoefficients G data (ambientCoordinate i)

/-- The preceding conclusion is available directly from the article end
hypotheses: the finite family of genuine puncture charts and all coefficient
blocks are constructed rather than supplied. -/
theorem exists_family_all_immersionCoordinates_mem_paperHarmonicSpace
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE)
    (hSmooth : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    ∃ data : ∀ l : J, ArticleOrderOneEndData (G l),
      ∀ i : Fin 3,
        C2Immersion.immersionCoordinate F i ∈
          paperHarmonicSpace I (fun _ : J ↦ 1) (fun l ↦ (data l).radius)
            (fun l ↦ (data l).puncture)
            (pullbackContMDiffRiemannianMetric F) := by
  let data : ∀ l : J, ArticleOrderOneEndData (G l) :=
    Classical.choice (finite_articleOrderOneEndData_nonempty G hE hminimal)
  exact ⟨data, fun i ↦ immersionCoordinate_mem_paperHarmonicSpace
    G data hE hminimal hSmooth i⟩

end SteklovLean.RegularEndCoordinatePaperHarmonicSpace

section AxiomCheck

open SteklovLean.RegularEndCoordinatePaperHarmonicSpace

/-- info: 'SteklovLean.RegularEndCoordinatePaperHarmonicSpace.exists_family_all_immersionCoordinates_mem_paperHarmonicSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_family_all_immersionCoordinates_mem_paperHarmonicSpace

end AxiomCheck
