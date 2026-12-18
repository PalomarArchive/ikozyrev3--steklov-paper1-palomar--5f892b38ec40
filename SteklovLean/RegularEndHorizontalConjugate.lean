module

public import SteklovLean.PolarPrimitiveDescent
public import SteklovLean.RegularEndHorizontalPeriod

@[expose] public section

/-! # A C2 horizontal conjugate on the entire original regular end

The periodic cover primitive is constructed from original geometric minimality,
then descended with proved C2 regularity across the angular seam. Its physical
reading is C2 on the original end and has the exact original graph one-form
on the original tangent frame. No conjugate or coordinate PDE is supplied.
Global injectivity and quantitative asymptotic estimates remain separate tasks.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold Topology
namespace SteklovLean.RegularEndHorizontalConjugate
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndGraph
open RegularEndCompactCore RegularEndClosedTail RegularEndSmoothParametrization
open RegularEndHorizontalClosedForm RegularEndHorizontalCover RegularEndHorizontalPeriod
open RegularEndTangentFrame

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- The minimal graph equation constructs a single-valued C2 horizontal
conjugate on the entire exterior base. -/
theorem exists_horizontal_conjugate_of_minimalGraphEquation
    (D : ExteriorRegularGraphEnd F)
    (hgraph : RegularEndMinimalHeightTrace.MinimalGraphEquation D) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ 2 u {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      (∀ x : positiveExteriorBase D.R, HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) 2 (u ∘ frameBase D) D.endSet ∧
      ∀ (x : positiveExteriorBase D.R) (a : WithLp 2 (ℝ × ℝ)),
        mvfderiv I (u ∘ frameBase D) (D.chart x : M) (tangentFrame D x a) =
          horizontalConjugateForm D.f x.1 a := by
  obtain ⟨v, hv, hdv, hp, _, _⟩ :=
    exists_periodic_horizontal_primitive_of_minimalGraphEquation D hgraph
  have hR : 0 < max D.R 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨u, hu, _, hdu⟩ := PolarPrimitiveDescent.exists_contDiffOn_primitive
    (W := horizontalConjugateForm D.f) hR hv hp hdv
  have hu' : ContDiffOn ℝ 2 u {x | D.R < ‖x‖ ∧ 1 < ‖x‖} := by
    simpa only [max_lt_iff] using hu
  have hdu' (x : positiveExteriorBase D.R) :
      HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1 :=
    hdu x.1 (max_lt x.2.1 x.2.2)
  refine ⟨u, hu', hdu', ?_, ?_⟩
  · intro p hp
    let x := D.chart.symm ⟨p, hp⟩
    have hx : (D.chart x : M) = p := by simp [x]
    have hb : D.R < ‖frameBase D p‖ ∧ 1 < ‖frameBase D p‖ := by
      rw [← hx, frameBase_chart]
      exact x.2
    exact ((hu'.contDiffAt ((isOpen_positiveExteriorBase_set D.R).mem_nhds hb)).contMDiffAt.comp p
      (contMDiff_frameBase D p)).contMDiffWithinAt
  · intro x a
    have huAt : DifferentiableAt ℝ u (frameBase D (D.chart x : M)) := by
      rw [frameBase_chart]
      exact (hdu' x).differentiableAt
    rw [mvfderiv_comp_apply _ huAt.mdifferentiableAt
      ((contMDiff_frameBase D).mdifferentiable (by norm_num) _)]
    have hframe := congrArg (fun A ↦ A a) (mvfderiv_frameBase_tangentFrame D x)
    change mvfderiv I (frameBase D) (D.chart x : M) (tangentFrame D x a) = a at hframe
    simp only [mvfderiv, mfderiv_eq_fderiv]
    change fderiv ℝ u (frameBase D (D.chart x : M))
      (mvfderiv I (frameBase D) (D.chart x : M) (tangentFrame D x a)) = _
    rw [frameBase_chart, (hdu' x).fderiv, hframe]

/-- Original minimal end geometry constructs a single-valued C2 horizontal
conjugate on the entire exterior base, with exact derivative and C2 physical
reading on the original end. All tangent readings use the original immersion. -/
theorem exists_horizontal_conjugate (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ 2 u {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      (∀ x : positiveExteriorBase D.R,
        HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) 2 (u ∘ frameBase D) D.endSet ∧
      ∀ (x : positiveExteriorBase D.R) (a : WithLp 2 (ℝ × ℝ)),
        mvfderiv I (u ∘ frameBase D) (D.chart x : M) (tangentFrame D x a) =
          horizontalConjugateForm D.f x.1 a :=
  exists_horizontal_conjugate_of_minimalGraphEquation D
    (RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal)

end SteklovLean.RegularEndHorizontalConjugate

/-- info: 'SteklovLean.RegularEndHorizontalConjugate.exists_horizontal_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalConjugate.exists_horizontal_conjugate

/-- info: 'SteklovLean.RegularEndHorizontalConjugate.exists_horizontal_conjugate_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalConjugate.exists_horizontal_conjugate_of_minimalGraphEquation
