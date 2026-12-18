module

public import SteklovLean.RegularEndClassicalFlux

@[expose] public section

/-! # The physical flux formula from classical differentiated expansions
The expansion is stated using actual ordinary derivatives of the original
scalar pullback. For C1 functions on the original end, covector agreement
and all per-cut integrability are proved, rather than separate inputs.
Constructing such regular representatives and expansions for the full weak
harmonic space is a separate analytic obligation.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold RealInnerProductSpace Interval Topology
namespace SteklovLean.RegularEndClassicalAsymptoticFlux
open ImmersionCoordinates RegularEndCompactCore RegularEndTangentFrame RegularEndSectionConormal
open RegularEndSectionCurve RegularEndSectionLength RegularEndRadialFlux RegularEndGraph
open RegularEndAsymptoticJetBounds RegularEndAsymptoticFlux RegularEndClassicalPullback
open RegularEndClassicalFlux EndAsymptoticData

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The displayed six terms with uniform value, actual radial derivative and
actual angular derivative remainder orders on all sufficiently large radii. -/
def HasExpansion (D : ExteriorRegularGraphEnd F) (u : M → ℝ) (c : OneEndData) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ r : Ioi (max D.R 1) in atTop,
    ∀ θ ∈ Ι 0 (2 * Real.pi), RemainderBound c E r.1 θ
      (pullback D u (polarBase r.1 θ))
      (deriv (fun s ↦ pullback D u (polarBase s θ)) r.1)
      (deriv (fun t ↦ pullback D u (polarBase r.1 t)) θ)

/-- The remainder contract on actual covectors follows from the ordinary
derivative expansion and source C1 regularity. -/
theorem sectionRemainderBound_of_derivatives (D : ExteriorRegularGraphEnd F) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) {r : ℝ} (hRr : D.R < r) (hr : 1 < r)
    (c : OneEndData) (E θ : ℝ)
    (h : RemainderBound c E r θ (pullback D u (polarBase r θ))
      (deriv (fun s ↦ pullback D u (polarBase s θ)) r)
      (deriv (fun t ↦ pullback D u (polarBase r t)) θ)) :
    SectionRemainderBound D hRr hr c E u (mvfderiv I u) θ := by
  rw [(hasDerivAt_radial D hu hRr hr θ).deriv,
    (hasDerivAt_angular D hu hRr hr θ).deriv] at h
  have he := pullback_chart D u (circleBase hRr hr θ)
  change pullback D u (polarBase r θ) = u (circlePoint D hRr hr θ) at he
  rw [he] at h
  exact h

variable [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The original ordinary physical flux has exactly the paper's coefficient
value. The only function hypotheses are C1 regularity on the original end and
the stated differentiated expansions; integrability and derivative agreement
are conclusions of the preceding source constructions. -/
theorem tendsto_physical_flux (D : ExteriorRegularGraphEnd F) {u v : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet) (hv : ContMDiffOn I 𝓘(ℝ, ℝ) 1 v D.endSet)
    (c d : OneEndData) (heU : HasExpansion D u c) (heV : HasExpansion D v d) :
    Tendsto (fun r : Ioi (max D.R 1) ↦
      ∫ p, fluxDensity D u v (mvfderiv I u) (mvfderiv I v) p
        ∂lengthMeasure D (max_lt_iff.mp r.2).1 (max_lt_iff.mp r.2).2)
      atTop (𝓝 (omega c d)) := by
  obtain ⟨Eᵤ, hEᵤ, hU⟩ := heU
  obtain ⟨Eᵥ, hEᵥ, hV⟩ := heV
  apply RegularEndAsymptoticFluxLimit.tendsto_physical_flux D c d hEᵤ hEᵥ
    u v (mvfderiv I u) (mvfderiv I v)
  filter_upwards [hU, hV] with r hrU hrV
  let hRr : D.R < r.1 := (max_lt_iff.mp r.2).1
  let hr : 1 < r.1 := (max_lt_iff.mp r.2).2
  exact ⟨fun θ hθ ↦ sectionRemainderBound_of_derivatives D hu hRr hr c Eᵤ θ (hrU θ hθ),
    fun θ hθ ↦ sectionRemainderBound_of_derivatives D hv hRr hr d Eᵥ θ (hrV θ hθ),
    intervalIntegrable_flux D hu hv hRr hr 0 (2 * Real.pi)⟩

/-- The same source hypotheses produce the ordinary limit of the unchanged
cutFlux used by the existing full weak Green identification. -/
theorem tendsto_cutFlux (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    {u v : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D.endSet)
    (hv : ContMDiffOn I 𝓘(ℝ, ℝ) 1 v D.endSet)
    (c d : OneEndData) (heU : HasExpansion D u c) (heV : HasExpansion D v d) :
    Tendsto (cutFlux D hRS u v (mvfderiv I u) (mvfderiv I v)) atTop (𝓝 (omega c d)) :=
  RegularEndAsymptoticFluxLimit.tendsto_cutFlux_of_physical_limit D hRS
    u v (mvfderiv I u) (mvfderiv I v) (omega c d) (tendsto_physical_flux D hu hv c d heU heV)

end SteklovLean.RegularEndClassicalAsymptoticFlux

/-- info: 'SteklovLean.RegularEndClassicalAsymptoticFlux.HasExpansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalAsymptoticFlux.HasExpansion

/-- info: 'SteklovLean.RegularEndClassicalAsymptoticFlux.sectionRemainderBound_of_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalAsymptoticFlux.sectionRemainderBound_of_derivatives

/-- info: 'SteklovLean.RegularEndClassicalAsymptoticFlux.tendsto_physical_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalAsymptoticFlux.tendsto_physical_flux

/-- info: 'SteklovLean.RegularEndClassicalAsymptoticFlux.tendsto_cutFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClassicalAsymptoticFlux.tendsto_cutFlux
