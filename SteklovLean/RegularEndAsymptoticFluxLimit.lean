module

public import SteklovLean.RegularEndAsymptoticFlux

@[expose] public section

/-! # Ordinary physical flux limit from the stated asymptotic expansions
This is an existence theorem for the ordinary, unaveraged flux. The fixed
expansion constants and per-cut integrability are explicit source hypotheses;
their construction for all full weak harmonic inputs remains separate.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold RealInnerProductSpace Interval Topology
namespace SteklovLean.RegularEndAsymptoticFluxLimit
open ImmersionCoordinates RegularEndCompactCore RegularEndSectionLength RegularEndRadialFlux
open RegularEndPolarFlux RegularEndAsymptoticFlux EndAsymptoticData
open RegularEndRadialProduct RegularEndFramedConstruction

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I} [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Fixed uniform differentiated asymptotic expansions and per-cut
integrability imply existence of the original physical-radius flux limit,
with exactly the paper's six-coefficient value. No flux limit is assumed. -/
theorem tendsto_physical_flux (D : ExteriorRegularGraphEnd F) (c d : OneEndData)
    {Eᵤ Eᵥ : ℝ} (hEᵤ : 0 ≤ Eᵤ) (hEᵥ : 0 ≤ Eᵥ)
    (u v : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (h : ∀ᶠ r : Ioi (max D.R 1) in atTop,
      let hRr : D.R < r.1 := (max_lt_iff.mp r.2).1
      let hr : 1 < r.1 := (max_lt_iff.mp r.2).2
      (∀ θ ∈ Ι 0 (2 * Real.pi), SectionRemainderBound D hRr hr c Eᵤ u du θ) ∧
        (∀ θ ∈ Ι 0 (2 * Real.pi), SectionRemainderBound D hRr hr d Eᵥ v dv θ) ∧
        IntervalIntegrable (polarFluxDensity D hRr hr u v du dv) volume 0 (2 * Real.pi) ∧
        IntervalIntegrable (fun θ ↦ r.1 * radialWronskian D hRr hr u v du dv θ)
          volume 0 (2 * Real.pi)) :
    Tendsto (fun r : Ioi (max D.R 1) ↦
      ∫ p, fluxDensity D u v du dv p ∂lengthMeasure D (max_lt_iff.mp r.2).1 (max_lt_iff.mp r.2).2)
      atTop (𝓝 (omega c d)) := by
  have hval : Tendsto (fun r : Ioi (max D.R 1) ↦ (r : ℝ)) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  have hfar : ∀ᶠ r : Ioi (max D.R 1) in atTop, 2 * D.R < r.1 :=
    hval.eventually (eventually_gt_atTop (2 * D.R))
  have hlog : ∀ᶠ r : Ioi (max D.R 1) in atTop, 1 ≤ Real.log r.1 :=
    (Real.tendsto_log_atTop.comp hval).eventually (eventually_ge_atTop 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_fluxErrorBound D c d Eᵤ Eᵥ).comp hval)
  filter_upwards [h, hfar, hlog] with r hr hfr hlr
  exact integral_flux_error D (max_lt_iff.mp r.2).1 (max_lt_iff.mp r.2).2 hfr hlr
    c d hEᵤ hEᵥ u v du dv hr.1 hr.2.1 hr.2.2.1 hr.2.2.2

/-- A physical-radius limit is a limit of the unchanged `cutFlux` used by the
full weak Green theorem, through its original logarithmic parametrization. -/
theorem tendsto_cutFlux_of_physical_limit (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (u v : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (L : ℝ)
    (hlim : Tendsto (fun r : Ioi (max D.R 1) ↦
      ∫ p, fluxDensity D u v du dv p ∂lengthMeasure D (max_lt_iff.mp r.2).1 (max_lt_iff.mp r.2).2)
      atTop (𝓝 L)) :
    Tendsto (cutFlux D hRS u v du dv) atTop (𝓝 L) := by
  let ρ (t : RadialDomain (framedDatum D hRS).R) : Ioi (max D.R 1) :=
    ⟨Real.exp t.1, max_lt_iff.mpr ⟨
      RegularEndSectionCylinder.originalRadius_lt_exp D hRS
        ⟨t.1, (max_lt_iff.mp (show max (Real.log (framedDatum D hRS).R) 0 < t.1 from t.2)).1⟩,
      Real.one_lt_exp_iff.mpr
        (max_lt_iff.mp (show max (Real.log (framedDatum D hRS).R) 0 < t.1 from t.2)).2⟩⟩
  have hρ : Tendsto ρ atTop atTop := tendsto_Ioi_atTop.mpr
    (RegularEndRadialAverageLimit.tendsto_exp_radial_atTop (framedDatum D hRS).R)
  have he (t : RadialDomain (framedDatum D hRS).R) : cutFlux D hRS u v du dv t =
      ∫ p, fluxDensity D u v du dv p ∂lengthMeasure D
        (max_lt_iff.mp (ρ t).2).1 (max_lt_iff.mp (ρ t).2).2 := by
    rw [cutFlux_eq_polar D hRS u v du dv t 0, integral_flux_eq_polar D _ _ u v du dv 0]
  apply (hlim.comp hρ).congr'
  exact Eventually.of_forall fun t ↦ (he t).symm

end SteklovLean.RegularEndAsymptoticFluxLimit

/-- info: 'SteklovLean.RegularEndAsymptoticFluxLimit.tendsto_physical_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticFluxLimit.tendsto_physical_flux

/-- info: 'SteklovLean.RegularEndAsymptoticFluxLimit.tendsto_cutFlux_of_physical_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndAsymptoticFluxLimit.tendsto_cutFlux_of_physical_limit
