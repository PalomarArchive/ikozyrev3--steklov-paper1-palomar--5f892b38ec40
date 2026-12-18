module

public import SteklovLean.RiemannianIsothermalLiftTransition
public import SteklovLean.RiemannianIsothermalTangentMetric

@[expose] public section

/-! H3: transfer an oriented source atlas to the actual isothermal charts
constructed from the same smooth Riemannian metric. -/

noncomputable section
set_option autoImplicit false
open Bundle Manifold Module OpenPartialHomeomorph
open scoped ContDiff Topology

namespace SteklovLean.HuberH3ConstructedAtlasOrientation

open HuberH3CoordinateDeterminants RiemannianIsothermalManifoldLift
  RiemannianIsothermalLiftTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The selected original extended charts have the positive transition sign
of the given smooth orientation. Differentiability is included explicitly so
the statement records the actual coordinate change whose sign is used. -/
def PositiveExtChartTransitions (bE : Basis (Fin 2) ℝ E) : Prop :=
  ∀ (c d : M) (y : E),
    y ∈ ((extChartAt I c).symm.trans (extChartAt I d)).source →
      DifferentiableAt ℝ
          (fun x : E => extChartAt I d ((extChartAt I c).symm x)) y ∧
        0 < coordinateDeterminant bE bE
          (fderiv ℝ (fun x : E => extChartAt I d ((extChartAt I c).symm x)) y).toLinearMap

/-- If each actual local isothermal chart is positively oriented in the
original model coordinates, then the charts lifted back to the original
manifold form a positive atlas whenever the source extended charts are
oriented. The intermediate source transition, both carriers, and all bases
remain explicit. -/
theorem lifted_isothermal_transitions_positive
    (bE : Basis (Fin 2) ℝ E)
    (bR : Basis (Fin 2) ℝ (ℝ × ℝ))
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE)
    (f : M → OpenPartialHomeomorph E (ℝ × ℝ))
    (hcenter : ∀ c : M, extChartAt I c c ∈ (f c).source)
    (hsub : ∀ c : M, (f c).source ⊆ ClosableManifold.chartU I c)
    (hf : ∀ c : M, ContDiffOn ℝ 1 (f c) (f c).source)
    (hfi : ∀ c : M, ContDiffOn ℝ 1 (f c).symm (f c).target)
    (hdet : ∀ (c : M) (y : E), y ∈ (f c).source →
      0 < coordinateDeterminant bE bR
        (fderiv ℝ (f c) y).toLinearMap) :
    (∀ c : M, c ∈ (lift I c (f c) (hsub c)).source) ∧
      ∀ (c d : M) (z : ℝ × ℝ),
        z ∈ ((lift I c (f c) (hsub c)).symm.trans
          (lift I d (f d) (hsub d))).source →
        0 < coordinateDeterminant bR bR
          (fderiv ℝ ((lift I d (f d) (hsub d)) ∘
            (lift I c (f c) (hsub c)).symm) z).toLinearMap := by
  constructor
  · intro c
    have htarget := ClosableManifold.chartU_subset_target I c
      (hsub c (hcenter c))
    have hsource : c ∈ (extChartAt I c).source := by
      simpa only [extChartAt_to_inv] using (extChartAt I c).map_target htarget
    change c ∈ (extChartAt I c).source ∧
      extChartAt I c c ∈ (f c).source
    exact ⟨hsource, hcenter c⟩
  · intro c d z hz
    have hz' : z ∈ (lift I c (f c) (hsub c)).target ∧
        (lift I c (f c) (hsub c)).symm z ∈
          (lift I d (f d) (hsub d)).source := by
      simpa only [OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, Set.mem_inter_iff,
        Set.mem_preimage] using hz
    have hzTarget : z ∈ (f c).target := by
      have h := hz'.1
      change z ∈ ((extChartAt I c).trans (f c).toPartialEquiv).target at h
      rw [target_eq I c (f c) (hsub c)] at h
      exact h
    have hzSource : (lift I c (f c) (hsub c)).symm z ∈
        (extChartAt I d).source ∧
          extChartAt I d ((lift I c (f c) (hsub c)).symm z) ∈ (f d).source := by
      have h := hz'.2
      change (lift I c (f c) (hsub c)).symm z ∈ (extChartAt I d).source ∧
        extChartAt I d ((lift I c (f c) (hsub c)).symm z) ∈ (f d).source at h
      exact h
    have hzSource' :
        extChartAt I d ((extChartAt I c).symm ((f c).symm z)) ∈ (f d).source := by
      exact (lift_symm_apply I c (f c) (hsub c) z) ▸ hzSource.2
    have hzModelTarget : (f c).symm z ∈ (extChartAt I c).target :=
      ClosableManifold.chartU_subset_target I c (hsub c ((f c).map_target hzTarget))
    have hzModelTransition :
        (f c).symm z ∈ ((extChartAt I c).symm.trans (extChartAt I d)).source :=
      ⟨hzModelTarget, by
        have h := hzSource.1
        rw [lift_symm_apply I c (f c) (hsub c) z] at h
        exact h⟩
    obtain ⟨hτ, hτdet⟩ := hsource c d ((f c).symm z) hzModelTransition
    exact RiemannianIsothermalLiftTransition.lifted_transition_determinant_pos
      I bE bR (f c) (f d)
      (hsub c) (hsub d) (hf c) (hf d) (hfi c) hzTarget hzSource'
      hτ hτdet (hdet d _ hzSource') (hdet c _ ((f c).map_target hzTarget))

/-- The intrinsic metric constructs an everywhere-covering isothermal atlas
whose actual lifted chart transitions preserve the selected orientation.
The only orientation input is positivity of the original extended-chart
transitions; each local isothermal chart and its positive Jacobian are
constructed from the same original metric. -/
theorem exists_positive_isothermal_atlas [I.Boundaryless]
    (bE : Basis (Fin 2) ℝ E)
    (hsource : PositiveExtChartTransitions (I := I) (M := M) bE) :
    ∃ p : M → OpenPartialHomeomorph M (ℝ × ℝ),
      ∃ κ : M → (ℝ × ℝ) → ℝ,
        (∀ c : M, c ∈ (p c).source) ∧
        (∀ c : M,
          ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ (p c) (p c).source ∧
          ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ (p c).symm (p c).target ∧
          ∀ z ∈ (p c).target, 0 < κ c z ∧
            ∀ ξ η : ℝ × ℝ,
              metricOn I ((p c).symm z)
                (mfderiv 𝓘(ℝ,ℝ × ℝ) I (p c).symm z ξ)
                (mfderiv 𝓘(ℝ,ℝ × ℝ) I (p c).symm z η) =
                κ c z * (ξ.1 * η.1 + ξ.2 * η.2)) ∧
        ∀ (c d : M) (z : ℝ × ℝ),
          z ∈ ((p c).symm.trans (p d)).source →
            0 < coordinateDeterminant (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)
              (fderiv ℝ ((p d) ∘ (p c).symm) z).toLinearMap := by
  have hchart (c : M) :
      ∃ f : OpenPartialHomeomorph E (ℝ × ℝ),
        extChartAt I c c ∈ f.source ∧
        f.source ⊆ ClosableManifold.chartU I c ∧
        ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target ∧
        (∀ y ∈ f.source, 0 <
          RiemannianConstructedIsothermalChart.factor I bE c f y ∧
          MinimalConformalMetricFactor.pairForm (fderiv ℝ f y) =
            RiemannianConstructedIsothermalChart.factor I bE c f y •
              chartMetric I c ((extChartAt I c).symm y)) ∧
        (∀ z ∈ f.target, ∀ ξ η : ℝ × ℝ,
          chartMetric I c ((extChartAt I c).symm (f.symm z))
            (fderiv ℝ f.symm z ξ) (fderiv ℝ f.symm z η) =
            (RiemannianConstructedIsothermalChart.factor I bE c f (f.symm z))⁻¹ *
              (ξ.1 * η.1 + ξ.2 * η.2)) ∧
        (∀ y ∈ f.source,
          0 < (LinearMap.toMatrix bE (Basis.finTwoProd ℝ)
            (fderiv ℝ f y).toLinearMap).det) := by
    apply RiemannianConstructedIsothermalChart.exists_isothermal_chart
    refine ⟨mem_extChartAt_target c, ?_⟩
    rw [ModelWithCorners.range_eq_univ]
    simp
  choose f hcenter hsub hf hfi hmetric hinv hdet using hchart
  let p : M → OpenPartialHomeomorph M (ℝ × ℝ) :=
    fun c => lift I c (f c) (hsub c)
  let κ : M → (ℝ × ℝ) → ℝ := fun c z =>
    (RiemannianConstructedIsothermalChart.factor I bE c (f c) ((f c).symm z))⁻¹
  have hdet' (c : M) (y : E) (hy : y ∈ (f c).source) :
      0 < coordinateDeterminant bE (Basis.finTwoProd ℝ)
        (fderiv ℝ (f c) y).toLinearMap := by
    change 0 < (LinearMap.toMatrix bE (Basis.finTwoProd ℝ)
      (fderiv ℝ (f c) y).toLinearMap).det
    exact hdet c y hy
  refine ⟨p, κ, ?_, ?_, ?_⟩
  · intro c
    simpa only [p] using
      (lifted_isothermal_transitions_positive I bE (Basis.finTwoProd ℝ)
        hsource f hcenter hsub (fun c => (hf c).of_le (by norm_num))
        (fun c => (hfi c).of_le (by norm_num)) hdet').1 c
  · intro c
    have hs := lift_smooth I c (f c) (hsub c) (hf c) (hfi c)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [p] using hs.1
    · simpa only [p] using hs.2
    · intro z hz
      have hz' : z ∈ (f c).target := by
        change z ∈ ((extChartAt I c).trans (f c).toPartialEquiv).target at hz
        rw [target_eq I c (f c) (hsub c)] at hz
        exact hz
      refine ⟨inv_pos.mpr ((hmetric c ((f c).symm z) ((f c).map_target hz')).1), ?_⟩
      intro ξ η
      rw [RiemannianIsothermalTangentMetric.inverse_lift_metric
        I c (f c) (hsub c) (hfi c) hz']
      exact hinv c z hz' ξ η
  · simpa only [p] using
      (lifted_isothermal_transitions_positive I bE (Basis.finTwoProd ℝ)
        hsource f hcenter hsub (fun c => (hf c).of_le (by norm_num))
        (fun c => (hfi c).of_le (by norm_num)) hdet').2

end SteklovLean.HuberH3ConstructedAtlasOrientation

/-! Axiom guards for the geometric atlas adapter. -/

/-- info: 'SteklovLean.HuberH3ConstructedAtlasOrientation.lifted_isothermal_transitions_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3ConstructedAtlasOrientation.lifted_isothermal_transitions_positive

/-- info: 'SteklovLean.HuberH3ConstructedAtlasOrientation.exists_positive_isothermal_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3ConstructedAtlasOrientation.exists_positive_isothermal_atlas
