module

public import SteklovLean.GraphConformalHarmonic
public import SteklovLean.RegularEndGlobalConformalChart
public import SteklovLean.RegularEndPhysicalChart
public import SteklovLean.ExteriorCylinderHarmonic
public import SteklovLean.HarmonicPlaneRegularity

@[expose] public section

/-! # Actual immersion coordinates are harmonic in the global end chart

Minimality of the original immersion supplies the original graph equation.
The true inverse conformal map, the actual graph identification and the
original affine ambient frame then transfer this to the original immersion.
No weighted-kernel membership of any coordinate is assumed.
-/
noncomputable section
open Set Filter Manifold Bundle InnerProductSpace
open scoped ContDiff Topology Manifold Laplacian
namespace SteklovLean.RegularEndCoordinateHarmonic
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndGraph
open RegularEndCompactCore RegularEndConformalEmbedding RegularEndConjugateAsymptotics
open RegularEndPhysicalChart RegularEndCartesianParametrization RegularEndClosedTail
open HorizontalConjugateMetric RegularEndFirstDerivativeCompatibility RegularEndCoordinateGrowth
open RegularEndSmoothParametrization

private theorem harmonic_graph {g : (WithLp 2 (ℝ × ℝ)) → (WithLp 2 (ℝ × ℝ))} {f : (WithLp 2 (ℝ × ℝ)) → ℝ} {U : Set (WithLp 2 (ℝ × ℝ))}
    (hg : HarmonicOnNhd g U) (hf : HarmonicOnNhd (f ∘ g) U) :
    HarmonicOnNhd (graphMap f ∘ g) U := by
  let A := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ
  let L₀ := A.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (WithLp 2 (ℝ × ℝ)) ℝ)
  let L₁ := A.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (WithLp 2 (ℝ × ℝ)) ℝ)
  have h := (hg.comp_CLM L₀).add (hf.comp_CLM L₁)
  have heq : (L₀ ∘ g) + (L₁ ∘ (f ∘ g)) = graphMap f ∘ g := by
    funext x
    apply A.injective
    simp [L₀, L₁, A, graphMap]
  rw [heq] at h
  exact h

private theorem harmonic_affine {g : (WithLp 2 (ℝ × ℝ)) → Ambient3} {U : Set (WithLp 2 (ℝ × ℝ))}
    (hg : HarmonicOnNhd g U) (A : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) :
    HarmonicOnNhd (A ∘ g) U := by
  let L := A.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have h := (hg.comp_CLM L).add (harmonicOnNhd_const (A 0))
  have heq : (L ∘ g) + (fun _ ↦ A 0) = A ∘ g := by
    funext x
    simpa [L] using (A.map_vadd (0 : Ambient3) (g x)).symm
  rw [heq] at h
  exact h

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- In any actual constructed conformal exterior chart, the original
unframed immersion itself is classically harmonic. The hypothesis of
minimality refers to the original physical immersion, not to a replacement. -/
theorem harmonic_immersion_in_chart_of_minimalGraphEquation (D : ExteriorRegularGraphEnd F)
    (hgraphEquation : RegularEndMinimalHeightTrace.MinimalGraphEquation D)
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (hs : e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖})
    (he : ContDiffOn ℝ 2 e e.source) (hi : ContDiffOn ℝ 2 e.symm e.target)
    (hm : ∀ x ∈ e.source, ∀ a d,
      inner ℝ (fderiv ℝ e x a) (fderiv ℝ e x d) =
        metricFactor D.f x * graphPullbackMetric (fderiv ℝ D.f x) a d) :
    let c := (physicalChart D).trans e
    HarmonicOnNhd (F.toFun ∘ c.symm) c.target := by
  intro c
  have hgraph := GraphConformalHarmonic.harmonic_inverse_and_height polarCoordinateOrthonormalBasis
    D.f e (D.hf.mono (fun _ hx ↦ (hs hx).1)) he hi (metricFactor D.f)
    (fun x _ ↦ metricFactor_pos D.f x) hm
    (fun x hx ↦ hgraphEquation ⟨x, hs hx⟩)
  have hX := harmonic_graph hgraph.1 hgraph.2
  have hA := harmonic_affine (hX.comp_CLM graphAmbientToAmbient3CLM) D.frame.symm
  obtain ⟨_, hci, _, hct, _, _⟩ := exterior_chart D e hs he hi
  change c.target = e.target at hct
  rw [hct]
  intro y hy
  have heq : (F.toFun ∘ c.symm) =ᶠ[𝓝 y]
      (D.frame.symm ∘ (graphAmbientToAmbient3CLM ∘ (graphMap D.f ∘ e.symm))) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    dsimp only [Function.comp_apply]
    rw [hci]
    let x : positiveExteriorBase D.R := ⟨e.symm z, hs (e.map_target hz)⟩
    rw [cartesianParam_chart D x]
    apply D.frame.injective
    rw [D.frame.apply_symm_apply, D.immersion_chart]
    rfl
  exact (harmonicAt_congr_nhds heq).mpr (hA y hy)

/-- The geometric-minimality formulation of
`harmonic_immersion_in_chart_of_minimalGraphEquation`. -/
theorem harmonic_immersion_in_chart (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2) (hminimal : IsMinimalImmersion F hE)
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (hs : e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖})
    (he : ContDiffOn ℝ 2 e e.source) (hi : ContDiffOn ℝ 2 e.symm e.target)
    (hm : ∀ x ∈ e.source, ∀ a d,
      inner ℝ (fderiv ℝ e x a) (fderiv ℝ e x d) =
        metricFactor D.f x * graphPullbackMetric (fderiv ℝ D.f x) a d) :
    let c := (physicalChart D).trans e
    HarmonicOnNhd (F.toFun ∘ c.symm) c.target :=
  harmonic_immersion_in_chart_of_minimalGraphEquation D
    (RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal) e hs he hi hm

/-- The original minimal regular end constructs a single global physical
chart on whose entire exterior target every actual immersion coordinate is
harmonic, and its literal cylinder pullback satisfies the actual periodic PDE. -/
theorem exists_original_coordinate_harmonic (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2) (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
    ∃ c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ)),
      (∀ x, e x = coordinateMap u x) ∧
      c = (physicalChart D).trans e ∧
      e.source = {x | sourceRadius D < ‖x‖} ∩ (coordinateMap u) ⁻¹' {y | targetRadius D < ‖y‖} ∧
      e.target = {y | targetRadius D < ‖y‖} ∧
      c.source = D.endSet ∩ (frameBase D) ⁻¹' e.source ∧
      c.target = {y | targetRadius D < ‖y‖} ∧
      {x | targetRadius D + valueConstant D < ‖x‖} ⊆ e.source ∧
      e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      ContMDiffOn I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 c c.source ∧
      ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 c.symm c.target ∧
      (∀ x : positiveExteriorBase D.R,
        HasFDerivAt u (RegularEndHorizontalClosedForm.horizontalConjugateForm D.f x.1) x.1) ∧
      (∀ x ∈ e.source,
        ‖e x - x‖ ≤ valueConstant D / ‖x‖ ∧
        0 < PlanarLocalInverse.jacobian polarCoordinateOrthonormalBasis.toBasis
          RegularEndHorizontalPeriod.firstHorizontal u x ∧
        0 < metricFactor D.f x ∧ ∀ a d,
          inner ℝ (fderiv ℝ e x a) (fderiv ℝ e x d) =
            metricFactor D.f x * graphPullbackMetric (fderiv ℝ D.f x) a d) ∧
      HarmonicOnNhd (F.toFun ∘ c.symm) c.target ∧
      HarmonicOnNhd (D.frame ∘ (F.toFun ∘ c.symm)) c.target ∧
      ∀ i : Fin 3,
        HarmonicOnNhd (F.immersionCoordinate i ∘ c.symm) c.target ∧
        AnalyticOnNhd ℝ (F.immersionCoordinate i ∘ c.symm) c.target ∧
        HarmonicOnNhd ((F.immersionCoordinate i ∘ c.symm) ∘ ExteriorCylinderCover.poleBase)
          {p | Real.log (targetRadius D) < (WithLp.ofLp p).1} ∧
        AnalyticOnNhd ℝ ((F.immersionCoordinate i ∘ c.symm) ∘ ExteriorCylinderCover.poleBase)
          {p | Real.log (targetRadius D) < (WithLp.ofLp p).1} ∧
        (∀ t : ℝ, Function.Periodic
          (fun θ ↦ F.immersionCoordinate i
            (c.symm (ExteriorCylinderCover.poleBase (WithLp.toLp 2 (t, θ))))) (2 * Real.pi)) ∧
        ∀ p : WithLp 2 (ℝ × ℝ), Real.log (targetRadius D) < (WithLp.ofLp p).1 →
          fderiv ℝ (fderiv ℝ ((F.immersionCoordinate i ∘ c.symm) ∘ ExteriorCylinderCover.poleBase)) p
            (WithLp.toLp 2 (1, 0)) (WithLp.toLp 2 (1, 0)) +
          fderiv ℝ (fderiv ℝ ((F.immersionCoordinate i ∘ c.symm) ∘ ExteriorCylinderCover.poleBase)) p
            (WithLp.toLp 2 (0, 1)) (WithLp.toLp 2 (0, 1)) = 0 := by
  obtain ⟨u, e, heq, hes, het, he, hi, htail, hs, _, hdu, hm, _⟩ :=
    RegularEndGlobalConformalChart.exists_global_conformal_chart D hE hminimal
  let c := (physicalChart D).trans e
  obtain ⟨_, _, hcs, hct, hcc, hcci⟩ := exterior_chart D e hs he hi
  change c.source = _ at hcs
  change c.target = e.target at hct
  have hH : HarmonicOnNhd (F.toFun ∘ c.symm) c.target :=
    harmonic_immersion_in_chart D hE hminimal e hs he hi (fun x hx ↦ (hm x hx).2.2.2)
  have hK := valueConstant_nonneg D
  have hC := HorizontalConjugateError.errorConstant_nonneg D
  have hR : 2 ≤ derivativeRadius D := by
    have h := le_max_right (max (2 * D.R) 1) (2 * HorizontalConjugateError.errorConstant D + 2)
    change 2 ≤ max (max (2 * D.R) 1) (2 * HorizontalConjugateError.errorConstant D + 2)
    linarith
  have hT : 0 < targetRadius D := by dsimp only [targetRadius]; linarith
  refine ⟨u, e, c, heq, rfl, hes, het, hcs, hct.trans het, htail, hs, he, hi, hcc, hcci, hdu, hm,
    hH, harmonic_affine hH D.frame, ?_⟩
  intro i
  have hscalar : HarmonicOnNhd (F.immersionCoordinate i ∘ c.symm) c.target := hH.comp_CLM (ambientCoordinate i)
  have hcyl : HarmonicOnNhd ((F.immersionCoordinate i ∘ c.symm) ∘ ExteriorCylinderCover.poleBase)
      {p | Real.log (targetRadius D) < (WithLp.ofLp p).1} := by
    have h := ExteriorCylinderHarmonic.harmonicOnNhd_pole hscalar
    simpa only [hct, het, ExteriorCylinderHarmonic.preimage_exterior hT] using h
  refine ⟨hscalar, HarmonicPlaneRegularity.analyticOnNhd polarCoordinateOrthonormalBasis hscalar,
    hcyl, HarmonicPlaneRegularity.analyticOnNhd polarCoordinateOrthonormalBasis hcyl,
    ExteriorCylinderHarmonic.scalar_periodic (F.immersionCoordinate i ∘ c.symm), ?_⟩
  intro p hp
  rw [← ExteriorCylinderHarmonic.cylinder_laplacian]
  exact (hcyl p hp).2.self_of_nhds

end SteklovLean.RegularEndCoordinateHarmonic

/-- info: 'SteklovLean.RegularEndCoordinateHarmonic.harmonic_immersion_in_chart_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHarmonic.harmonic_immersion_in_chart_of_minimalGraphEquation

/-- info: 'SteklovLean.RegularEndCoordinateHarmonic.harmonic_immersion_in_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHarmonic.harmonic_immersion_in_chart

/-- info: 'SteklovLean.RegularEndCoordinateHarmonic.exists_original_coordinate_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHarmonic.exists_original_coordinate_harmonic
