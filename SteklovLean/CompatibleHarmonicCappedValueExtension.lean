module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CompatibleHarmonicCappedBoundaryPropagation

@[expose] public section

/-!
# Building the capped representative from its value at infinity

The removable-singularity construction naturally gives a finite limiting value for a physical
representative `f : M → ℝ`.  This file packages that data as the canonical continuous function on
`OnePoint M` and feeds it directly to the capped strong maximum principle.  In particular, callers
no longer have to provide an abstract capped function together with separate pointwise equations
identifying it with `f` and with the puncture value.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Metric
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.CompatibleHarmonicCappedValueExtension

open GenuineWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ClosableManifold BoundaryInteriorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2)
  (C : CountableChartCover (M := M) I)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- A continuous scalar with a limit along the coclosed-compact filter has a canonical continuous
extension to the one-point compactification. -/
theorem exists_continuous_capped_extension {f : M → ℝ} {a : ℝ}
    (hf : Continuous f) (hlim : Tendsto f (coclosedCompact M) (𝓝 a)) :
    ∃ u : OnePoint M → ℝ, Continuous u ∧
      (∀ q : M, u (q : OnePoint M) = f q) ∧ u (OnePoint.infty : OnePoint M) = a := by
  let u : OnePoint M → ℝ := fun x ↦ Option.elim x a f
  have hu_coe : ∀ q : M, u (q : OnePoint M) = f q := by
    intro q
    rfl
  have hu_infty : u (OnePoint.infty : OnePoint M) = a := rfl
  have hu : Continuous u := by
    rw [OnePoint.continuous_iff]
    exact ⟨by simpa only [hu_infty, hu_coe] using hlim, by simpa only [hu_coe] using hf⟩
  exact ⟨u, hu, hu_coe, hu_infty⟩

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- A puncture-chart limit is the genuine one-point-compactification limit once a compact set
contains the shallow part of the end.  The quantitative tail hypothesis is the exact geometric
fact supplied by a one-ended compact-core decomposition: outside `K₀`, every point lies in the
pole chart and its coordinate has norm below the fixed inner radius `rOut`. -/
theorem tendsto_coclosedCompact_of_puncture_limit
    {p : OpenPartialHomeomorph M ℂ} {R rOut : ℝ}
    (hrOut : 0 < rOut) (hrOutR : rOut < R)
    (hptarget : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < R})
    {K₀ : Set M} (hK₀ : IsCompact K₀)
    (htail : ∀ q ∉ K₀, q ∈ p.source ∧ ‖p q‖ < rOut)
    {f : M → ℝ} {a : ℝ}
    (hlim : Tendsto (f ∘ p.symm) (𝓝[≠] (0 : ℂ)) (𝓝 a)) :
    Tendsto f (coclosedCompact M) (𝓝 a) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hbound⟩ := hlim ε hε
  set r' : ℝ := min r rOut with hr'def
  have hr' : 0 < r' := lt_min hr hrOut
  let A : Set ℂ := closedBall (0 : ℂ) rOut ∩ {z : ℂ | r' ≤ ‖z‖}
  have hAcompact : IsCompact A :=
    (isCompact_closedBall (0 : ℂ) rOut).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hAsub : A ⊆ p.target := by
    intro z hz
    have hzle : ‖z‖ ≤ rOut := by
      simpa only [mem_closedBall, dist_zero_right] using hz.1
    have hz0 : z ≠ 0 := by
      intro hzero
      subst z
      have hz2 := hz.2
      change r' ≤ ‖(0 : ℂ)‖ at hz2
      have : r' ≤ (0 : ℝ) := by simpa only [norm_zero] using hz2
      exact (not_le.mpr hr') this
    rw [hptarget]
    show z ≠ 0 ∧ ‖z‖ < R
    exact ⟨hz0, hzle.trans_lt hrOutR⟩
  have hImageCompact : IsCompact (p.symm '' A) :=
    hAcompact.image_of_continuousOn (p.continuousOn_symm.mono hAsub)
  have hK : IsCompact (K₀ ∪ p.symm '' A) := hK₀.union hImageCompact
  refine Filter.mem_of_superset (hK.compl_mem_coclosedCompact_of_isClosed hK.isClosed) ?_
  intro q hq
  rw [Set.mem_compl_iff, Set.mem_union] at hq
  obtain ⟨hqsource, hqOut⟩ := htail q (fun hqK ↦ hq (Or.inl hqK))
  have hpqtarget : p q ∈ p.target := p.map_source hqsource
  have hpq0 : p q ≠ 0 := by
    rw [hptarget] at hpqtarget
    exact hpqtarget.1
  have hpqlt : ‖p q‖ < r' := by
    by_contra hnot
    have hle : r' ≤ ‖p q‖ := not_lt.mp hnot
    apply hq
    right
    refine ⟨p q, ?_, p.left_inv hqsource⟩
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hqOut.le, hle⟩
  have hb := hbound (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hpq0) (by
    simpa only [Complex.dist_eq, sub_zero] using hpqlt.trans_le (min_le_left r rOut))
  change dist (f q) a < ε
  simpa only [Function.comp_apply, p.left_inv hqsource] using hb

/-- A continuous physical representative with its genuine value extension at the regular-end
puncture is zero once it represents a completed harmonic class with zero physical boundary data.

The capped function is constructed internally.  Thus the pointwise bridge between an abstract
`OnePoint M → ℝ` and `f`, which remained explicit in the earlier noncompact-comparison assembly,
is no longer a hypothesis. -/
theorem eq_zero_of_value_extension
    (hrho : Continuous rho) (hpos : ∀ q, 0 < rho q)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {bdry : Set M}, (∀ q : M, ∃ z ∈ connectedComponent q, z ∈ bdry) →
      (∀ q : M, q ∉ bdry → q ∈ I.interior M) →
      ∀ {p : OpenPartialHomeomorph M ℂ} {R : ℝ}, 0 < R →
      p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < R} →
      ∀ {f : M → ℝ} {a : ℝ}, Continuous f →
      Tendsto f (coclosedCompact M) (𝓝 a) →
      (∀ z ∈ bdry, f z = 0) →
      ∀ {v : ℂ → ℝ},
      (∀ z ∈ closedBall (0 : ℂ) (R / 2), z ≠ 0 → v z = f (p.symm z)) →
      v 0 = a → ContinuousOn v (closedBall (0 : ℂ) (R / 2)) →
      InnerProductSpace.HarmonicOnNhd v (ball (0 : ℂ) (R / 2)) →
      ∀ {x : UniformSpace.Completion
        (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)},
      CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE
        (C.fullAtlas I) x = 0 →
      (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
          =ᵐ[MS.mu0 I μ b rho δ] f →
      f = 0 := by
  intro g instMetric instContinuous bdry hcomponents hinterior p R hR hptarget
    f a hf hlim hf_bdry v hv_eq hv0 hv_cont hv_harm x hx hxf
  obtain ⟨u, hu, hu_coe, hu_infty⟩ := exists_continuous_capped_extension hf hlim
  have hu_bdry : ∀ z ∈ bdry, u (z : OnePoint M) = 0 := by
    intro z hz
    rw [hu_coe]
    exact hf_bdry z hz
  have hv_eq' : ∀ z ∈ closedBall (0 : ℂ) (R / 2), z ≠ 0 →
      v z = u ((p.symm z : M) : OnePoint M) := by
    intro z hz hz0
    rw [hu_coe]
    exact hv_eq z hz hz0
  have hv0' : v 0 = u (OnePoint.infty : OnePoint M) := hv0.trans hu_infty.symm
  have hpt_max := CappedEndMaximumPrinciple.pt_shares_value_of_isMaxOn
    hR hptarget hv_eq' hv0' hv_cont hv_harm
  have hpt_min := CappedEndMaximumPrinciple.pt_shares_value_of_isMinOn
    hR hptarget hv_eq' hv0' hv_cont hv_harm
  have hxu :
      (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
          =ᵐ[MS.mu0 I μ b rho δ] (fun q : M ↦ u (q : OnePoint M)) :=
    hxf.mono fun q hq ↦ hq.trans (hu_coe q).symm
  have hzero := CompatibleHarmonicCappedBoundaryPropagation.eq_zero_of_capped_harmonic_class
    I μ b F rho δ hE C hrho hpos hminimal hcomponents hinterior hu hu_bdry
      hpt_max hpt_min hx hxu
  funext q
  have hq := congrFun hzero (q : OnePoint M)
  simpa only [hu_coe, Pi.zero_apply] using hq

/-- The capped maximum-principle argument annihilates the original completed harmonic class,
not only the chosen continuous physical representative. -/
theorem completed_eq_zero_of_value_extension
    (hrho : Continuous rho) (hpos : ∀ q, 0 < rho q)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {bdry : Set M}, (∀ q : M, ∃ z ∈ connectedComponent q, z ∈ bdry) →
      (∀ q : M, q ∉ bdry → q ∈ I.interior M) →
      ∀ {p : OpenPartialHomeomorph M ℂ} {R : ℝ}, 0 < R →
      p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < R} →
      ∀ {f : M → ℝ} {a : ℝ}, Continuous f →
      Tendsto f (coclosedCompact M) (𝓝 a) →
      (∀ z ∈ bdry, f z = 0) →
      ∀ {v : ℂ → ℝ},
      (∀ z ∈ closedBall (0 : ℂ) (R / 2), z ≠ 0 → v z = f (p.symm z)) →
      v 0 = a → ContinuousOn v (closedBall (0 : ℂ) (R / 2)) →
      InnerProductSpace.HarmonicOnNhd v (ball (0 : ℂ) (R / 2)) →
      ∀ {x : UniformSpace.Completion
        (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)},
      CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE
        (C.fullAtlas I) x = 0 →
      (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
          =ᵐ[MS.mu0 I μ b rho δ] f →
      x = 0 := by
  intro g instMetric instContinuous bdry hcomponents hinterior p R hR hptarget
    f a hf hlim hf_bdry v hv_eq hv0 hv_cont hv_harm x hx hxf
  apply CompatibleWeakLaplacian.eq_zero_of_ae_eq_zero_representative
    I μ b C F rho δ hE hrho hpos hxf
  exact eq_zero_of_value_extension I μ b F rho δ hE C hrho hpos hminimal
    hcomponents hinterior hR hptarget hf hlim hf_bdry hv_eq hv0 hv_cont hv_harm hx hxf

end SteklovLean.CompatibleHarmonicCappedValueExtension

section AxiomCheck

/-- info: 'SteklovLean.CompatibleHarmonicCappedValueExtension.exists_continuous_capped_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicCappedValueExtension.exists_continuous_capped_extension

/-- info: 'SteklovLean.CompatibleHarmonicCappedValueExtension.tendsto_coclosedCompact_of_puncture_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicCappedValueExtension.tendsto_coclosedCompact_of_puncture_limit

/-- info: 'SteklovLean.CompatibleHarmonicCappedValueExtension.eq_zero_of_value_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicCappedValueExtension.eq_zero_of_value_extension

/-- info: 'SteklovLean.CompatibleHarmonicCappedValueExtension.completed_eq_zero_of_value_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleHarmonicCappedValueExtension.completed_eq_zero_of_value_extension

end AxiomCheck
