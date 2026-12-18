module

public import SteklovLean.ConformalArticleAsymptoticExtraction
public import SteklovLean.IsometricConformalChartTransition
public import SteklovLean.HarmonicInteriorGradientEstimate
public import SteklovLean.ImmersionCoordinates
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-! Generic cofinal conformal chart transition; extracted unchanged from H3/H4. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Manifold Bundle Filter
open scoped ContDiff Topology InnerProductSpace Manifold
namespace SteklovLean.HuberH3H4PunctureCompatibility
open SteklovLean.ImmersionCoordinates
open SteklovLean.ConformalArticleAsymptoticExtraction
open SteklovLean.SmoothRiemannianMetricPullback

theorem analytic_or_conjugate_between_original_charts
    {M : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x))
    (P Q : OpenPartialHomeomorph M ℂ) (μ ν : ℂ → ℝ)
    (hPsmooth : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ P P.source)
    (hPinv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ P.symm P.target)
    (hQinv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Q.symm Q.target)
    (hμpos : ∀ z ∈ P.target, 0 < μ z)
    (hνpos : ∀ z ∈ Q.target, 0 < ν z)
    (hμmetric : ∀ z ∈ P.target, ∀ ξ η : ℂ,
      g.inner (P.symm z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) P.symm z ξ)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) P.symm z η) = μ z * inner ℝ ξ η)
    (hνmetric : ∀ z ∈ Q.target, ∀ ξ η : ℂ,
      g.inner (Q.symm z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Q.symm z ξ)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Q.symm z η) = ν z * inner ℝ ξ η)
    {V : Set ℂ} (hVopen : IsOpen V) (hVpreconn : IsPreconnected V)
    (hVtarget : V ⊆ Q.target)
    (hVsource : ∀ z ∈ V, Q.symm z ∈ P.source) :
    AnalyticOnNhd ℂ (P ∘ Q.symm) V ∨
      AnalyticOnNhd ℂ ((P ∘ Q.symm) ∘ starRingEnd ℂ)
        ((starRingEnd ℂ) ⁻¹' V) := by
  let hid : ∀ x, metricPullbackInner (I := 𝓡∂ 2) g id x = g.inner x := by
    intro x
    ext v w
    rw [SmoothRiemannianMetricPullback.metricPullbackInner_apply]
    simp [mfderiv_id]
  have hidSmooth : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (id : M → M) := contMDiff_id
  simpa [Function.comp_def] using
    (SteklovLean.IsometricConformalChartTransition.analytic_or_conjugate
      (I := 𝓡∂ 2) (J := 𝓡∂ 2) g g id hidSmooth hid Q P
      hQinv hPsmooth hPinv ν μ hνpos hμpos hνmetric hμmetric
      hVopen hVpreconn hVtarget hVsource)


theorem analyticAt_update_zero_of_analytic_on_punctured_disk
    {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (han : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) ρ \ {0}))
    (hlim : Filter.Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ))) :
    AnalyticAt ℂ (Function.update f 0 0) 0 := by
  have hcont : ContinuousAt (Function.update f 0 0) 0 :=
    continuousAt_update_same.mpr hlim
  have hdiff : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      DifferentiableAt ℂ (Function.update f 0 0) z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin] with z hzball hz0
    have hfd : DifferentiableAt ℂ f z :=
      (han z ⟨hzball, hz0⟩).differentiableAt
    have heq : Function.update f 0 0 =ᶠ[𝓝 z] f := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      simp [hw]
    exact hfd.congr_of_eventuallyEq heq
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    hdiff hcont


theorem exists_removable_transition_of_cofinal_actual_charts
    {M : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x))
    (P Q : OpenPartialHomeomorph M ℂ) (μ ν : ℂ → ℝ)
    (hPsmooth : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ P P.source)
    (hPinv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ P.symm P.target)
    (hQinv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Q.symm Q.target)
    (hμpos : ∀ z ∈ P.target, 0 < μ z)
    (hνpos : ∀ z ∈ Q.target, 0 < ν z)
    (hμmetric : ∀ z ∈ P.target, ∀ ξ η : ℂ,
      g.inner (P.symm z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) P.symm z ξ)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) P.symm z η) = μ z * inner ℝ ξ η)
    (hνmetric : ∀ z ∈ Q.target, ∀ ξ η : ℂ,
      g.inner (Q.symm z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Q.symm z ξ)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Q.symm z η) = ν z * inner ℝ ξ η)
    {R : ℝ} (hR : 0 < R)
    (hQtarget : Q.target = Metric.ball (0 : ℂ) R \ {0})
    (hcofinal : ∀ ε : ℝ, 0 < ε →
      ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (0 : ℂ) r \ {0},
        Q.symm z ∈ P.source ∧ ‖P (Q.symm z)‖ < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (AnalyticAt ℂ (Function.update (P ∘ Q.symm) 0 0) 0 ∨
        AnalyticAt ℂ
          (Function.update ((P ∘ Q.symm) ∘ starRingEnd ℂ) 0 0) 0) := by
  obtain ⟨r₀, hr₀, htail₀⟩ := hcofinal 1 (by norm_num)
  let ρ := min r₀ R
  have hρ : 0 < ρ := lt_min hr₀ hR
  let V : Set ℂ := Metric.ball (0 : ℂ) ρ \ {0}
  have hVopen : IsOpen V := Metric.isOpen_ball.sdiff isClosed_singleton
  have hVpreconn : IsPreconnected V :=
    (SteklovLean.HarmonicInteriorGradientEstimate.isPathConnected_puncturedBall hρ).isConnected.isPreconnected
  have hVtarget : V ⊆ Q.target := by
    intro z hz
    rw [hQtarget]
    rcases hz with ⟨hzball, hz0⟩
    exact ⟨lt_of_lt_of_le hzball (min_le_right r₀ R), hz0⟩
  have hVsource : ∀ z ∈ V, Q.symm z ∈ P.source := by
    intro z hz
    have hzball : z ∈ Metric.ball (0 : ℂ) r₀ \ {0} := by
      rcases hz with ⟨hzball, hz0⟩
      exact ⟨lt_of_lt_of_le hzball (min_le_left r₀ R), hz0⟩
    exact (htail₀ z hzball).1
  have han := analytic_or_conjugate_between_original_charts
    g P Q μ ν hPsmooth hPinv hQinv hμpos hνpos
    hμmetric hνmetric hVopen hVpreconn hVtarget hVsource
  let f : ℂ → ℂ := P ∘ Q.symm
  have hlim : Filter.Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨r, hr, htail⟩ := hcofinal ε hε
    have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) r :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℂ) hr)
    filter_upwards [hball, self_mem_nhdsWithin] with z hzball hz0
    have hsmall := (htail z ⟨hzball, hz0⟩).2
    change dist (P (Q.symm z)) 0 < ε
    simpa only [dist_zero_right] using hsmall
  refine ⟨ρ, hρ, ?_⟩
  rcases han with hleft | hright
  · exact Or.inl (analyticAt_update_zero_of_analytic_on_punctured_disk hρ
      (by simpa [V, ρ] using hleft) (by simpa [f] using hlim))
  · have hconj : Filter.Tendsto (starRingEnd ℂ)
        (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      have hc : ContinuousAt (starRingEnd ℂ) (0 : ℂ) :=
        Complex.continuous_conj.continuousAt
      refine ⟨?_, ?_⟩
      · simpa using (hc.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with z hz
      intro hzero
      apply hz
      calc
        z = starRingEnd ℂ (starRingEnd ℂ z) := by simp
        _ = 0 := by rw [hzero]; simp
    have hlim' : Filter.Tendsto (f ∘ starRingEnd ℂ)
        (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := hlim.comp hconj
    have hright' : AnalyticOnNhd ℂ (f ∘ starRingEnd ℂ) V := by
      intro z hz
      rcases hz with ⟨hzball, hz0⟩
      have hzconj : starRingEnd ℂ z ∈ V := by
        constructor
        · simpa [V, Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hzball
        · intro hzero
          apply hz0
          calc
            z = starRingEnd ℂ (starRingEnd ℂ z) := by simp
            _ = 0 := by rw [hzero]; simp
      simpa [f, Function.comp_def] using hright z hzconj
    exact Or.inr (analyticAt_update_zero_of_analytic_on_punctured_disk hρ
      (by simpa [V, ρ] using hright') (by simpa [f, Function.comp_def] using hlim'))


end SteklovLean.HuberH3H4PunctureCompatibility
