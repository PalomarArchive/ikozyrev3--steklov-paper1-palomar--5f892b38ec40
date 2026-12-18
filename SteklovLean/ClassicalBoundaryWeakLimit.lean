module

public import SteklovLean.EnergyBoundaryScalarConvergence
public import SteklovLean.EnergyChartDerivativeMemLp
public import SteklovLean.BoundaryWithinDerivativeConvergence
public import SteklovLean.HalfSpaceClassicalTraceLimit

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.ClassicalBoundaryWeakLimit
open FullChartAffineWeakJet WeakW12LocalTraceClassical AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure CompactChartL2Transport RiemannianGradient
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "ν" => Pointwise.riemannianMeasure (M := M) I μ (halfSpaceBasis e)


/-- Physical scalar and actual chart-derivative limits of original energy tests
produce genuine localized weak data and convergence of their actual first
traces. No weak identity or boundary condition for the limit is an input. -/
theorem on_chart (c : M) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (z : E)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hsupport : tsupport ψ ∩ range I ⊆ K) (hz : z ∈ frontier (range I)) :
    let : IsFiniteMeasureOnCompacts (ν) := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I μ (halfSpaceBasis e)
    ∀ (u : ℕ → M → ℝ) (hreg : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) 2 (u n))
      (f : M → ℝ) (h : Fin 2 → E → ℝ),
      MemLp f 2 ((ν).restrict ((extChartAt I c).symm '' K)) →
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x)
        2 ((ν).restrict ((extChartAt I c).symm '' K))).toReal) atTop (𝓝 0) →
      (∀ i, MemLp (h i) 2 (μ.restrict K) ∧
        Tendsto (fun n ↦ (eLpNorm (fun y ↦
          fderivWithin ℝ (u n ∘ (extChartAt I c).symm)
            (range I) y (halfSpaceBasis e i) - h i y) 2 (μ.restrict K)).toReal) atTop (𝓝 0)) →
      let q := (affine (coordinateFrame e) (-coordinateFrame e z)).symm
      let V := scalar e c ψ z f
      let J := fun i y ↦ ψ (q y) * h i (q y) +
        fderiv ℝ ψ (q y) (halfSpaceBasis e i) * f ((extChartAt I c).symm (q y))
      ∃ (hV : MemLp V 2 (volume.restrict upperHalfPlane))
        (hJ : ∀ i, MemLp (J i) 2 (volume.restrict upperHalfPlane))
        (hVc : HasCompactSupport (upperHalfPlane.indicator V))
        (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume V (J i) (coordinateAxis i) openUpperHalfPlane),
        Tendsto (fun n ↦ HalfSpaceWeakFirstTrace.trace
          (HalfSpaceWeakFirstCalculus.withinApprox
            (scalar_contDiffOn e c hKT ψ hψ z hsupport hz ((hreg n).of_le (by norm_num)))
            (scalar_hasCompactSupport e c ψ z hψc (u n)))) atTop
          (𝓝 (HalfSpaceWeakFirstTrace.weakTrace hV hJ H hVc)) := by
  intro instFinite u hreg f h hf hconv hder q V J
  have hS := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  have hfn (n : ℕ) : MemLp (u n) 2 ((ν).restrict ((extChartAt I c).symm '' K)) :=
    (memLp_two_iff_integrable_sq_norm (hreg n).continuous.aestronglyMeasurable).2
      (((hreg n).continuous.norm.pow 2).continuousOn.integrableOn_compact hS)
  obtain ⟨hV, hVN, hv⟩ := EnergyBoundaryScalarConvergence.physical e μ c ψ hψ.continuous z hK hKT hsupport hz hfn hf hconv
  obtain ⟨hfchart, htchart⟩ := CompactChartConvergence.original I μ (halfSpaceBasis e) c hK hKT hfn hf hconv
  have hw : (ν).withDensity (Pointwise.wt (fun _ : M ↦ (1 : ℝ)) 0) = (ν) := by
    rw [Pointwise.wt_one]
    exact withDensity_one
  have hnchart (n : ℕ) : MemLp (u n ∘ (extChartAt I c).symm) 2 (μ.restrict K) := by
    apply memLp_comp_symm_of_compactWeighted_memLp I μ (halfSpaceBasis e) c continuous_const
      (fun _ ↦ zero_lt_one) 0 hK hKT
    simpa only [hw] using hfn n
  have hregular (n : ℕ) (y : E) (hy : y ∈ tsupport ψ ∩ range I) :
      DifferentiableWithinAt ℝ (u n ∘ (extChartAt I c).symm) (range I) y := by
    have hc := ((hreg n).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contMDiffAt.comp_contMDiffWithinAt y
      (contMDiffWithinAt_extChartAt_symm_range (n := 1) c (hKT (hsupport hy)))
    exact hc.contDiffWithinAt.differentiableWithinAt one_ne_zero
  have HD (i : Fin 2) := BoundaryWithinDerivativeConvergence.tendsto μ e z hK ψ hψ i hsupport hz
    hregular
    hnchart hfchart (fun n ↦ EnergyChartDerivativeMemLp.memLp I μ (halfSpaceBasis e) c i hK hKT (hreg n))
    (hder i).1 htchart (hder i).2
  have hVc : HasCompactSupport (upperHalfPlane.indicator V) := by
    have hc := scalar_hasCompactSupport e c ψ z hψc f
    refine HasCompactSupport.intro hc ?_
    intro y hy
    by_cases hyu : y ∈ upperHalfPlane
    · rw [indicator_of_mem hyu]
      exact image_eq_zero_of_notMem_tsupport hy
    · exact indicator_of_notMem hyu _
  obtain ⟨H, ht⟩ := HalfSpaceClassicalTraceLimit.exists_weak_trace_limit hV (fun i ↦ (HD i).1) hVc
    (fun n ↦ scalar_contDiffOn e c hKT ψ hψ z hsupport hz ((hreg n).of_le (by norm_num)))
    (fun n ↦ scalar_hasCompactSupport e c ψ z hψc (u n)) hv (fun i ↦ (HD i).2.2)
  exact ⟨hV, (fun i ↦ (HD i).1), hVc, H, ht⟩

end SteklovLean.ClassicalBoundaryWeakLimit

/-- info: 'SteklovLean.ClassicalBoundaryWeakLimit.on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalBoundaryWeakLimit.on_chart
