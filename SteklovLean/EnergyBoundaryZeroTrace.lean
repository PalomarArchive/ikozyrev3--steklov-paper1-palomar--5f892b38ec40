module

public import SteklovLean.EnergyBoundaryScalarConvergence
public import SteklovLean.EnergyChartRetainedLimit
public import SteklovLean.EnergyChartDerivativeMemLp
public import SteklovLean.BoundaryWithinDerivativeConvergence
public import SteklovLean.EnergyTestBoundaryLocalization
public import SteklovLean.HalfSpaceClassicalWeakLimit

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.EnergyBoundaryZeroTrace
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
produce the genuine localized weak data and zero boundary trace. No weak
identity or boundary condition for the limit is an input. -/
theorem on_chart (c : M) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (z : E)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hsupport : tsupport ψ ∩ range I ⊆ K) (hz : z ∈ frontier (range I)) :
    let : IsFiniteMeasureOnCompacts (ν) := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I μ (halfSpaceBasis e)
    ∀ (u : ℕ → DirichletEnergySeminorm.Test I (ν)) (f : M → ℝ) (h : Fin 2 → E → ℝ),
      MemLp f 2 ((ν).restrict ((extChartAt I c).symm '' K)) →
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ DirichletEnergySeminorm.fn I (ν) (u n) x - f x)
        2 ((ν).restrict ((extChartAt I c).symm '' K))).toReal) atTop (𝓝 0) →
      (∀ i, MemLp (h i) 2 (μ.restrict K) ∧
        Tendsto (fun n ↦ (eLpNorm (fun y ↦
          fderivWithin ℝ (DirichletEnergySeminorm.fn I (ν) (u n) ∘ (extChartAt I c).symm)
            (range I) y (halfSpaceBasis e i) - h i y) 2 (μ.restrict K)).toReal) atTop (𝓝 0)) →
      let q := (affine (coordinateFrame e) (-coordinateFrame e z)).symm
      let V := scalar e c ψ z f
      let J := fun i y ↦ ψ (q y) * h i (q y) +
        fderiv ℝ ψ (q y) (halfSpaceBasis e i) * f ((extChartAt I c).symm (q y))
      ∃ (hV : MemLp V 2 (volume.restrict upperHalfPlane))
        (hJ : ∀ i, MemLp (J i) 2 (volume.restrict upperHalfPlane))
        (hVc : HasCompactSupport (upperHalfPlane.indicator V))
        (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume V (J i) (coordinateAxis i) openUpperHalfPlane),
        HalfSpaceWeakFirstTrace.weakTrace hV hJ H hVc = 0 := by
  intro instFinite u f h hf hconv hder q V J
  have hS := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  have hfn := fun n ↦ EnergyTestLocalL2.memLp I (ν) hS (u n)
  obtain ⟨hV, hVN, hv⟩ := EnergyBoundaryScalarConvergence.physical e μ c ψ hψ.continuous z hK hKT hsupport hz hfn hf hconv
  obtain ⟨hfchart, htchart⟩ := CompactChartConvergence.original I μ (halfSpaceBasis e) c hK hKT hfn hf hconv
  have hw : (ν).withDensity (Pointwise.wt (fun _ : M ↦ (1 : ℝ)) 0) = (ν) := by
    rw [Pointwise.wt_one]
    exact withDensity_one
  have hnchart (n : ℕ) : MemLp (DirichletEnergySeminorm.fn I (ν) (u n) ∘ (extChartAt I c).symm) 2 (μ.restrict K) := by
    apply memLp_comp_symm_of_compactWeighted_memLp I μ (halfSpaceBasis e) c continuous_const
      (fun _ ↦ zero_lt_one) 0 hK hKT
    simpa only [hw] using hfn n
  have HD (i : Fin 2) := BoundaryWithinDerivativeConvergence.tendsto μ e z hK ψ hψ i hsupport hz
    (fun n ↦ BoundaryWithinDerivativeConvergence.chart_test_regular e (ν) c ψ hKT hsupport (u n))
    hnchart hfchart (fun n ↦ EnergyChartDerivativeMemLp.test I μ (halfSpaceBasis e) (ν) c i hK hKT (u n))
    (hder i).1 htchart (hder i).2
  have hVc : HasCompactSupport (upperHalfPlane.indicator V) := by
    have hc := scalar_hasCompactSupport e c ψ z hψc f
    refine HasCompactSupport.intro hc ?_
    intro y hy
    by_cases hyu : y ∈ upperHalfPlane
    · rw [indicator_of_mem hyu]
      exact image_eq_zero_of_notMem_tsupport hy
    · exact indicator_of_notMem hyu _
  have htest := fun n ↦ EnergyTestBoundaryLocalization.test_classical e (ν) c ψ z hKT hsupport hψ hψc hz (u n)
  obtain ⟨H, hzero⟩ := HalfSpaceClassicalWeakLimit.exists_weak_zero_trace hV (fun i ↦ (HD i).1) hVc
    (fun n ↦ (htest n).1) (fun n ↦ (htest n).2.1) hv (fun i ↦ (HD i).2.2) (fun n ↦ (htest n).2.2)
  exact ⟨hV, (fun i ↦ (HD i).1), hVc, H, hzero⟩

/-- One covector limit of an energy-Cauchy sequence gives zero weak trace in
every localized physical boundary chart of the same scalar limit. Global
intrinsic convergence is retained for later exact energy identification. -/
theorem exists_limit :
    let : IsFiniteMeasureOnCompacts (ν) := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I μ (halfSpaceBasis e)
    ∀ (u : ℕ → DirichletEnergySeminorm.Test I (ν)), CauchySeq u →
      ∀ f : M → ℝ,
      (∀ S : Set M, IsCompact S → MemLp f 2 ((ν).restrict S)) →
      (∀ S : Set M, IsCompact S → Tendsto (fun n ↦
        (eLpNorm (fun x ↦ DirichletEnergySeminorm.fn I (ν) (u n) x - f x) 2 ((ν).restrict S)).toReal)
          atTop (𝓝 0)) →
      ∃ G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ,
        MemLp (fun x ↦ ‖G x‖) 2 (ν) ∧
        (∀ n, MemLp (fun x ↦ ‖mvfderiv I (DirichletEnergySeminorm.fn I (ν) (u n)) x - G x‖) 2 (ν)) ∧
        Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (DirichletEnergySeminorm.fn I (ν) (u n)) x - G x‖)
          2 (ν)).toReal) atTop (𝓝 0) ∧
        (∀ (c : M) (i : Fin 2) (K : Set E), IsCompact K → K ⊆ (extChartAt I c).target →
          let r := (extChartAt I c).symm
          let v := frame (trivializationAt E (TangentSpace I (M := M)) c) (halfSpaceBasis e) i
          MemLp (fun y ↦ G (r y) (v (r y))) 2 (μ.restrict K) ∧
          Tendsto (fun n ↦ (eLpNorm (fun y ↦
            fderivWithin ℝ (DirichletEnergySeminorm.fn I (ν) (u n) ∘ r) (range I) y (halfSpaceBasis e i) -
            G (r y) (v (r y))) 2 (μ.restrict K)).toReal) atTop (𝓝 0)) ∧
        ∀ (c : M) (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∀ (z : E) (K : Set E), IsCompact K → K ⊆ (extChartAt I c).target →
          tsupport ψ ∩ range I ⊆ K → z ∈ frontier (range I) →
          let q := (affine (coordinateFrame e) (-coordinateFrame e z)).symm
          let r := (extChartAt I c).symm
          let V := scalar e c ψ z f
          let J := fun i y ↦ ψ (q y) * G (r (q y))
            (frame (trivializationAt E (TangentSpace I (M := M)) c) (halfSpaceBasis e) i (r (q y))) +
            fderiv ℝ ψ (q y) (halfSpaceBasis e i) * f (r (q y))
          ∃ (hV : MemLp V 2 (volume.restrict upperHalfPlane))
            (hJ : ∀ i, MemLp (J i) 2 (volume.restrict upperHalfPlane))
            (hVc : HasCompactSupport (upperHalfPlane.indicator V))
            (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume V (J i) (coordinateAxis i) openUpperHalfPlane),
            HalfSpaceWeakFirstTrace.weakTrace hV hJ H hVc = 0 := by
  intro instFinite u hu f hf hv
  obtain ⟨G, hG, hdiff, hconv, hhaar⟩ := EnergyChartRetainedLimit.exists_limit I μ (halfSpaceBasis e) u hu
  refine ⟨G, hG, hdiff, hconv, hhaar, ?_⟩
  intro c ψ hψ hψc z K hK hKT hs hz
  have hS := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  exact on_chart e μ c ψ hψ hψc z hK hKT hs hz u f
    (fun i y ↦ G ((extChartAt I c).symm y)
      (frame (trivializationAt E (TangentSpace I (M := M)) c) (halfSpaceBasis e) i ((extChartAt I c).symm y)))
    (hf _ hS) (hv _ hS) (fun i ↦ hhaar c i K hK hKT)

end SteklovLean.EnergyBoundaryZeroTrace

/-- info: 'SteklovLean.EnergyBoundaryZeroTrace.on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyBoundaryZeroTrace.on_chart

/-- info: 'SteklovLean.EnergyBoundaryZeroTrace.exists_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyBoundaryZeroTrace.exists_limit
