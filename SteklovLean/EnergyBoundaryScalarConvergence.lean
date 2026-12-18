module

public import SteklovLean.CompactAffineL2Convergence
public import SteklovLean.CompactChartConvergence
public import SteklovLean.EnergyScalarConvergence
public import SteklovLean.EnergyTestLocalL2
public import SteklovLean.WeakW12LocalTraceClassical

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.EnergyBoundaryScalarConvergence
open FullChartAffineWeakJet WeakW12LocalTraceClassical AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure CompactChartL2Transport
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

/-- Physical compact L2 convergence becomes convergence of literal localized
boundary-chart scalars in half-plane volume, with no global scalar L2 premise. -/
theorem physical (c : M) (ψ : E → ℝ) (hψ : Continuous ψ) (z : E)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hsupport : tsupport ψ ∩ range I ⊆ K) (hz : z ∈ frontier (range I))
    {f : ℕ → M → ℝ} {g : M → ℝ}
    (hf : ∀ n, MemLp (f n) 2 ((ν).restrict ((extChartAt I c).symm '' K)))
    (hg : MemLp g 2 ((ν).restrict ((extChartAt I c).symm '' K)))
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2
      ((ν).restrict ((extChartAt I c).symm '' K))).toReal) atTop (𝓝 0)) :
    MemLp (scalar e c ψ z g) 2 (volume.restrict upperHalfPlane) ∧
    (∀ n, MemLp (scalar e c ψ z (f n)) 2 (volume.restrict upperHalfPlane)) ∧
    Tendsto (fun n ↦ (eLpNorm (fun y ↦ scalar e c ψ z (f n) y - scalar e c ψ z g y)
      2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  have hw : (ν).withDensity (Pointwise.wt (fun _ : M ↦ (1 : ℝ)) 0) = ν := by
    rw [Pointwise.wt_one]
    exact withDensity_one
  have hfchart (n : ℕ) : MemLp (fun y ↦ f n ((extChartAt I c).symm y)) 2 (μ.restrict K) := by
    apply memLp_comp_symm_of_compactWeighted_memLp I μ (halfSpaceBasis e) c
      continuous_const (fun _ ↦ zero_lt_one) 0 hK hKT
    simpa only [hw] using hf n
  obtain ⟨hgchart, htchart⟩ := CompactChartConvergence.original I μ (halfSpaceBasis e)
    c hK hKT hf hg ht
  have hs : ∀ y ∈ upperHalfPlane,
      ψ ((affine (coordinateFrame e) (-coordinateFrame e z)).symm y) ≠ 0 →
      (affine (coordinateFrame e) (-coordinateFrame e z)).symm y ∈ K := by
    intro y hy hne
    exact hsupport ⟨subset_tsupport ψ hne,
      FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hy⟩
  exact CompactAffineL2Convergence.raw_on μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e z) hK ψ hψ measurableSet_upperHalfPlane hs
    hfchart hgchart htchart

/-- Energy convergence gives actual localized half-plane scalar convergence.
The physical compact, finite measure and local L2 hypotheses are derived. -/
theorem energy (c : M) (ψ : E → ℝ) (hψ : Continuous ψ) (z : E)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hsupport : tsupport ψ ∩ range I ⊆ K) (hz : z ∈ frontier (range I)) :
    let S := (extChartAt I c).symm '' K
    let hS : IsCompact S := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
    let : IsFiniteMeasureOnCompacts (ν) := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I μ (halfSpaceBasis e)
    ∀ (T : DirichletEnergyCompletion.Space I (ν) →L[ℝ] Lp ℝ 2 ((ν).restrict S)),
      (∀ v : DirichletEnergySeminorm.Test I (ν),
        T (v : DirichletEnergyCompletion.Space I (ν)) = EnergyTestLocalL2.reading I (ν) S hS v) →
      ∀ (u : ℕ → DirichletEnergySeminorm.Test I (ν)) (w : DirichletEnergyCompletion.Space I (ν)),
      Tendsto (fun n ↦ (u n : DirichletEnergyCompletion.Space I (ν))) atTop (𝓝 w) →
      ∀ f : M → ℝ, f =ᵐ[(ν).restrict S] (T w : M → ℝ) →
        MemLp (scalar e c ψ z f) 2 (volume.restrict upperHalfPlane) ∧
        (∀ n, MemLp (scalar e c ψ z (DirichletEnergySeminorm.fn I (ν) (u n)))
          2 (volume.restrict upperHalfPlane)) ∧
        Tendsto (fun n ↦ (eLpNorm (fun y ↦
          scalar e c ψ z (DirichletEnergySeminorm.fn I (ν) (u n)) y - scalar e c ψ z f y)
          2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  intro S hS instFinite T hT u w hu f hf
  exact physical e μ c ψ hψ z hK hKT hsupport hz
    (fun n ↦ EnergyTestLocalL2.memLp I (ν) hS (u n))
    ((Lp.memLp (T w)).ae_eq hf.symm)
    (EnergyScalarConvergence.tendsto I (ν) hS T hT hu f hf)

end SteklovLean.EnergyBoundaryScalarConvergence

/-- info: 'SteklovLean.EnergyBoundaryScalarConvergence.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyBoundaryScalarConvergence.physical

/-- info: 'SteklovLean.EnergyBoundaryScalarConvergence.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyBoundaryScalarConvergence.energy
