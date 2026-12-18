module

public import SteklovLean.EnergyInteriorChartDerivative
public import SteklovLean.CompactChartConvergence
public import SteklovLean.EnergyTestLocalL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyInteriorApproximation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

local notation "ν" => Pointwise.riemannianMeasure (M := M) I μ b

/-- One literal localized sequence has common compact support, C2 regularity,
value convergence and convergence of both actual first derivatives. Inputs are
the physical scalar and within-chart limits retained for the original energy sequence. -/
theorem on_chart (c : M) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ ClosableManifold.chartU I c) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ K)
    (u : ℕ → DirichletEnergySeminorm.Test I (ν)) (f : M → ℝ) (G : Fin 2 → E → ℝ)
    (hf : MemLp f 2 ((ν).restrict ((extChartAt I c).symm '' K)))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ DirichletEnergySeminorm.fn I (ν) (u n) x - f x)
      2 ((ν).restrict ((extChartAt I c).symm '' K))).toReal) atTop (𝓝 0))
    (hG : ∀ i, MemLp (G i) 2 (μ.restrict K) ∧
      Tendsto (fun n ↦ (eLpNorm (fun z ↦
        fderivWithin ℝ (DirichletEnergySeminorm.fn I (ν) (u n) ∘ (extChartAt I c).symm)
          (range I) z (b i) - G i z) 2 (μ.restrict K)).toReal) atTop (𝓝 0)) :
    let q := (BasisPairJacobian.toPair b).symm
    let V := fun n y ↦ ψ (q y) * DirichletEnergySeminorm.fn I (ν) (u n) ((extChartAt I c).symm (q y))
    let F := fun y ↦ ψ (q y) * f ((extChartAt I c).symm (q y))
    let J := fun i y ↦ ψ (q y) * G i (q y) + fderiv ℝ ψ (q y) (b i) * f ((extChartAt I c).symm (q y))
    ∃ B : Set (ℝ × ℝ), IsCompact B ∧
      B ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c ∧
      (∀ n, ContDiff ℝ 2 (V n) ∧ HasCompactSupport (V n) ∧ tsupport (V n) ⊆ B) ∧
      MemLp F 2 volume ∧ (∀ n, MemLp (V n) 2 volume) ∧
      Tendsto (fun n ↦ (eLpNorm (fun y ↦ V n y - F y) 2 volume).toReal) atTop (𝓝 0) ∧
      ∀ i, MemLp (J i) 2 volume ∧
        (∀ n, MemLp (fun y ↦ fderiv ℝ (V n) y (BasisPairJacobian.toPair b (b i))) 2 volume) ∧
        Tendsto (fun n ↦ (eLpNorm (fun y ↦
          fderiv ℝ (V n) y (BasisPairJacobian.toPair b (b i)) - J i y) 2 volume).toReal)
          atTop (𝓝 0) := by
  letI : IsFiniteMeasureOnCompacts (ν) := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I μ b
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  intro q V F J
  have hKT := hKU.trans (ChartBridge.chartU_subset_target'' I c)
  have hS := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  have hfn := fun n ↦ EnergyTestLocalL2.memLp I (ν) hS (u n)
  obtain ⟨hfchart, hvchart⟩ := CompactChartConvergence.original I μ b c hK hKT hfn hf hv
  have hm (n : ℕ) : MemLp (DirichletEnergySeminorm.fn I (ν) (u n) ∘ (extChartAt I c).symm)
      2 (μ.restrict K) := by
    exact (CompactChartConvergence.original I μ b c hK hKT (fun _ : ℕ ↦ hfn n) (hfn n)
      (by simp)).1
  have hscalar := CompactAffineL2Convergence.raw_on μ volume (BasisPairJacobian.toPair b) 0
    hK ψ hψ.continuous (MeasurableSet.univ : MeasurableSet (univ : Set (ℝ × ℝ)))
    (fun y _ hy ↦ hs (subset_tsupport ψ hy)) hm hfchart hvchart
  have hscalar' : MemLp F 2 volume ∧ (∀ n, MemLp (V n) 2 volume) ∧
      Tendsto (fun n ↦ (eLpNorm (fun y ↦ V n y - F y) 2 volume).toReal) atTop (𝓝 0) := by
    simpa only [V, F, q, AffineHaarWeakTransport.affine_symm_apply, sub_zero,
      Measure.restrict_univ, Function.comp_apply] using hscalar
  let B := BasisPairJacobian.toPair b '' tsupport ψ
  have hB : IsCompact B := hψc.image (BasisPairJacobian.toPair b).continuous
  refine ⟨B, hB, image_mono (hs.trans hKU), ?_, hscalar'.1, hscalar'.2.1, hscalar'.2.2, ?_⟩
  · intro n
    have hr := InteriorCutoffDerivative.regular ψ
      (DirichletEnergySeminorm.fn I (ν) (u n) ∘ (extChartAt I c).symm)
      (hψ.of_le (by simp)) (fun z hz ↦ EnergyInteriorChartDerivative.regular I (ν) c (u n) (hKU (hs hz)))
    have hsV : tsupport (V n) ⊆ B := by
      intro y hy
      have hh := tsupport_mul_subset_left (f := fun y ↦ ψ (q y))
        (g := fun y ↦ DirichletEnergySeminorm.fn I (ν) (u n) ((extChartAt I c).symm (q y))) hy
      have ht := tsupport_comp_subset_preimage ψ q.continuous hh
      exact ⟨q y, ht, (BasisPairJacobian.toPair b).apply_symm_apply y⟩
    exact ⟨hr.comp q.contDiff, hB.of_isClosed_subset (isClosed_tsupport _) hsV, hsV⟩
  · intro i
    exact EnergyInteriorChartDerivative.localized_first I μ b (ν) c i hK hKU ψ hψ hs u
      (f ∘ (extChartAt I c).symm) (G i) hfchart (hG i).1 hvchart (hG i).2

end SteklovLean.EnergyInteriorApproximation

/-- info: 'SteklovLean.EnergyInteriorApproximation.on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyInteriorApproximation.on_chart
