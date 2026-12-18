module

public import SteklovLean.CompactChartConvergence
public import SteklovLean.EnergyChartFrameLimit

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.EnergyChartRetainedLimit
open CompactChartL2Transport ChartTransport RiemannianGradient DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Energy-Cauchy original tests have a common covector limit whose actual
frame components converge in Haar L2 on every compact coordinate piece,
retaining global intrinsic convergence for the same covector field. -/
theorem exists_limit :
    let ν := Pointwise.riemannianMeasure I μ b
    let : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I μ b
    ∀ u : ℕ → Test I ν, CauchySeq u →
      ∃ G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ,
        MemLp (fun x ↦ ‖G x‖) 2 ν ∧
        (∀ n, MemLp (fun x ↦ ‖mvfderiv I (fn I ν (u n)) x - G x‖) 2 ν) ∧
        Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (fn I ν (u n)) x - G x‖)
          2 ν).toReal) atTop (𝓝 0) ∧
        ∀ (c : M) (i : Fin 2) (K : Set E), IsCompact K → K ⊆ (extChartAt I c).target →
          let q := (extChartAt I c).symm
          let v := frame (trivializationAt E (TangentSpace I (M := M)) c) b i
          MemLp (fun y ↦ G (q y) (v (q y))) 2 (μ.restrict K) ∧
          Tendsto (fun n ↦ (eLpNorm (fun y ↦
            fderivWithin ℝ (fn I ν (u n) ∘ q) (range I) y (b i) - G (q y) (v (q y)))
            2 (μ.restrict K)).toReal) atTop (𝓝 0) := by
  intro ν instFinite u hu
  obtain ⟨a, G, ha, hlim, hG, hdiff, hconv⟩ := EnergyDifferentialLimit.exists_limit I ν hu
  have hframes := fun (c : M) (b : Module.Basis (Fin 2) ℝ E) (i : Fin 2) (S : Set M)
      (hS : IsCompact S) (hSc : S ⊆ (chartAt H c).source) ↦
    EnergyChartFrameLimit.on_compact I ν c b i (S := S) hS hSc u G hG hdiff hlim hconv
  refine ⟨G, hG, hdiff, hconv, ?_⟩
  intro c i K hK hKT q v
  have hS : IsCompact ((extChartAt I c).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  have hSc : (extChartAt I c).symm '' K ⊆ (chartAt H c).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
  obtain ⟨hg, hd, ht⟩ := hframes c b i _ hS hSc
  have hm (n : ℕ) : MemLp (fun x ↦ mvfderiv I (fn I ν (u n)) x (v x)) 2
      (ν.restrict ((extChartAt I c).symm '' K)) := by
    have h := (hd n).add hg
    convert h using 1
    funext x
    exact (sub_add_cancel _ _).symm
  have H := CompactChartConvergence.original I μ b c hK hKT hm hg ht
  refine ⟨H.1, H.2.congr ?_⟩
  intro n
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  dsimp only [q]
  rw [ClosableManifold.fderivWithin_chart_eq_component I c b i
    ((regular I ν (u n)).mdifferentiable (by norm_num)) (hKT hy)]

end SteklovLean.EnergyChartRetainedLimit

/-- info: 'SteklovLean.EnergyChartRetainedLimit.exists_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyChartRetainedLimit.exists_limit
