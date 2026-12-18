module

public import SteklovLean.MeasureFinite
public import SteklovLean.ContGrad

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter MeasureTheory Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.OriginalCompactEnergy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- Compact support of the original scalar supplies integrability of its
actual gradient energy in the original global Riemannian measure. -/
theorem integrable_energy {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hs : HasCompactSupport f) :
    Integrable (fun x ↦ ‖ContGrad.grad I f x‖^2) (Pointwise.riemannianMeasure I μ b) := by
  letI : IsFiniteMeasureOnCompacts (Pointwise.riemannianMeasure (M := M) I μ b) :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I μ b
  have hc : Continuous (fun x ↦ ‖ContGrad.grad I f x‖^2) := by
    simp only [ContGrad.norm_grad]
    exact (ContGrad.continuous_dfNorm_of_contMDiff I hf).pow 2
  have hsub : support (fun x ↦ ‖ContGrad.grad I f x‖^2) ⊆ tsupport f := by
    intro x hx
    by_contra hn
    have hz := ContGrad.grad_eq_zero_of_notMem_tsupport I hn
    exact hx (by simp [hz])
  have hcompact : HasCompactSupport (fun x ↦ ‖ContGrad.grad I f x‖^2) :=
    hs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsub (isClosed_tsupport f))
  exact hc.integrable_of_hasCompactSupport hcompact

end SteklovLean.OriginalCompactEnergy

/-- info: 'SteklovLean.OriginalCompactEnergy.integrable_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCompactEnergy.integrable_energy
