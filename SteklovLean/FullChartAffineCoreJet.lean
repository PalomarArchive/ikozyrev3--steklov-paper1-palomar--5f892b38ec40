module

public import SteklovLean.FullChartCoreJet
public import SteklovLean.FullChartAffineWeakJet

@[expose] public section

/-! # Canonical core readings under the actual affine Haar transport
Almost-everywhere statements use the derived nonzero Haar factor, with no
volume-preserving premise. Every transported slot is the old L2 pullback.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartAffineCoreJet
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas ClosableManifold CompatibleInteriorCanonicalReadings
open FullChartCoherentWeakJet FullChartCoreJet FullChartAffineWeakJet AffineHaarWeakTransport

section Haar
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure D) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] D) (a : D)

/-- Actual inverse affine coordinates preserve almost-everywhere predicates
between the prescribed Haar measures because the derived factor is nonzero. -/
theorem ae_inverse {P : E → Prop} (hP : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ y ∂ν, P ((affine L a).symm y) := by
  have hp : MeasurePreserving (affine L a).symm (Measure.map (affine L a) μ) μ :=
    MeasurePreserving.symm (affine L a).toMeasurableEquiv
      ⟨(affine L a).continuous.measurable, rfl⟩
  have ht := hp.quasiMeasurePreserving.ae hP
  rw [map_affine μ ν L a] at ht
  exact (Measure.ae_ennreal_smul_measure_iff (haarFactor_pos μ ν L).ne').mp ht
end Haar

variable {E H M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] (ν : Measure D) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] D) (a : D)

/-- The transported core jet has the same original scalar and intrinsic
readings at the literal inverse-coordinate point. -/
theorem transportedJet_coe_on_one
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) (i j : Fin 2) :
    let v := transportedJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ ν L a
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
    ∀ᵐ y ∂ν, (affine L a).symm y ∈ chartU I (C.centres n) → (affine L a).symm y ∈ K →
      ψ =ᶠ[𝓝 ((affine L a).symm y)] 1 →
      v.1 y = (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm ((affine L a).symm y)) ∧
      v.2.1 i y = first I μ b F rho δ hE C (C.centres n) u i ((affine L a).symm y) ∧
      v.2.2 i j y = second I μ b F rho δ hE C (C.centres n) u i j ((affine L a).symm y) := by
  let w := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
    (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
  have hc := ae_inverse μ ν L a
    (coherentJet_coe_on_one I μ b C F rho δ hE hrho hpos n u hK hKT ψ hψ i j)
  have h0 := transportL2_coe_ae μ ν L a w.1 (.rfl : (w.1 : E → ℝ) =ᵐ[μ] w.1)
  have h1 := transportL2_coe_ae μ ν L a (w.2.1 i) (.rfl : (w.2.1 i : E → ℝ) =ᵐ[μ] w.2.1 i)
  have h2 := transportL2_coe_ae μ ν L a (w.2.2 i j) (.rfl : (w.2.2 i j : E → ℝ) =ᵐ[μ] w.2.2 i j)
  dsimp only
  change ∀ᵐ y ∂ν, (affine L a).symm y ∈ chartU I (C.centres n) → (affine L a).symm y ∈ K →
    ψ =ᶠ[𝓝 ((affine L a).symm y)] 1 →
    (transportL2 μ ν L a w.1) y = _ ∧
      (transportL2 μ ν L a (w.2.1 i)) y = _ ∧ (transportL2 μ ν L a (w.2.2 i j)) y = _
  filter_upwards [hc, h0, h1, h2] with y hy hy0 hy1 hy2 hyU hyK hone
  exact ⟨hy0.trans (hy hyU hyK hone).1,
    hy1.trans (hy hyU hyK hone).2.1, hy2.trans (hy hyU hyK hone).2.2⟩

end SteklovLean.FullChartAffineCoreJet

/-- info: 'SteklovLean.FullChartAffineCoreJet.ae_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartAffineCoreJet.ae_inverse

/-- info: 'SteklovLean.FullChartAffineCoreJet.transportedJet_coe_on_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartAffineCoreJet.transportedJet_coe_on_one
