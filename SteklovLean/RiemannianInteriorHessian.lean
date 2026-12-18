module

public import SteklovLean.CountableOriginalWeakPatches
public import SteklovLean.RiemannianPhysicalWeakHessianGluing

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianInteriorHessian
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

open RiemannianWeakCorrectedHessianTransition

/-- A physical intrinsic field locally represents the second weak derivatives
of the intrinsic scalar and covector, with the induced connection correction. -/
def Represents (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) : Prop :=
  ∀ p ∈ I.interior M, ∃ (c : M) (r : ℝ), 0 < r ∧
    let S := Metric.ball (extChartAt I c c) r
    let U := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' S
    ∃ J : Fin 2 → Fin 2 → E → ℝ,
      IsOpen U ∧ p ∈ U ∧ U ⊆ I.interior M ∧
      (∀ x ∈ U, x ∈ (chartAt H c).source ∧ extChartAt I c x ∈ S ∧
        extChartAt I c x ∈ interior (range I)) ∧
      (∀ i k, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I c f)
        (InvariantFieldChartLimits.gradientFieldChartReading I b c G i)
        (J i k) (b i) (b k) S) ∧
      ∀ᵐ x ∂(riemannianMeasure (M := M) I μ b).restrict U,
        A x = localCorrectedHessianFromChart (I := I) b c
          (InvariantFieldChartLimits.gradientFieldChartReading I b c G) J x

/-- Pointwise original weak patches give a single physical Hessian throughout
the interior. Empty interior is allowed; no global norm bound is asserted. -/
theorem exists_field (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Hpatch : ∀ c ∈ I.interior M, ∃ r : ℝ, 0 < r ∧
      let S := Metric.ball (extChartAt I c c) r
      let U := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' S
      ∃ J : Fin 2 → Fin 2 → E → ℝ,
        IsOpen U ∧ c ∈ U ∧ U ⊆ I.interior M ∧
        (∀ p ∈ U, p ∈ (chartAt H c).source ∧ extChartAt I c p ∈ S ∧
          extChartAt I c p ∈ interior (range I)) ∧
        ∀ i k, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I c f)
          (InvariantFieldChartLimits.gradientFieldChartReading I b c G i)
          (J i k) (b i) (b k) S) :
    ∃ A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ,
      Represents I b μ f G A ∧ ∀ p, p ∉ I.interior M → A p = 0 := by
  classical
  by_cases hn : Nonempty (I.interior M)
  · let := hn
    obtain ⟨c, r, J, hp, hcover⟩ :=
      CountableOriginalWeakPatches.exists_cover I b μ f G Hpatch
    let S := fun n ↦ Metric.ball (extChartAt I (c n) (c n)) (r n)
    let U := fun n ↦ (extChartAt I (c n)).source ∩ (extChartAt I (c n)) ⁻¹' S n
    obtain ⟨A, hA, hzero⟩ := RiemannianPhysicalWeakHessianGluing.exists_field I μ b f c S U
      (fun n ↦ InvariantFieldChartLimits.gradientFieldChartReading I b (c n) G) J
      (fun _ ↦ Metric.isOpen_ball) (fun n ↦ (hp n).2.1.measurableSet)
      (fun n ↦ (hp n).2.2.2.2.1) (fun n ↦ (hp n).2.2.2.2.2)
    refine ⟨A, ?_, ?_⟩
    · intro p hpi
      obtain ⟨n, hn⟩ := hcover p hpi
      exact ⟨c n, r n, (hp n).1, J n, (hp n).2.1, hn,
        (hp n).2.2.2.1, (hp n).2.2.2.2.1, (hp n).2.2.2.2.2, hA n⟩
    · intro p hpi
      apply hzero p
      intro n hpn
      exact hpi ((hp n).2.2.2.1 hpn)
  · refine ⟨fun _ ↦ 0, ?_, fun _ _ ↦ rfl⟩
    intro p hp
    exact (hn ⟨⟨p, hp⟩⟩).elim

end SteklovLean.RiemannianInteriorHessian

/-- info: 'SteklovLean.RiemannianInteriorHessian.exists_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianInteriorHessian.exists_field
