module

public import SteklovLean.RiemannianPhysicalHessianRegionCompatibility

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped Topology ContDiff Manifold BigOperators ENNReal
namespace SteklovLean.RiemannianPhysicalWeakHessianGluing
open WeakDeriv WeakCorrectedHessianGluing RiemannianWeakCorrectedHessianTransition
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- Countably many actual local second weak families of the same manifold
scalar glue to one intrinsic Hessian field on their union. Pairwise physical
compatibility is proved inside; outside that union the field is set to zero.
No weak regularity outside the patches or global norm estimate is asserted. -/
theorem exists_field (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (q : M → ℝ) (centres : ℕ → M)
    (S : ℕ → Set E) (U : ℕ → Set M)
    (g : ℕ → Fin 2 → E → ℝ) (h : ℕ → Fin 2 → Fin 2 → E → ℝ)
    (hS : ∀ n, IsOpen (S n)) (hU : ∀ n, MeasurableSet (U n))
    (hdom : ∀ n p, p ∈ U n → p ∈ (chartAt H (centres n)).source ∧
      extChartAt I (centres n) p ∈ S n ∧ extChartAt I (centres n) p ∈ interior (range I))
    (Hweak : ∀ n i j, HasWeakSecondLineDerivAtOnLocallyL2 mu
      (ClosableManifold.chartRep I (centres n) q) (g n i) (h n i j) (b i) (b j) (S n)) :
    ∃ G : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ,
      (∀ n, ∀ᵐ p ∂(riemannianMeasure (M := M) I mu b).restrict (U n),
        G p = localCorrectedHessianFromChart (I := I) b (centres n) (g n) (h n) p) ∧
      ∀ p, (∀ n, p ∉ U n) → G p = 0 := by
  classical
  let ν := riemannianMeasure (M := M) I mu b
  let A := fun n p ↦ localCorrectedHessianFromChart (I := I) b (centres n) (g n) (h n) p
  have hcompat (n m : ℕ) : ∀ᵐ p ∂ν.restrict (U n ∩ U m), A m p = A n p := by
    apply RiemannianPhysicalHessianRegionCompatibility.on_region I mu b (centres m) (centres n) q
      (g n) (g m) (h n) (h m) (hS n) (hS m) (Hweak n) (Hweak m)
    intro p hp
    exact ⟨(hdom n p hp.1).1, (hdom m p hp.2).1,
      (hdom n p hp.1).2.1, (hdom m p hp.2).2.1, (hdom n p hp.1).2.2⟩
  let G := fun p ↦ if hp : ∃ n, p ∈ U n then A (Nat.find hp) p else 0
  refine ⟨G, ?_, ?_⟩
  · intro n
    apply (ae_restrict_iff' (hU n)).2
    have hall : ∀ᵐ p ∂ν, ∀ m : ℕ, p ∈ U n ∩ U m → A m p = A n p := by
      apply ae_all_iff.2
      intro m
      exact (ae_restrict_iff' ((hU n).inter (hU m))).1 (hcompat n m)
    filter_upwards [hall] with p hp hpn
    have hex : ∃ n, p ∈ U n := ⟨n, hpn⟩
    dsimp only [G]
    rw [dite_eq_left hex]
    exact hp (Nat.find hex) ⟨hpn, Nat.find_spec hex⟩
  · intro p hp
    dsimp only [G]
    rw [dite_eq_right (by simpa only [not_exists] using hp)]

end SteklovLean.RiemannianPhysicalWeakHessianGluing

/-- info: 'SteklovLean.RiemannianPhysicalWeakHessianGluing.exists_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalWeakHessianGluing.exists_field
