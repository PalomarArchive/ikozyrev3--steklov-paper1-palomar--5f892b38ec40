module

public import SteklovLean.SymmetricWeakCarrier

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.WeightedWeakCarrierReadings
open GenuineWeakW22 InvariantWeakW22
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

/-- Physical coefficient control and field reconstruction supply the actual
weighted measurability and reconstruction slots. Global norm measurability
also follows; this theorem does not assert global weighted integrability. -/
theorem weighted (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C)
    (hg : ∀ n i, MemLp (u.gradientCoeff n i) 2
      ((riemannianMeasure (M := M) I μ b).restrict (C.patch n)))
    (hh : ∀ n i j, MemLp (u.hessianCoeff n i j) 2
      ((riemannianMeasure (M := M) I μ b).restrict (C.patch n)))
    (hgr : ∀ n, ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict (C.patch n),
      u.gradient p = WeakCotangentGluing.localCotangentField I b (C.centres n) (u.gradientCoeff n) p)
    (hhr : ∀ n, ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict (C.patch n),
      u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p)
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2) :
    (∀ n i, AEStronglyMeasurable (u.gradientCoeff n i)
      ((MS.mu1 I μ b rho delta).restrict (C.patch n))) ∧
    (∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
      ((MS.mu2 I μ b rho delta).restrict (C.patch n))) ∧
    (∀ n, ∀ᵐ p ∂(MS.mu1 I μ b rho delta).restrict (C.patch n),
      u.gradient p = WeakCotangentGluing.localCotangentField I b (C.centres n) (u.gradientCoeff n) p) ∧
    (∀ n, ∀ᵐ p ∂(MS.mu2 I μ b rho delta).restrict (C.patch n),
      u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p) ∧
    AEStronglyMeasurable (invariantGradientNorm I u) (MS.mu1 I μ b rho delta) ∧
    AEStronglyMeasurable (invariantHessianNorm I hE u) (MS.mu2 I μ b rho delta) := by
  have hac1 : MS.mu1 I μ b rho delta ≪ riemannianMeasure (M := M) I μ b :=
    withDensity_absolutelyContinuous _ _
  have hac2 : MS.mu2 I μ b rho delta ≪ riemannianMeasure (M := M) I μ b :=
    withDensity_absolutelyContinuous _ _
  refine ⟨fun n i ↦ (hg n i).aestronglyMeasurable.mono_ac (hac1.restrict _),
    fun n i j ↦ (hh n i j).aestronglyMeasurable.mono_ac (hac2.restrict _),
    fun n ↦ (hac1.restrict _).ae_le (hgr n),
    fun n ↦ (hac2.restrict _).ae_le (hhr n), ?_, ?_⟩
  · exact invariantGradientNorm_aestronglyMeasurable I μ b rho delta C u
      (fun n i ↦ (hg n i).aestronglyMeasurable) hgr
  · exact invariantHessianNorm_aestronglyMeasurable I μ b rho delta hE C u
      (fun n i j ↦ (hh n i j).aestronglyMeasurable) hhr

/-- Finite physical energy supplies the first global weighted Sobolev slot
whenever rho is at least one and delta is at most minus one. This includes
the entire paper interval (-3,-2), and does not assume weighted integrability. -/
theorem gradient_mem (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C)
    (hG : MemLp (fun p ↦ ‖u.gradient p‖) 2 (riemannianMeasure (M := M) I μ b))
    (rho : M → ℝ) (delta : ℝ) (hrho : ∀ p, 1 ≤ rho p) (hdelta : delta ≤ -1) :
    MemLp (invariantGradientNorm I u) 2 (MS.mu1 I μ b rho delta) := by
  have hw : ∀ p, Pointwise.wt rho (2 * delta + 2) p ≤ 1 := by
    intro p
    change (ENNReal.ofReal (rho p)) ^ (2 * delta + 2) ≤ 1
    rcases lt_or_eq_of_le hdelta with hd | hd
    · apply ENNReal.rpow_le_one_of_one_le_of_neg
      · simpa using (ENNReal.ofReal_le_ofReal (hrho p))
      · linarith
    · simp [hd]
  have hmeasure : MS.mu1 I μ b rho delta ≤ riemannianMeasure (M := M) I μ b := by
    have h := withDensity_mono (μ := riemannianMeasure (M := M) I μ b)
      (Filter.Eventually.of_forall hw)
    change MS.mu1 I μ b rho delta ≤ (riemannianMeasure (M := M) I μ b).withDensity 1 at h
    simpa only [withDensity_one] using h
  exact hG.mono_measure hmeasure

end SteklovLean.WeightedWeakCarrierReadings

/-- info: 'SteklovLean.WeightedWeakCarrierReadings.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeightedWeakCarrierReadings.weighted

/-- info: 'SteklovLean.WeightedWeakCarrierReadings.gradient_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeightedWeakCarrierReadings.gradient_mem
