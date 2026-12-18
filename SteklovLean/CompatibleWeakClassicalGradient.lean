module

public import SteklovLean.ClassicalWeakChartDerivative

@[expose] public section

/-! # The original weak covector agrees with a local C1 representative
Scalar a.e. equality on an open set and its C1 representative determine the
actual weak covector by local weak uniqueness, physical chart transport and
the unchanged full atlas. Existence of such a representative is not asserted.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.CompatibleWeakClassicalGradient
open ClosableManifold GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas
open BoundaryWeakUniqueness BoundaryWeakScalarClasses WeakDeriv WeakCotangentGluing
open ClassicalWeakChartDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
  {u : WeakW22Raw I (C.fullAtlas I)}

omit [T2Space M] in
/-- Each stored original weak coefficient equals the genuine classical
reading on the chosen open set, for any output density. No measurability
premise on the dependent equality predicate is needed. -/
theorem coefficient_eq_classical (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (hu : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) u)
    {S : Set M} (hS : IsOpen S) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S)
    (hfn : ∀ᵐ p ∂MS.mu0 I μ b rho δ, p ∈ S → u.fn p = f p)
    (w : M → ℝ≥0∞) (n : ℕ) (i : Fin 2) :
    ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict ((C.fullAtlas I).patch n),
      p ∈ S → u.gradientCoeff n i p =
        mvfderiv I f p (SteklovLean.chartFrameFib I (C.centres n) p (b i)) := by
  let c := C.centres n
  have he := ae_chart_of_ae_weighted I μ b c hrho hpos (2 * δ) hfn
  have hw := hu.weak_reading n i 0
  rw [C.testDomain_fullAtlas I n] at hw
  have hw₁ : HasWeakLineDerivAtOnLocallyL2 μ (chartRep I c u.fn)
      (gradientCoeffChartReading I u n i) (b i) (modelDomain I c S) := by
    refine ⟨fun φ hφ hφc hφU ↦ hw.1.1 φ hφ hφc (hφU.trans inter_subset_left), ?_⟩
    intro K hK hKU
    have hKslots := hw.2 K hK (hKU.trans inter_subset_left)
    exact ⟨hKslots.1, hKslots.2.1⟩
  have he₁ : ∀ᵐ y ∂μ, y ∈ modelDomain I c S → chartRep I c u.fn y = chartRep I c f y := by
    filter_upwards [he] with y hy hyU
    rw [chartRep_eq_of_mem I c u.fn hyU.1, chartRep_eq_of_mem I c f hyU.1]
    exact hy (chartU_subset_target I c hyU.1) hyU.2
  have hq := weakCoefficient_eq_fderiv I μ c hS hf (b i) hw₁ he₁
  apply ae_weighted_source_of_ae_interior_chart I μ b c w
  filter_upwards [hq] with y hy hyU hyS
  exact (hy ⟨hyU, hyS⟩).trans (fderiv_chartRep_reading I c hS hf ⟨hyU, hyS⟩ (b i))

/-- The original intrinsic weak covector is identified on the entire open
set, using the original weighted gradient slot and the full boundary atlas. -/
theorem gradient_eq_classical_weighted (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (hu : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) u)
    {S : Set M} (hS : IsOpen S) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S)
    (hfn : ∀ᵐ p ∂MS.mu0 I μ b rho δ, p ∈ S → u.fn p = f p) :
    ∀ᵐ p ∂MS.mu1 I μ b rho δ, p ∈ S → u.gradient p = mvfderiv I f p := by
  apply ae_weighted_of_full_readings I μ b C (Pointwise.wt rho (2 * δ + 2))
  intro n
  have hc : ∀ᵐ p ∂(MS.mu1 I μ b rho δ).restrict ((C.fullAtlas I).patch n), ∀ i,
      p ∈ S → u.gradientCoeff n i p =
        mvfderiv I f p (SteklovLean.chartFrameFib I (C.centres n) p (b i)) :=
    ae_all_iff.mpr fun i ↦ coefficient_eq_classical I μ b C hrho hpos hu hS hf hfn
      (Pointwise.wt rho (2 * δ + 2)) n i
  filter_upwards [hc, hu.gradient_chart_reading n,
    ae_restrict_mem ((C.fullAtlas I).patch_measurable n)] with p hp hread hpatch hpS
  rw [hread]
  unfold localCotangentField
  have he : (fun i ↦ u.gradientCoeff n i p) =
      (fun i ↦ mvfderiv I f p (SteklovLean.chartFrameFib I (C.centres n) p (b i))) :=
    funext fun i ↦ hp i hpS
  rw [he]
  exact CoordinateWeakD1.chartCovector_basisReadings_eq I b (C.centres n) p hpatch (mvfderiv I f p)

/-- Positivity of the original weight gives agreement for the actual
physical Riemannian volume itself, not only for a weighted seminorm slot. -/
theorem gradient_eq_classical (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (hu : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) u)
    {S : Set M} (hS : IsOpen S) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S)
    (hfn : ∀ᵐ p ∂MS.mu0 I μ b rho δ, p ∈ S → u.fn p = f p) :
    ∀ᵐ p ∂Pointwise.riemannianMeasure I μ b, p ∈ S → u.gradient p = mvfderiv I f p :=
  (withDensity_absolutelyContinuous'
    (Pointwise.measurable_wt hrho (2 * δ + 2)).aemeasurable
    (Eventually.of_forall fun p ↦ (Pointwise.wt_pos (hpos p) (2 * δ + 2)).ne')).ae_le
      (gradient_eq_classical_weighted I μ b C hrho hpos hu hS hf hfn)

end SteklovLean.CompatibleWeakClassicalGradient

/-- info: 'SteklovLean.CompatibleWeakClassicalGradient.coefficient_eq_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakClassicalGradient.coefficient_eq_classical

/-- info: 'SteklovLean.CompatibleWeakClassicalGradient.gradient_eq_classical_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakClassicalGradient.gradient_eq_classical_weighted

/-- info: 'SteklovLean.CompatibleWeakClassicalGradient.gradient_eq_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakClassicalGradient.gradient_eq_classical
