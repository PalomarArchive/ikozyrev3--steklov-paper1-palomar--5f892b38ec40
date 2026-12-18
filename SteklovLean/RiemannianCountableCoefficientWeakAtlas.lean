module

public import SteklovLean.RiemannianHessianCanonicalReadings

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianCountableCoefficientWeakAtlas
open GenuineWeakW22 InvariantWeakW22 InvariantFieldChartLimits
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

/-- Compact full-chart weak neighborhoods yield an actual countable full
Sobolev atlas. The model patch is exactly the selected compact, so the test
domain is its true open interior. Local weak neighborhoods and physical coefficient bounds are explicit input;
the same selected patches retain both coefficient bounds. -/
theorem exists_atlas (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hlocal : ∀ p : M, ∃ (c : M) (K : Set E), IsCompact K ∧
      K ⊆ (extChartAt I c).target ∧ ((extChartAt I c).symm '' K) ∈ 𝓝 p ∧
      (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
        (RiemannianHessianCanonicalReadings.rawSecondFieldChartReading I b c G A i j) (b i) (b j) (interior K)) ∧
      (∀ i, MemLp (fun q ↦ G q (chartFrameFib I c q (b i))) 2
        (ν.restrict ((extChartAt I c).symm '' K))) ∧
      ∀ i j, MemLp (fun q ↦ A q (chartFrameFib I c q (b i)) (chartFrameFib I c q (b j))) 2
        (ν.restrict ((extChartAt I c).symm '' K))) :
    ∃ (C : WeakW22Atlas (M := M) I) (K : ℕ → Set E),
      (∀ n, IsCompact (K n) ∧ K n ⊆ (extChartAt I (C.centres n)).target ∧
        C.patch n = (extChartAt I (C.centres n)).symm '' K n ∧
        WeakW22Atlas.modelPatch I C n = K n ∧ IsCompact (C.patch n)) ∧
      (∀ p : M, ∃ n, C.patch n ∈ 𝓝 p) ∧
      (∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I (C.centres n) f)
        (gradientFieldChartReading I b (C.centres n) G i)
        (RiemannianHessianCanonicalReadings.rawSecondFieldChartReading I b (C.centres n) G A i j)
        (b i) (b j) (WeakW22Atlas.testDomain I C n)) ∧
      (∀ n i, MemLp (fun q ↦ G q (chartFrameFib I (C.centres n) q (b i))) 2 (ν.restrict (C.patch n))) ∧
      ∀ n i j, MemLp (fun q ↦ A q (chartFrameFib I (C.centres n) q (b i))
        (chartFrameFib I (C.centres n) q (b j))) 2 (ν.restrict (C.patch n)) := by
  classical
  choose c K hK hKT hN hw hfirst hsecond using hlocal
  have hopen (p : M) : ∃ V : Set M, V ⊆ (extChartAt I (c p)).symm '' K p ∧
      IsOpen V ∧ p ∈ V := mem_nhds_iff.mp (hN p)
  choose V hVK hV hpV using hopen
  obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof (univ : Set M)).indexed_countable_subcover
    V hV (fun p _ ↦ mem_iUnion.mpr ⟨p, hpV p⟩)
  let P : ℕ → Set M := fun n ↦ (extChartAt I (c (a n))).symm '' K (a n)
  have hP (n : ℕ) : IsCompact (P n) := (hK (a n)).image_of_continuousOn
    ((continuousOn_extChartAt_symm (c (a n))).mono (hKT (a n)))
  have hcover (p : M) : ∃ n, p ∈ P n := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ha (mem_univ p))
    exact ⟨n, hVK (a n) hn⟩
  let C : WeakW22Atlas (M := M) I := {
    centres := fun n ↦ c (a n)
    patch := P
    patch_measurable := fun n ↦ (hP n).measurableSet
    patch_subset_source := fun n p hp ↦ by
      obtain ⟨y, hy, rfl⟩ := hp
      exact (extChartAt I (c (a n))).map_target (hKT (a n) hy)
    cover := hcover }
  have hmodel (n : ℕ) : WeakW22Atlas.modelPatch I C n = K (a n) := by
    change (extChartAt I (c (a n))) '' ((extChartAt I (c (a n))).symm '' K (a n)) = K (a n)
    ext y
    constructor
    · rintro ⟨p, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [(extChartAt I (c (a n))).right_inv (hKT (a n) hz)] using hz
    · intro hy
      exact ⟨(extChartAt I (c (a n))).symm y, ⟨y, hy, rfl⟩,
        (extChartAt I (c (a n))).right_inv (hKT (a n) hy)⟩
  refine ⟨C, fun n ↦ K (a n), fun n ↦ ⟨hK (a n), hKT (a n), rfl, hmodel n, hP n⟩, ?_, ?_, fun n ↦ hfirst (a n), fun n ↦ hsecond (a n)⟩
  · intro p
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ha (mem_univ p))
    exact ⟨n, Filter.mem_of_superset ((hV (a n)).mem_nhds hn) (hVK (a n))⟩
  · intro n i j
    simpa only [WeakW22Atlas.testDomain, hmodel n] using hw (a n) i j

/-- The selected atlas carries the same physical fields with actual weak
second readings and the intrinsic connection equation. Physical first and
corrected second coefficient L2 are retained.
Global weighted norm slots are not inferred here. -/
theorem exists_carrier (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hlocal : ∀ p : M, ∃ (c : M) (K : Set E), IsCompact K ∧
      K ⊆ (extChartAt I c).target ∧ ((extChartAt I c).symm '' K) ∈ 𝓝 p ∧
      (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
        (RiemannianHessianCanonicalReadings.rawSecondFieldChartReading I b c G A i j) (b i) (b j) (interior K)) ∧
      (∀ i, MemLp (fun q ↦ G q (chartFrameFib I c q (b i))) 2
        (ν.restrict ((extChartAt I c).symm '' K))) ∧
      ∀ i j, MemLp (fun q ↦ A q (chartFrameFib I c q (b i)) (chartFrameFib I c q (b j))) 2
        (ν.restrict ((extChartAt I c).symm '' K))) :
    ∃ (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
      u.fn = f ∧ u.gradient = G ∧ u.hessian = A ∧
      (∀ n, IsCompact (C.patch n)) ∧ (∀ p : M, ∃ n, C.patch n ∈ 𝓝 p) ∧
      (∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I (C.centres n) u.fn)
        (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
        (b i) (b j) (WeakW22Atlas.testDomain I C n)) ∧
      (∀ n i, MemLp (u.gradientCoeff n i) 2 (ν.restrict (C.patch n))) ∧
      (∀ n i j, MemLp (u.hessianCoeff n i j) 2 (ν.restrict (C.patch n))) ∧
      (∀ n p, p ∈ C.patch n →
        u.gradient p = WeakCotangentGluing.localCotangentField I b (C.centres n) (u.gradientCoeff n) p) ∧
      (∀ n p, p ∈ C.patch n →
        u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p) ∧
      ∀ τ : Measure M, ConnectionCompatibleWeakW22.HasConnectionHessian I b
        (RiemannianChartHessian.coefficients I) τ C u := by
  obtain ⟨C, K, hK, hN, hw, hfirst, hsecond⟩ := exists_atlas I b μ ν f G A hlocal
  refine ⟨C, RiemannianCompatibleWeakW22.rawFromFields I b C f G A,
    rfl, rfl, rfl, fun n ↦ (hK n).2.2.2.2, hN, ?_, hfirst, hsecond, ?_, ?_, ?_⟩
  · exact hw
  · intro n p hp
    exact InvariantWeakLimitCarrier.localCotangentField_of_frame_readings I b
      (C.patch_subset_source n hp) G
  · intro n p hp
    exact InvariantWeakLimitCarrier.localCovariant2Field_of_frame_readings I b
      (C.patch_subset_source n hp) A
  · intro ν
    exact RiemannianCompatibleWeakW22.rawFromFields_hasMetricHessian I b C ν f G A

/-- Original SAME-data local weak families and compatible physical compact
neighborhoods supply the canonical atlas input; no canonical weak-reading
assumption is needed from the caller. -/
theorem of_compatible_neighborhoods (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (hlocal : ∀ p : M, ∃ (c : M) (K S : Set E) (J : Fin 2 → Fin 2 → E → ℝ),
      IsCompact K ∧ K ⊆ (extChartAt I c).target ∧ ((extChartAt I c).symm '' K) ∈ 𝓝 p ∧
      IsOpen S ∧ K ∩ interior (range I) ⊆ S ∧
      (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
        (J i j) (b i) (b j) S) ∧
      (∀ i, MemLp (fun q ↦ G q (chartFrameFib I c q (b i))) 2
        (ν.restrict ((extChartAt I c).symm '' K))) ∧
      ∀ i j, MemLp (fun q ↦ A q (chartFrameFib I c q (b i)) (chartFrameFib I c q (b j))) 2
        (ν.restrict ((extChartAt I c).symm '' K))) :
    ∃ (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
      u.fn = f ∧ u.gradient = G ∧ u.hessian = A ∧
      (∀ n, IsCompact (C.patch n)) ∧ (∀ p : M, ∃ n, C.patch n ∈ 𝓝 p) ∧
      (∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I (C.centres n) u.fn)
        (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
        (b i) (b j) (WeakW22Atlas.testDomain I C n)) ∧
      (∀ n i, MemLp (u.gradientCoeff n i) 2 (ν.restrict (C.patch n))) ∧
      (∀ n i j, MemLp (u.hessianCoeff n i j) 2 (ν.restrict (C.patch n))) ∧
      (∀ n p, p ∈ C.patch n →
        u.gradient p = WeakCotangentGluing.localCotangentField I b (C.centres n) (u.gradientCoeff n) p) ∧
      (∀ n p, p ∈ C.patch n →
        u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p) ∧
      ∀ τ : Measure M, ConnectionCompatibleWeakW22.HasConnectionHessian I b
        (RiemannianChartHessian.coefficients I) τ C u := by
  apply exists_carrier I b μ ν f G A
  intro p
  obtain ⟨c, K, S, J, hK, hKT, hN, hS, hKS, hw, hfirst, hsecond⟩ := hlocal p
  exact ⟨c, K, hK, hKT, hN, fun i j ↦
    RiemannianHessianCanonicalReadings.weak_on_interior I b μ f G A hA c J hS hw hK hKT hKS i j,
    hfirst, hsecond⟩


end SteklovLean.RiemannianCountableCoefficientWeakAtlas

/-- info: 'SteklovLean.RiemannianCountableCoefficientWeakAtlas.exists_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCountableCoefficientWeakAtlas.exists_atlas

/-- info: 'SteklovLean.RiemannianCountableCoefficientWeakAtlas.exists_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCountableCoefficientWeakAtlas.exists_carrier

/-- info: 'SteklovLean.RiemannianCountableCoefficientWeakAtlas.of_compatible_neighborhoods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCountableCoefficientWeakAtlas.of_compatible_neighborhoods
