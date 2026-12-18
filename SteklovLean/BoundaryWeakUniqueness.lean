module

public import SteklovLean.BoundaryWeakGluing

@[expose] public section

/-!
# Scalar uniqueness on the full boundary-compatible atlas

Chart null sets are transported through measurable supersets, so the predicates
being transported need not be Borel measurable. Interior weak uniqueness can
therefore be used with the actual almost-everywhere representatives of the raw
carrier. The full chart sources retain the physical boundary.

These results concern raw representatives of the same pointwise scalar function.
Identification modulo scalar almost-everywhere equality and closedness of the
completed weak graph remain separate obligations.
-/

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace SteklovLean.BoundaryWeakUniqueness

open ClosableManifold GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas
open LeviCompatibleWeakW22 ImmersionCoordinates WeakCotangentGluing
open WeakCorrectedHessianGluing
open IntrinsicHessianTrace InvariantWeakLaplacian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Arbitrary chart null sets pull back to null sets for every weighted
Riemannian measure. No measurability of the original null set is required. -/
theorem weighted_preimage_null (c : M) (w : M → ℝ≥0∞) {N : Set E}
    (hN : μ N = 0) :
    (Pointwise.riemannianMeasure I μ b).withDensity w
      ((extChartAt I c).source ∩ extChartAt I c ⁻¹' N) = 0 := by
  classical
  let f : M → E := (extChartAt I c).source.piecewise (extChartAt I c) (fun _ ↦ 0)
  have hs : MeasurableSet (extChartAt I c).source := by
    simpa only [extChartAt_source] using (chartAt H c).open_source.measurableSet
  have hf : Measurable f :=
    (continuousOn_extChartAt c).measurable_piecewise continuousOn_const hs
  have heq {p : M} (hp : p ∈ (extChartAt I c).source) : f p = extChartAt I c p :=
    Set.piecewise_eq_of_mem _ _ _ hp
  have hnull : (Pointwise.riemannianMeasure I μ b).withDensity w
      ((extChartAt I c).source ∩ f ⁻¹' toMeasurable μ N) = 0 := by
    apply withDensity_eq_zero_of_image_null I μ b c w
    · exact hs.inter (hf (measurableSet_toMeasurable μ N))
    · simpa only [extChartAt_source] using
        (inter_subset_left : (extChartAt I c).source ∩ f ⁻¹' toMeasurable μ N ⊆ _)
    · have hN' : μ (toMeasurable μ N) = 0 := by rwa [measure_toMeasurable]
      apply measure_mono_null _ hN'
      rintro _ ⟨p, ⟨hp, hpf⟩, rfl⟩
      simpa only [mem_preimage, heq hp] using hpf
  apply measure_mono_null _ hnull
  rintro p ⟨hp, hpN⟩
  refine ⟨hp, ?_⟩
  change f p ∈ toMeasurable μ N
  rw [heq hp]
  exact subset_toMeasurable μ N hpN

/-- A chart a.e. predicate transfers without a measurability premise on the
predicate, including predicates comparing dependent tensor fields. -/
theorem ae_weighted_source_of_ae_chart (c : M) (w : M → ℝ≥0∞) {P : M → Prop}
    (h : ∀ᵐ z ∂μ, z ∈ (extChartAt I c).target → P ((extChartAt I c).symm z)) :
    ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
      (extChartAt I c).source, P p := by
  have hs : MeasurableSet (extChartAt I c).source := by
    simpa only [extChartAt_source] using (chartAt H c).open_source.measurableSet
  rw [ae_iff, Measure.restrict_apply' hs]
  apply measure_mono_null _ (weighted_preimage_null I μ b c w (ae_iff.mp h))
  rintro p ⟨hp, hps⟩
  refine ⟨hps, ?_⟩
  change ¬(extChartAt I c p ∈ (extChartAt I c).target →
    P ((extChartAt I c).symm (extChartAt I c p)))
  intro hz
  exact hp (by simpa only [(extChartAt I c).left_inv hps] using
    (hz ((extChartAt I c).map_source hps)))

/-- Weak predicates on the open interior chart hold on the full source a.e.,
because the omitted physical boundary is volume-null for every weight. -/
theorem ae_weighted_source_of_ae_interior_chart (c : M) (w : M → ℝ≥0∞)
    {P : M → Prop}
    (h : ∀ᵐ z ∂μ, z ∈ chartU I c → P ((extChartAt I c).symm z)) :
    ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
      (extChartAt I c).source, P p := by
  have hlocal : ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
      (extChartAt I c).source, I.IsInteriorPoint p → P p := by
    apply ae_weighted_source_of_ae_chart I μ b c w
    filter_upwards [h] with z hz hzt hi
    apply hz
    have hin := (mem_chartU_iff_isInteriorPoint I c _
      ((extChartAt I c).map_target hzt)).mpr hi
    simpa only [(extChartAt I c).right_inv hzt] using hin
  filter_upwards [hlocal, ae_restrict_of_ae (ae_isInteriorPoint I μ b w)] with p hp hi
  exact hp hi

variable (C : CountableChartCover (M := M) I)

/-- Full chart readings determine an a.e. predicate globally. -/
theorem ae_weighted_of_full_readings (w : M → ℝ≥0∞) {P : M → Prop}
    (h : ∀ n, ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
      ((C.fullAtlas I).patch n), P p) :
    ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).withDensity w, P p := by
  have hall : ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).withDensity w,
      ∀ n, p ∈ (C.fullAtlas I).patch n → P p :=
    ae_all_iff.mpr (fun n ↦
      (ae_restrict_iff' ((C.fullAtlas I).patch_measurable n)).mp (h n))
  filter_upwards [hall] with p hp
  obtain ⟨n, hn⟩ := (C.fullAtlas I).cover p
  exact hp n hn

variable [T2Space M]
  {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
  {u v : WeakW22Raw I (C.fullAtlas I)}

/-- Interior distributional uniqueness determines every raw derivative on the
full weighted patches, for any density. Scalar equality here is pointwise. -/
theorem rawDerivatives_eq_ae_of_fn_eq
    (hu : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) u)
    (hv : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) v)
    (hfn : u.fn = v.fn) (w : M → ℝ≥0∞) (n : ℕ) (i j : Fin 2) :
    ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
      ((C.fullAtlas I).patch n),
      u.gradientCoeff n i p = v.gradientCoeff n i p ∧
      u.rawSecondCoeff n i j p = v.rawSecondCoeff n i j p := by
  apply ae_weighted_source_of_ae_interior_chart I μ b (C.centres n) w
  obtain ⟨hg, hh⟩ := hu.rawDerivatives_eq_ae_of_fn_eq I μ b hv hfn n i j
  rw [C.testDomain_fullAtlas I n] at hg hh
  filter_upwards [hg, hh] with z hgz hhz hz
  exact ⟨hgz hz, hhz hz⟩

/-- The scalar function determines the intrinsic weak gradient almost
everywhere for the gradient slot's actual weighted measure. -/
theorem gradient_eq_ae_of_fn_eq
    (hu : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) u)
    (hv : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) v)
    (hfn : u.fn = v.fn) :
    ∀ᵐ p ∂MS.mu1 I μ b rho δ, u.gradient p = v.gradient p := by
  apply ae_weighted_of_full_readings I μ b C (Pointwise.wt rho (2 * δ + 2))
  intro n
  have hcoeff : ∀ᵐ p ∂(MS.mu1 I μ b rho δ).restrict ((C.fullAtlas I).patch n),
      ∀ i, u.gradientCoeff n i p = v.gradientCoeff n i p := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [rawDerivatives_eq_ae_of_fn_eq I μ b C hu hv hfn
      (Pointwise.wt rho (2 * δ + 2)) n i 0] with p hp
    exact hp.1
  filter_upwards [hu.gradient_chart_reading n, hv.gradient_chart_reading n, hcoeff]
    with p hup hvp hp
  rw [hup, hvp]
  simp only [localCotangentField, hp]

/-- With the actual Levi connection equation imposed, the scalar function
determines the stored Hessian almost everywhere in its weighted norm slot. -/
theorem hessian_eq_ae_of_fn_eq (F : C2Immersion (M := M) I)
    (hu : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) u)
    (hv : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) v)
    (huLevi : HasLeviHessian I b F (MS.mu2 I μ b rho δ) (C.fullAtlas I) u)
    (hvLevi : HasLeviHessian I b F (MS.mu2 I μ b rho δ) (C.fullAtlas I) v)
    (hfn : u.fn = v.fn) :
    ∀ᵐ p ∂MS.mu2 I μ b rho δ, u.hessian p = v.hessian p := by
  apply ae_weighted_of_full_readings I μ b C (Pointwise.wt rho (2 * δ + 4))
  intro n
  have hcoeff : ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict ((C.fullAtlas I).patch n),
      ∀ i j, u.gradientCoeff n i p = v.gradientCoeff n i p ∧
        u.rawSecondCoeff n i j p = v.rawSecondCoeff n i j p := by
    exact ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦
      rawDerivatives_eq_ae_of_fn_eq I μ b C hu hv hfn
        (Pointwise.wt rho (2 * δ + 4)) n i j))
  filter_upwards [huLevi n, hvLevi n, hcoeff] with p hup hvp hp
  rw [hup, hvp]
  have hg : ∀ i, u.gradientCoeff n i p = v.gradientCoeff n i p :=
    fun i ↦ (hp i 0).1
  have hh : ∀ i j, u.rawSecondCoeff n i j p = v.rawSecondCoeff n i j p :=
    fun i j ↦ (hp i j).2
  simp only [localCorrectedHessian, hg, hh]

/-- The bounded tensor trace on the repaired raw carrier is independent of
the gradient/Hessian representatives chosen for the same scalar function. -/
theorem compatibleTraceToW02_eq_of_fn_eq (F : C2Immersion (M := M) I)
    (u v : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)
    (hfn : (InvariantWeakW22T.raw I μ b u.val).fn =
      (InvariantWeakW22T.raw I μ b v.val).fn) :
    compatibleTraceToW02 I b F (C.fullAtlas I) μ rho δ hE u =
      compatibleTraceToW02 I b F (C.fullAtlas I) μ rho δ hE v := by
  have hh := hessian_eq_ae_of_fn_eq I μ b C F
    (InvariantWeakW22T.data I μ b u.val) (InvariantWeakW22T.data I μ b v.val)
    u.property v.property hfn
  have ht : weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u.val)
      =ᵐ[MS.mu2 I μ b rho δ]
        weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b v.val) := by
    filter_upwards [hh] with p hp
    simp only [weakIntrinsicHessianTrace, hp]
  rw [MS.mu2_eq_mu0_shift_two I μ b rho δ] at ht
  let hu := invariantWeakTrace_memLp_two I μ b rho δ hE (C.fullAtlas I) u.val
  let hv := invariantWeakTrace_memLp_two I μ b rho δ hE (C.fullAtlas I) v.val
  rw [MS.mu2_eq_mu0_shift_two I μ b rho δ] at hu hv
  change hu.toLp _ = hv.toLp _
  exact MemLp.toLp_congr hu hv ht

/-- info: 'SteklovLean.BoundaryWeakUniqueness.weighted_preimage_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_preimage_null

/-- info: 'SteklovLean.BoundaryWeakUniqueness.ae_weighted_source_of_ae_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_weighted_source_of_ae_chart

/-- info: 'SteklovLean.BoundaryWeakUniqueness.ae_weighted_source_of_ae_interior_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_weighted_source_of_ae_interior_chart

/-- info: 'SteklovLean.BoundaryWeakUniqueness.ae_weighted_of_full_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_weighted_of_full_readings

/-- info: 'SteklovLean.BoundaryWeakUniqueness.rawDerivatives_eq_ae_of_fn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawDerivatives_eq_ae_of_fn_eq

/-- info: 'SteklovLean.BoundaryWeakUniqueness.gradient_eq_ae_of_fn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradient_eq_ae_of_fn_eq

/-- info: 'SteklovLean.BoundaryWeakUniqueness.hessian_eq_ae_of_fn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hessian_eq_ae_of_fn_eq

/-- info: 'SteklovLean.BoundaryWeakUniqueness.compatibleTraceToW02_eq_of_fn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatibleTraceToW02_eq_of_fn_eq

end SteklovLean.BoundaryWeakUniqueness
