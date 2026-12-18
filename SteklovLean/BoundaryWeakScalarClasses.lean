module

public import SteklovLean.BoundaryWeakUniqueness
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic

@[expose] public section

/-!
# Weak representatives depend on the scalar weighted L² class

The actual Riemannian chart density and a measurable positive scalar weight
preserve null sets in both directions. This permits weak derivative uniqueness
to start from scalar almost-everywhere equality, without choosing Borel scalar
representatives. All charts keep their physical boundary.
-/

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace SteklovLean.BoundaryWeakScalarClasses

open ClosableManifold GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas
open BoundaryWeakUniqueness WeakCotangentRiemannian WeakCotangentGluing
open LeviCompatibleWeakW22 ImmersionCoordinates WeakCorrectedHessianGluing
open IntrinsicHessianTrace InvariantWeakLaplacian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- An arbitrary Riemannian a.e. predicate pulls back to raw Haar a.e. on a
full chart target. Positivity is derived from the actual metric density. -/
theorem ae_chart_of_ae_riemannian (c : M) {P : M → Prop}
    (h : ∀ᵐ p ∂Pointwise.riemannianMeasure I μ b, P p) :
    ∀ᵐ z ∂μ, z ∈ (extChartAt I c).target → P ((extChartAt I c).symm z) := by
  have hT : MeasurableSet (extChartAt I c).target := measurableSet_extChartAt_target c
  have hself : ((extChartAt I c).symm.trans (extChartAt I c)).target =
      (extChartAt I c).target := by
    rw [ext_coord_change_target_eq]
    exact inter_eq_left.mpr (fun _ hz ↦ (extChartAt I c).map_target hz)
  have hm := riemannianMeasure_restrict_overlap_eq_map I μ b c c
  rw [inter_self, hself] at hm
  have hloc : ∀ᵐ p ∂(SteklovLean.riemannianMeasure I μ b).restrict
      (chartAt H c).source, P p := ae_restrict_of_ae h
  rw [hm] at hloc
  have hf : AEMeasurable (extChartAt I c).symm
      ((μ.withDensity (riemannianChartDensity I b c)).restrict (extChartAt I c).target) := by
    apply (measurable_chartPull (I := I) c).aemeasurable.congr
    filter_upwards [ae_restrict_mem hT] with z hz
    exact chartPull_eqOn c hz
  have hmodel := ae_of_ae_map hf hloc
  have hac : μ.restrict (extChartAt I c).target ≪
      (μ.withDensity (riemannianChartDensity I b c)).restrict (extChartAt I c).target := by
    rw [restrict_withDensity hT]
    apply withDensity_absolutelyContinuous'
      (measurable_riemannianChartDensity I b c).aemeasurable
    filter_upwards [ae_restrict_mem hT] with z hz
    exact (riemannianChartDensity_pos I b c hz).ne'
  exact (ae_restrict_iff' hT).mp (hac.ae_le hmodel)

/-- A measurable everywhere-positive weight preserves the same null sets as
Riemannian volume, so its a.e. predicates also pull back to the raw model measure.
Continuity or compact bounds of the weight are unnecessary for this step. -/
theorem ae_chart_of_ae_weighted (c : M) {rho : M → ℝ}
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) (s : ℝ) {P : M → Prop}
    (h : ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho s), P p) :
    ∀ᵐ z ∂μ, z ∈ (extChartAt I c).target → P ((extChartAt I c).symm z) := by
  apply ae_chart_of_ae_riemannian I μ b c
  apply (withDensity_absolutelyContinuous' (Pointwise.measurable_wt hrho s).aemeasurable
    (Eventually.of_forall fun p ↦ (Pointwise.wt_pos (hpos p) s).ne')).ae_le h

/-- Scalar representatives equal in the weighted value slot have equal chart
representations Haar-a.e., including the common zero extension off chartU. -/
theorem chartRep_eq_ae_of_weighted_eq (c : M) {rho : M → ℝ}
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) (s : ℝ) {f g : M → ℝ}
    (h : f =ᵐ[(Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho s)] g) :
    chartRep I c f =ᵐ[μ] chartRep I c g := by
  have hc := ae_chart_of_ae_weighted I μ b c hrho hpos s h
  filter_upwards [hc] with z hz
  by_cases hzU : z ∈ chartU I c
  · rw [chartRep_eq_of_mem I c f hzU, chartRep_eq_of_mem I c g hzU]
    exact hz (chartU_subset_target I c hzU)
  · simp only [chartRep, indicator_of_notMem hzU]

variable [T2Space M] (C : CountableChartCover (M := M) I)
  {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
  {u v : WeakW22Raw I (C.fullAtlas I)}

/-- Raw weak derivatives depend only on the scalar weighted L² class.
All coefficient conclusions use full atlas patches and arbitrary output weights. -/
theorem rawDerivatives_eq_ae_of_fn_ae_eq
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (hu : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) u)
    (hv : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) v)
    (hfn : u.fn =ᵐ[MS.mu0 I μ b rho δ] v.fn)
    (w : M → ℝ≥0∞) (n : ℕ) (i j : Fin 2) :
    ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
      ((C.fullAtlas I).patch n),
      u.gradientCoeff n i p = v.gradientCoeff n i p ∧
      u.rawSecondCoeff n i j p = v.rawSecondCoeff n i j p := by
  have hc := chartRep_eq_ae_of_weighted_eq I μ b (C.centres n) hrho hpos (2 * δ) hfn
  have Hu := hu.weak_reading n i j
  have Hv := hv.weak_reading n i j
  have Hu' : WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (C.centres n) v.fn)
      (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I (C.fullAtlas I) n) := by
    refine ⟨⟨Hu.1.1.congr_ae_on (hc.mono fun _ hx _ ↦ hx)
      (Eventually.of_forall fun _ _ ↦ rfl), Hu.1.2⟩, ?_⟩
    intro K hK hKU
    obtain ⟨hf, hg, hh⟩ := Hu.2 K hK hKU
    exact ⟨hf.ae_eq (ae_restrict_of_ae hc), hg, hh⟩
  obtain ⟨hg, hh⟩ := Hu'.unique_on (WeakW22Atlas.isOpen_testDomain I (C.fullAtlas I) n) Hv
  rw [C.testDomain_fullAtlas I n] at hg hh
  apply ae_weighted_source_of_ae_interior_chart I μ b (C.centres n) w
  filter_upwards [hg, hh] with z hgz hhz hz
  exact ⟨hgz hz, hhz hz⟩

/-- Scalar a.e. equality determines the intrinsic weak gradient in its
weighted norm slot. -/
theorem gradient_eq_ae_of_fn_ae_eq
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (hu : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) u)
    (hv : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) v)
    (hfn : u.fn =ᵐ[MS.mu0 I μ b rho δ] v.fn) :
    ∀ᵐ p ∂MS.mu1 I μ b rho δ, u.gradient p = v.gradient p := by
  apply ae_weighted_of_full_readings I μ b C (Pointwise.wt rho (2 * δ + 2))
  intro n
  have hcoeff : ∀ᵐ p ∂(MS.mu1 I μ b rho δ).restrict ((C.fullAtlas I).patch n),
      ∀ i, u.gradientCoeff n i p = v.gradientCoeff n i p := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [rawDerivatives_eq_ae_of_fn_ae_eq I μ b C hrho hpos hu hv hfn
      (Pointwise.wt rho (2 * δ + 2)) n i 0] with p hp
    exact hp.1
  filter_upwards [hu.gradient_chart_reading n, hv.gradient_chart_reading n, hcoeff]
    with p hup hvp hp
  rw [hup, hvp]
  simp only [localCotangentField, hp]

/-- The actual Levi Hessian also depends only on the scalar weighted L²
class, rather than on its chosen pointwise representative. -/
theorem hessian_eq_ae_of_fn_ae_eq (F : C2Immersion (M := M) I)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (hu : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) u)
    (hv : InvariantWeakW22Data I μ b rho δ hE (C.fullAtlas I) v)
    (huLevi : HasLeviHessian I b F (MS.mu2 I μ b rho δ) (C.fullAtlas I) u)
    (hvLevi : HasLeviHessian I b F (MS.mu2 I μ b rho δ) (C.fullAtlas I) v)
    (hfn : u.fn =ᵐ[MS.mu0 I μ b rho δ] v.fn) :
    ∀ᵐ p ∂MS.mu2 I μ b rho δ, u.hessian p = v.hessian p := by
  apply ae_weighted_of_full_readings I μ b C (Pointwise.wt rho (2 * δ + 4))
  intro n
  have hcoeff : ∀ᵐ p ∂(MS.mu2 I μ b rho δ).restrict ((C.fullAtlas I).patch n),
      ∀ i j, u.gradientCoeff n i p = v.gradientCoeff n i p ∧
        u.rawSecondCoeff n i j p = v.rawSecondCoeff n i j p := by
    exact ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦
      rawDerivatives_eq_ae_of_fn_ae_eq I μ b C hrho hpos hu hv hfn
        (Pointwise.wt rho (2 * δ + 4)) n i j))
  filter_upwards [huLevi n, hvLevi n, hcoeff] with p hup hvp hp
  rw [hup, hvp]
  have hg : ∀ i, u.gradientCoeff n i p = v.gradientCoeff n i p :=
    fun i ↦ (hp i 0).1
  have hh : ∀ i j, u.rawSecondCoeff n i j p = v.rawSecondCoeff n i j p :=
    fun i j ↦ (hp i j).2
  simp only [localCorrectedHessian, hg, hh]

/-- The existing bounded trace factors through the scalar a.e. classes of
the compatible raw carrier. This does not assert closedness of the weak graph. -/
theorem compatibleTraceToW02_eq_of_fn_ae_eq (F : C2Immersion (M := M) I)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (u v : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)
    (hfn : (InvariantWeakW22T.raw I μ b u.val).fn =ᵐ[MS.mu0 I μ b rho δ]
      (InvariantWeakW22T.raw I μ b v.val).fn) :
    compatibleTraceToW02 I b F (C.fullAtlas I) μ rho δ hE u =
      compatibleTraceToW02 I b F (C.fullAtlas I) μ rho δ hE v := by
  have hh := hessian_eq_ae_of_fn_ae_eq I μ b C F hrho hpos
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

/-- On the repaired carrier, vanishing graph seminorm means exactly
vanishing of the scalar weighted L² class. The derivative slots follow from
weak uniqueness, rather than being additional quotient conditions. -/
theorem compatible_norm_eq_zero_iff_fn_ae_zero (F : C2Immersion (M := M) I)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    ‖u‖ = 0 ↔ (InvariantWeakW22T.raw I μ b u.val).fn =ᵐ[MS.mu0 I μ b rho δ] 0 := by
  change ‖u.val‖ = 0 ↔ _
  rw [norm_eq_zero_iff_invariant_slots_ae]
  constructor
  · exact fun h ↦ h.1
  intro hf
  refine ⟨hf, ?_, ?_⟩
  · have hg := gradient_eq_ae_of_fn_ae_eq I μ b C hrho hpos
      (InvariantWeakW22T.data I μ b u.val) (InvariantWeakW22T.data I μ b 0) hf
    filter_upwards [hg] with p hp
    have hp' : (InvariantWeakW22T.raw I μ b u.val).gradient p = 0 := hp
    change ‖(InvariantWeakW22T.raw I μ b u.val).gradient p‖ = 0
    rw [hp']
    exact norm_zero (E := TangentSpace I p →L[ℝ] ℝ)
  · have hh := hessian_eq_ae_of_fn_ae_eq I μ b C F hrho hpos
      (InvariantWeakW22T.data I μ b u.val) (InvariantWeakW22T.data I μ b 0)
      u.property (HasLeviHessian.zero I b F _ _) hf
    filter_upwards [hh] with p hp
    have hp' : (InvariantWeakW22T.raw I μ b u.val).hessian p = 0 := hp
    simp [invariantHessianNorm,
      WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm, hp']

/-- The metric identifies precisely the representatives of the same scalar
weighted L² class. No completion or density assertion is used. -/
theorem compatible_dist_eq_zero_iff_fn_ae_eq (F : C2Immersion (M := M) I)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (u v : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    dist u v = 0 ↔ (InvariantWeakW22T.raw I μ b u.val).fn =ᵐ[MS.mu0 I μ b rho δ]
      (InvariantWeakW22T.raw I μ b v.val).fn := by
  rw [dist_eq_norm, compatible_norm_eq_zero_iff_fn_ae_zero I μ b C F hrho hpos]
  change (∀ᵐ p ∂MS.mu0 I μ b rho δ,
    (InvariantWeakW22T.raw I μ b u.val).fn p - (InvariantWeakW22T.raw I μ b v.val).fn p = 0) ↔ _
  simp only [sub_eq_zero, EventuallyEq]

/-- The Hausdorff quotient of the repaired raw graph identifies exactly the
scalar a.e. classes. This quotient has not yet been shown complete. -/
theorem compatible_separation_eq_iff_fn_ae_eq (F : C2Immersion (M := M) I)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (u v : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    SeparationQuotient.mk u = SeparationQuotient.mk v ↔
      (InvariantWeakW22T.raw I μ b u.val).fn =ᵐ[MS.mu0 I μ b rho δ]
        (InvariantWeakW22T.raw I μ b v.val).fn := by
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
  exact compatible_dist_eq_zero_iff_fn_ae_eq I μ b C F hrho hpos u v

/-- The scalar component of a compatible raw weak representative as a
weighted L² class. The graph seminorm bounds this linear map. -/
def compatibleValueToW02Linear (F : C2Immersion (M := M) I) :
    CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE →ₗ[ℝ] W02 I μ b rho δ where
  toFun u := (InvariantWeakW22T.data I μ b u.val).value_mem.toLp _
  map_add' u v := by
    exact MemLp.toLp_add (InvariantWeakW22T.data I μ b u.val).value_mem
      (InvariantWeakW22T.data I μ b v.val).value_mem
  map_smul' c u := by
    exact MemLp.toLp_const_smul c (InvariantWeakW22T.data I μ b u.val).value_mem

theorem norm_compatibleValueToW02Linear_le (F : C2Immersion (M := M) I)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    ‖compatibleValueToW02Linear I μ b C F u‖ ≤ ‖u‖ := by
  change ‖(InvariantWeakW22T.data I μ b u.val).value_mem.toLp _‖ ≤ ‖u.val‖
  rw [Lp.norm_toLp, norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  exact le_add_of_nonneg_right (weakLpTerm_nonneg _ _) |>.trans
    (le_add_of_nonneg_right (weakLpTerm_nonneg _ _))

/-- The scalar inclusion of the raw weak graph is bounded with constant one. -/
def compatibleValueToW02 (F : C2Immersion (M := M) I) :
    CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE →L[ℝ] W02 I μ b rho δ :=
  (compatibleValueToW02Linear I μ b C F).mkContinuous 1
    (fun u ↦ by simpa only [one_mul] using norm_compatibleValueToW02Linear_le I μ b C F u)

/-- The exact kernel relation of the scalar projection agrees with that of
the graph seminorm, using the proved weak uniqueness. -/
theorem compatibleValueToW02_eq_iff_dist_eq_zero (F : C2Immersion (M := M) I)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (u v : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    compatibleValueToW02 I μ b C F u = compatibleValueToW02 I μ b C F v ↔ dist u v = 0 := by
  rw [compatible_dist_eq_zero_iff_fn_ae_eq I μ b C F hrho hpos]
  exact MemLp.toLp_eq_toLp_iff (InvariantWeakW22T.data I μ b u.val).value_mem
    (InvariantWeakW22T.data I μ b v.val).value_mem

/-- A continuous linear realization of the separated raw weak space in the
actual scalar weighted L² space. Completeness of its graph is not presumed. -/
def compatibleSeparatedValueToW02 (F : C2Immersion (M := M) I) :
    SeparationQuotient (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) →L[ℝ]
      W02 I μ b rho δ :=
  SeparationQuotient.liftCLM (compatibleValueToW02 I μ b C F)
    (fun _ _ h ↦ (h.map (compatibleValueToW02 I μ b C F).continuous).eq)

/-- The separated compatible weak graph is faithfully represented by scalar
weighted L² classes. This is injectivity on the raw Hausdorff quotient, not
injectivity of an independently completed space. -/
theorem compatibleSeparatedValueToW02_injective (F : C2Immersion (M := M) I)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) :
    Function.Injective (compatibleSeparatedValueToW02 I μ b C F (rho := rho) (δ := δ) (hE := hE)) := by
  intro x y hxy
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨v, rfl⟩ := SeparationQuotient.surjective_mk y
  apply SeparationQuotient.mk_eq_mk.mpr
  rw [Metric.inseparable_iff]
  exact (compatibleValueToW02_eq_iff_dist_eq_zero I μ b C F hrho hpos u v).mp hxy

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.ae_chart_of_ae_riemannian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_chart_of_ae_riemannian

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.ae_chart_of_ae_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_chart_of_ae_weighted

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.chartRep_eq_ae_of_weighted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartRep_eq_ae_of_weighted_eq

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.rawDerivatives_eq_ae_of_fn_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawDerivatives_eq_ae_of_fn_ae_eq

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.gradient_eq_ae_of_fn_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradient_eq_ae_of_fn_ae_eq

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.hessian_eq_ae_of_fn_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hessian_eq_ae_of_fn_ae_eq

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.compatibleTraceToW02_eq_of_fn_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatibleTraceToW02_eq_of_fn_ae_eq

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.compatible_norm_eq_zero_iff_fn_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatible_norm_eq_zero_iff_fn_ae_zero

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.compatible_dist_eq_zero_iff_fn_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatible_dist_eq_zero_iff_fn_ae_eq

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.compatible_separation_eq_iff_fn_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatible_separation_eq_iff_fn_ae_eq

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.compatibleValueToW02Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatibleValueToW02Linear

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.norm_compatibleValueToW02Linear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_compatibleValueToW02Linear_le

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.compatibleValueToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatibleValueToW02

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.compatibleValueToW02_eq_iff_dist_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatibleValueToW02_eq_iff_dist_eq_zero

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.compatibleSeparatedValueToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatibleSeparatedValueToW02

/-- info: 'SteklovLean.BoundaryWeakScalarClasses.compatibleSeparatedValueToW02_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatibleSeparatedValueToW02_injective

end SteklovLean.BoundaryWeakScalarClasses
