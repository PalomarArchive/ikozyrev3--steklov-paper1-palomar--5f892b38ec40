module

public import SteklovLean.InducedLeviCoefficientBounds
public import SteklovLean.WeakDerivativeLimits

@[expose] public section

/-!
# Quantitative compact chart transport for actual weighted L² classes

The inverse chart pushes the exact weighted chart measure to the weighted
Riemannian measure of the corresponding compact piece. This permits transport
of a.e. measurable representatives, without requiring raw functions to be Borel.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.CompactChartL2Transport

open ChartTransport GenuineWeakW22 InvariantWeakW22
open InvariantWeakCoefficientBounds InducedLeviCoefficientBounds

/-- Multiplying the source measure by the pulled-back density commutes with
pushforward along a measurable function. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {f : α → β} (hf : Measurable f)
    {w : β → ℝ≥0∞} (hw : Measurable w) :
    Measure.map f (ν.withDensity (w ∘ f)) = (Measure.map f ν).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hw hf]
  rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The compact inverse-chart image carries exactly the pushed-forward
Riemannian-density measure, including compact pieces touching the boundary. -/
theorem map_chartPull_compact_eq_riemannian (c : M)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target) :
    Measure.map (chartPull I c)
      ((μ.withDensity (riemannianChartDensity I b c)).restrict K) =
      (Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K) := by
  let S := (extChartAt I c).symm '' K
  have hS : IsCompact S := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  have hSsource : S ⊆ (chartAt H c).source := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hz)
  have hpre : chartPull I c ⁻¹' S ∩ (extChartAt I c).target = K := by
    rw [chartPull_preimage_eq_image c hSsource]
    exact (extChartAt I c).image_symm_image_of_subset_target hKT
  symm
  change (SteklovLean.riemannianMeasure I μ b).restrict S = _
  rw [← Measure.restrict_restrict_of_subset hSsource,
    riemannianMeasure_restrict I μ b c, ← chartPullback_eq,
    Measure.restrict_restrict_of_subset hSsource, chartPullback,
    Measure.restrict_map (measurable_chartPull c) hS.measurableSet,
    Measure.restrict_restrict ((measurable_chartPull c) hS.measurableSet), hpre]

/-- The weighted compact chart measure has the exact desired pushforward;
only measurability of the weight is needed for the identity. -/
theorem map_chartPull_compactWeighted_eq (c : M) {rho : M → ℝ}
    (hrho : Measurable rho) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target) :
    Measure.map (chartPull I c) ((chartWeightedMeasure I μ b c rho t).restrict K) =
      ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict
        ((extChartAt I c).symm '' K) := by
  have hS := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  have hm := map_chartPull_compact_eq_riemannian I μ b c hK hKT
  have hw := Pointwise.measurable_wt hrho t
  rw [restrict_withDensity hS.measurableSet, ← hm,
    ← map_withDensity_comp _ (measurable_chartPull c) hw]
  congr 1
  rw [chartWeightedMeasure, restrict_withDensity hK.measurableSet,
    restrict_withDensity hK.measurableSet, ← withDensity_mul _
      (measurable_riemannianChartDensity I b c) (hw.comp (measurable_chartPull c))]
  rfl

/-- The exact compact weighted chart pull is measure preserving. -/
theorem chartPull_measurePreserving_compactWeighted (c : M) {rho : M → ℝ}
    (hrho : Measurable rho) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target) :
    MeasurePreserving (chartPull I c) ((chartWeightedMeasure I μ b c rho t).restrict K)
      (((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict
        ((extChartAt I c).symm '' K)) :=
  ⟨measurable_chartPull c, map_chartPull_compactWeighted_eq I μ b c hrho t hK hKT⟩

omit [T2Space M] in
/-- Haar measure on a compact chart piece is dominated by a finite multiple
of its exact weighted chart measure. -/
theorem exists_haar_restrict_le_smul_chartWeighted (c : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ μ.restrict K ≤
      C • (chartWeightedMeasure I μ b c rho t).restrict K := by
  obtain ⟨c₀, hc₀, hbound⟩ := smul_restrict_le_chartWeightedMeasure I μ b c hrho hpos t hK hKT
  have hc : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₀).ne'
  have hscaled : (ENNReal.ofReal c₀)⁻¹ • (ENNReal.ofReal c₀ • μ.restrict K) ≤
      (ENNReal.ofReal c₀)⁻¹ • (chartWeightedMeasure I μ b c rho t).restrict K := by
    gcongr
  rw [smul_smul, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_smul] at hscaled
  exact ⟨_, by simp [hc], hscaled⟩

/-- The canonical bounded chart reader from a weighted L² class on the
compact manifold piece to an unweighted Haar-L² class in the chart. -/
def chartLpToHaarL2 (c : M) (rho : M → ℝ)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target) :
    Lp ℝ 2 (((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict
      ((extChartAt I c).symm '' K)) →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (Lp.LpToLpOfMeasureLeSMul
    (exists_haar_restrict_le_smul_chartWeighted I μ b c hrho hpos t hK hKT).choose_spec.1
    (exists_haar_restrict_le_smul_chartWeighted I μ b c hrho hpos t hK hKT).choose_spec.2).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (chartPull I c)
      (chartPull_measurePreserving_compactWeighted I μ b c hrho.measurable t hK hKT)).toContinuousLinearMap

/-- The bounded reader represents actual composition with the chart inverse
Haar-a.e. on K; no global measurability of that inverse is asserted. -/
theorem chartLpToHaarL2_coe_ae (c : M) (rho : M → ℝ)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (f : Lp ℝ 2 (((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict
      ((extChartAt I c).symm '' K))) :
    (chartLpToHaarL2 I μ b c rho hrho hpos t hK hKT f : E → ℝ) =ᵐ[μ.restrict K]
      fun z ↦ f ((extChartAt I c).symm z) := by
  let hdom := exists_haar_restrict_le_smul_chartWeighted I μ b c hrho hpos t hK hKT
  let hpull := chartPull_measurePreserving_compactWeighted I μ b c hrho.measurable t hK hKT
  have hfirst := Lp.coeFn_LpToLpOfMeasureLeSMul hdom.choose_spec.1 hdom.choose_spec.2
    (Lp.compMeasurePreserving (chartPull I c) hpull f)
  have hsecond := (Measure.absolutelyContinuous_of_le_smul hdom.choose_spec.2).ae_eq
    (Lp.coeFn_compMeasurePreserving f hpull)
  apply hfirst.trans
  filter_upwards [hsecond, ae_restrict_mem hK.measurableSet] with z hz hzK
  exact hz.trans (congrArg f (chartPull_eqOn c (hKT hzK)))

/-- Almost-everywhere equality on the compact weighted manifold piece
pulls back to Haar-a.e. equality on K for arbitrary raw representatives. -/
theorem comp_symm_ae_eq_of_compactWeighted_ae_eq (c : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    {f g : M → ℝ}
    (hfg : f =ᵐ[(((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict
      ((extChartAt I c).symm '' K))] g) :
    (fun z ↦ f ((extChartAt I c).symm z)) =ᵐ[μ.restrict K]
      fun z ↦ g ((extChartAt I c).symm z) := by
  let hpull := chartPull_measurePreserving_compactWeighted I μ b c hrho.measurable t hK hKT
  have hmap : ∀ᵐ p ∂Measure.map (chartPull I c)
      ((chartWeightedMeasure I μ b c rho t).restrict K), f p = g p := by
    rw [hpull.map_eq]
    exact hfg
  have hcomp := ae_of_ae_map hpull.aemeasurable hmap
  obtain ⟨C, _, hdom⟩ := exists_haar_restrict_le_smul_chartWeighted I μ b c hrho hpos t hK hKT
  have hh := (Measure.absolutelyContinuous_of_le_smul hdom).ae_le hcomp
  filter_upwards [hh, ae_restrict_mem hK.measurableSet] with z hz hzK
  simpa only [chartPull_eqOn c (hKT hzK)] using hz

/-- Applying the bounded chart reader to a raw function's L² class returns
that raw function composed with the inverse chart, a.e. on K. -/
theorem chartLpToHaarL2_toLp_coe_ae (c : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    {f : M → ℝ} (hf : MemLp f 2
      (((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict
        ((extChartAt I c).symm '' K))) :
    (chartLpToHaarL2 I μ b c rho hrho hpos t hK hKT (hf.toLp f) : E → ℝ) =ᵐ[μ.restrict K]
      fun z ↦ f ((extChartAt I c).symm z) :=
  (chartLpToHaarL2_coe_ae I μ b c rho hrho hpos t hK hKT (hf.toLp f)).trans
    (comp_symm_ae_eq_of_compactWeighted_ae_eq I μ b c hrho hpos t hK hKT hf.coeFn_toLp)

/-- Compact chart transport supplies actual Haar-L² membership for raw
functions whose only measurability assumption is weighted MemLp on the piece. -/
theorem memLp_comp_symm_of_compactWeighted_memLp (c : M) {rho : M → ℝ}
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (t : ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    {f : M → ℝ} (hf : MemLp f 2
      (((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict
        ((extChartAt I c).symm '' K))) :
    MemLp (fun z ↦ f ((extChartAt I c).symm z)) 2 (μ.restrict K) :=
  (Lp.memLp (chartLpToHaarL2 I μ b c rho hrho hpos t hK hKT (hf.toLp f))).ae_eq
    (chartLpToHaarL2_toLp_coe_ae I μ b c hrho hpos t hK hKT hf)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Every atlas test domain lies in the honest open part of its chart. -/
theorem testDomain_subset_chartU (A : WeakW22Atlas (M := M) I) (n : ℕ) :
    WeakW22Atlas.testDomain I A n ⊆ ClosableManifold.chartU I (A.centres n) := by
  have hmodel : WeakW22Atlas.modelPatch I A n ⊆ (extChartAt I (A.centres n)).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (extChartAt I (A.centres n)).map_source (A.patch_subset_source n hp)
  intro z hz
  have hzT : z ∈ interior (extChartAt I (A.centres n)).target := interior_mono hmodel hz
  exact ⟨interior_subset hzT,
    OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ hzT⟩

/-- Pulling a subset of the test domain back into M stays in the exact
atlas patch where the weak representative is controlled. -/
theorem testPiece_subset_patch (A : WeakW22Atlas (M := M) I) (n : ℕ)
    {K : Set E} (hKU : K ⊆ WeakW22Atlas.testDomain I A n) :
    (extChartAt I (A.centres n)).symm '' K ⊆ A.patch n := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, hp, hzp⟩ := WeakW22Atlas.testDomain_subset_modelPatch I A n (hKU hz)
  rw [← hzp, (extChartAt I (A.centres n)).left_inv (A.patch_subset_source n hp)]
  exact hp

omit [T2Space M] in
public theorem testPiece_isCompact (A : WeakW22Atlas (M := M) I) (n : ℕ)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n) :
    IsCompact ((extChartAt I (A.centres n)).symm '' K) :=
  NormTransport.isCompact_chartPiece I (A.centres n) hK
    (hKU.trans (testDomain_subset_chartU I A n))

omit [T2Space M] in
public theorem testPiece_subset_target (A : WeakW22Atlas (M := M) I) (n : ℕ)
    {K : Set E} (hKU : K ⊆ WeakW22Atlas.testDomain I A n) :
    K ⊆ (extChartAt I (A.centres n)).target :=
  (hKU.trans (testDomain_subset_chartU I A n)).trans
    (ClosableManifold.chartU_subset_target I (A.centres n))

/-- The compact scalar-value slot, before pulling it into the chart. -/
def valueToCompactL2Linear
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (S : Set M) :
    InvariantWeakW22T I μ b rho δ hE A →ₗ[ℝ] Lp ℝ 2 ((MS.mu0 I μ b rho δ).restrict S) where
  toFun u := ((InvariantWeakW22T.data I μ b u).value_mem.restrict S).toLp _
  map_add' u v := by
    exact MemLp.toLp_add ((InvariantWeakW22T.data I μ b u).value_mem.restrict S)
      ((InvariantWeakW22T.data I μ b v).value_mem.restrict S)
  map_smul' c u := by
    exact MemLp.toLp_const_smul c ((InvariantWeakW22T.data I μ b u).value_mem.restrict S)

theorem norm_valueToCompactL2Linear_le
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (S : Set M) (u : InvariantWeakW22T I μ b rho δ hE A) :
    ‖valueToCompactL2Linear I μ b rho δ hE A S u‖ ≤ ‖u‖ := by
  change ‖((InvariantWeakW22T.data I μ b u).value_mem.restrict S).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  apply (ENNReal.toReal_mono (InvariantWeakW22T.data I μ b u).value_mem.eLpNorm_ne_top
    (eLpNorm_restrict_le _ _ _ _)).trans
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  exact (le_add_of_nonneg_right (weakLpTerm_nonneg _ _)).trans
    (le_add_of_nonneg_right (weakLpTerm_nonneg _ _))

/-- Restricting the scalar value is bounded with constant one in graph norm. -/
def valueToCompactL2
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (S : Set M) :
    InvariantWeakW22T I μ b rho δ hE A →L[ℝ] Lp ℝ 2 ((MS.mu0 I μ b rho δ).restrict S) :=
  (valueToCompactL2Linear I μ b rho δ hE A S).mkContinuous 1
    (fun u ↦ by simpa only [one_mul] using norm_valueToCompactL2Linear_le I μ b rho δ hE A S u)

/-- The scalar weak representative read in actual Haar-L² on a compact test piece. -/
def valueToHaarL2
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n) :
    InvariantWeakW22T I μ b rho δ hE A →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (chartLpToHaarL2 I μ b (A.centres n) rho hrho hpos (2 * δ) hK
    (testPiece_subset_target I A n hKU)).comp
    (valueToCompactL2 I μ b rho δ hE A ((extChartAt I (A.centres n)).symm '' K))

/-- The bounded first-coefficient reader now takes values in Haar-L². -/
def gradientCoeffToHaarL2
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i : Fin 2)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n) :
    InvariantWeakW22T I μ b rho δ hE A →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (chartLpToHaarL2 I μ b (A.centres n) rho hrho hpos (2 * δ + 2) hK
    (testPiece_subset_target I A n hKU)).comp
    (gradientCoeffToL2 I μ b rho δ hE A n i
      (testPiece_isCompact I A n hK hKU) (testPiece_subset_patch I A n hKU))

/-- The bounded compatible second-coefficient reader now takes values in Haar-L². -/
def rawSecondCoeffToHaarL2
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n) :
    LeviCompatibleWeakW22.CompatibleWeakW22 I b F A μ rho δ hE →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (chartLpToHaarL2 I μ b (A.centres n) rho hrho hpos (2 * δ + 4) hK
    (testPiece_subset_target I A n hKU)).comp
    (rawSecondCoeffToL2 I μ b F rho δ hE hrho hpos A n i j
      (testPiece_isCompact I A n hK hKU) (testPiece_subset_patch I A n hKU))

/-- The scalar reader agrees with the exact zero-extended chartRep used in
the weak derivative contract, on each compact test piece. -/
theorem valueToHaarL2_coe_ae
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    (valueToHaarL2 I μ b rho δ hE hrho hpos A n hK hKU u : E → ℝ) =ᵐ[μ.restrict K]
      ClosableManifold.chartRep I (A.centres n) (InvariantWeakW22T.raw I μ b u).fn := by
  have h := chartLpToHaarL2_toLp_coe_ae I μ b (A.centres n) hrho hpos (2 * δ)
    hK (testPiece_subset_target I A n hKU)
    ((InvariantWeakW22T.data I μ b u).value_mem.restrict ((extChartAt I (A.centres n)).symm '' K))
  change (valueToHaarL2 I μ b rho δ hE hrho hpos A n hK hKU u : E → ℝ) =ᵐ[μ.restrict K]
    (fun z ↦ (InvariantWeakW22T.raw I μ b u).fn ((extChartAt I (A.centres n)).symm z)) at h
  filter_upwards [h, ae_restrict_mem hK.measurableSet] with z hz hzK
  exact hz.trans (ClosableManifold.chartRep_eq_of_mem I (A.centres n) _
    (testDomain_subset_chartU I A n (hKU hzK))).symm

/-- The first reader agrees with the exact gradientCoeffChartReading. -/
theorem gradientCoeffToHaarL2_coe_ae
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i : Fin 2)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    (gradientCoeffToHaarL2 I μ b rho δ hE hrho hpos A n i hK hKU u : E → ℝ) =ᵐ[μ.restrict K]
      gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u) n i := by
  exact chartLpToHaarL2_toLp_coe_ae I μ b (A.centres n) hrho hpos (2 * δ + 2)
    hK (testPiece_subset_target I A n hKU)
    (gradientCoeff_memLp_on_compact I μ b (InvariantWeakW22T.data I μ b u) n i
      (testPiece_isCompact I A n hK hKU) (testPiece_subset_patch I A n hKU))

/-- The second reader agrees with the exact rawSecondChartReading. -/
theorem rawSecondCoeffToHaarL2_coe_ae
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n)
    (u : LeviCompatibleWeakW22.CompatibleWeakW22 I b F A μ rho δ hE) :
    (rawSecondCoeffToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK hKU u : E → ℝ) =ᵐ[μ.restrict K]
      rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j := by
  exact chartLpToHaarL2_toLp_coe_ae I μ b (A.centres n) hrho hpos (2 * δ + 4)
    hK (testPiece_subset_target I A n hKU)
    (rawSecondCoeff_memLp_on_compact I μ b F hrho hpos (InvariantWeakW22T.data I μ b u.1)
      u.2 n i j (testPiece_isCompact I A n hK hKU) (testPiece_subset_patch I A n hKU))

/-- All three weak slots in one common Haar-L² product, obtained by bounded
linear maps from the actual compatible invariant graph. -/
def chartReadingsToHaarL2
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n) :
    LeviCompatibleWeakW22.CompatibleWeakW22 I b F A μ rho δ hE →L[ℝ]
      (Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K)) :=
  ((valueToHaarL2 I μ b rho δ hE hrho hpos A n hK hKU).comp
    (LeviCompatibleWeakW22.compatibleSubmodule I b F A μ rho δ hE).subtypeL).prod
    (((gradientCoeffToHaarL2 I μ b rho δ hE hrho hpos A n i hK hKU).comp
      (LeviCompatibleWeakW22.compatibleSubmodule I b F A μ rho δ hE).subtypeL).prod
      (rawSecondCoeffToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK hKU))

/-- The three product components represent precisely the weak contract's
scalar function, first coefficient and ordered second coefficient. -/
theorem chartReadingsToHaarL2_coe_ae
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n)
    (u : LeviCompatibleWeakW22.CompatibleWeakW22 I b F A μ rho δ hE) :
    let v := chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK hKU u
    ∀ᵐ z ∂μ.restrict K,
      v.1 z = ClosableManifold.chartRep I (A.centres n) (InvariantWeakW22T.raw I μ b u.1).fn z ∧
      v.2.1 z = gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z ∧
      v.2.2 z = rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z := by
  filter_upwards [valueToHaarL2_coe_ae I μ b rho δ hE hrho hpos A n hK hKU u.1,
    gradientCoeffToHaarL2_coe_ae I μ b rho δ hE hrho hpos A n i hK hKU u.1,
    rawSecondCoeffToHaarL2_coe_ae I μ b F rho δ hE hrho hpos A n i j hK hKU u] with z hf hg hh
  exact ⟨hf, hg, hh⟩

/-- Every compatible global graph Cauchy sequence has a limit triple of
actual Haar-L² chart readings on each compact subset of its test domain. -/
theorem exists_chartReadings_limit_of_cauchy
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n)
    {u : ℕ → LeviCompatibleWeakW22.CompatibleWeakW22 I b F A μ rho δ hE} (hu : CauchySeq u) :
    ∃ v : Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K),
      Tendsto (fun k ↦ chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK hKU (u k))
        atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  exact (chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK hKU).uniformContinuous.comp_cauchySeq hu

/-- The actual transported readings satisfy the weak derivative contract
on the interior of their compact piece, with its restricted Haar measure. -/
theorem chartReadingsToHaarL2_mem_weakSecondLpGraph
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n)
    (u : LeviCompatibleWeakW22.CompatibleWeakW22 I b F A μ rho δ hE) :
    chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK hKU u ∈
      WeakDerivativeLimits.weakSecondLpGraph (μ.restrict K) (interior K) (b i) (b j) := by
  let v := chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK hKU u
  have H := (((InvariantWeakW22T.data I μ b u.1).weak_reading n i j).restrict
    (interior_subset.trans hKU)).restrict_measure hK.measurableSet interior_subset
  have heq := chartReadingsToHaarL2_coe_ae I μ b F rho δ hE hrho hpos A n i j hK hKU u
  have hf : ∀ᵐ z ∂μ.restrict K, z ∈ interior K →
      ClosableManifold.chartRep I (A.centres n) (InvariantWeakW22T.raw I μ b u.1).fn z = v.1 z :=
    heq.mono (fun z hz _ ↦ hz.1.symm)
  have hg : ∀ᵐ z ∂μ.restrict K, z ∈ interior K →
      gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z = v.2.1 z :=
    heq.mono (fun z hz _ ↦ hz.2.1.symm)
  have hh : ∀ᵐ z ∂μ.restrict K, z ∈ interior K →
      rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z = v.2.2 z :=
    heq.mono (fun z hz _ ↦ hz.2.2.symm)
  refine ⟨⟨H.1.1.congr_ae_on hf hg, H.1.2.congr_ae_on hg hh⟩, ?_⟩
  intro L _ _
  exact ⟨(Lp.memLp v.1).restrict L, (Lp.memLp v.2.1).restrict L, (Lp.memLp v.2.2).restrict L⟩

/-- Local weak limit triples are constructed from a compatible global graph
Cauchy sequence and retain both ordered weak derivative identities. -/
theorem exists_weak_chartReadings_limit_of_cauchy
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ WeakW22Atlas.testDomain I A n)
    {u : ℕ → LeviCompatibleWeakW22.CompatibleWeakW22 I b F A μ rho δ hE} (hu : CauchySeq u) :
    ∃ v : Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K),
      v ∈ WeakDerivativeLimits.weakSecondLpGraph (μ.restrict K) (interior K) (b i) (b j) ∧
      Tendsto (fun k ↦ chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK hKU (u k))
        atTop (𝓝 v) := by
  apply WeakDerivativeLimits.exists_weakSecondLp_limit_of_cauchy
  · intro k
    exact chartReadingsToHaarL2_mem_weakSecondLpGraph I μ b F rho δ hE hrho hpos A n i j hK hKU (u k)
  · exact (chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j hK hKU).uniformContinuous.comp_cauchySeq hu

/-- info: 'SteklovLean.CompactChartL2Transport.map_withDensity_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_withDensity_comp

/-- info: 'SteklovLean.CompactChartL2Transport.map_chartPull_compact_eq_riemannian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_chartPull_compact_eq_riemannian

/-- info: 'SteklovLean.CompactChartL2Transport.map_chartPull_compactWeighted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_chartPull_compactWeighted_eq

/-- info: 'SteklovLean.CompactChartL2Transport.chartPull_measurePreserving_compactWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartPull_measurePreserving_compactWeighted

/-- info: 'SteklovLean.CompactChartL2Transport.exists_haar_restrict_le_smul_chartWeighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_haar_restrict_le_smul_chartWeighted

/-- info: 'SteklovLean.CompactChartL2Transport.chartLpToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartLpToHaarL2

/-- info: 'SteklovLean.CompactChartL2Transport.chartLpToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartLpToHaarL2_coe_ae

/-- info: 'SteklovLean.CompactChartL2Transport.comp_symm_ae_eq_of_compactWeighted_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comp_symm_ae_eq_of_compactWeighted_ae_eq

/-- info: 'SteklovLean.CompactChartL2Transport.chartLpToHaarL2_toLp_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartLpToHaarL2_toLp_coe_ae

/-- info: 'SteklovLean.CompactChartL2Transport.memLp_comp_symm_of_compactWeighted_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms memLp_comp_symm_of_compactWeighted_memLp

/-- info: 'SteklovLean.CompactChartL2Transport.testDomain_subset_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms testDomain_subset_chartU

/-- info: 'SteklovLean.CompactChartL2Transport.testPiece_subset_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms testPiece_subset_patch

/-- info: 'SteklovLean.CompactChartL2Transport.valueToCompactL2Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueToCompactL2Linear

/-- info: 'SteklovLean.CompactChartL2Transport.norm_valueToCompactL2Linear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_valueToCompactL2Linear_le

/-- info: 'SteklovLean.CompactChartL2Transport.valueToCompactL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueToCompactL2

/-- info: 'SteklovLean.CompactChartL2Transport.valueToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueToHaarL2

/-- info: 'SteklovLean.CompactChartL2Transport.gradientCoeffToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradientCoeffToHaarL2

/-- info: 'SteklovLean.CompactChartL2Transport.rawSecondCoeffToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawSecondCoeffToHaarL2

/-- info: 'SteklovLean.CompactChartL2Transport.valueToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueToHaarL2_coe_ae

/-- info: 'SteklovLean.CompactChartL2Transport.gradientCoeffToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradientCoeffToHaarL2_coe_ae

/-- info: 'SteklovLean.CompactChartL2Transport.rawSecondCoeffToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rawSecondCoeffToHaarL2_coe_ae

/-- info: 'SteklovLean.CompactChartL2Transport.chartReadingsToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartReadingsToHaarL2

/-- info: 'SteklovLean.CompactChartL2Transport.chartReadingsToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartReadingsToHaarL2_coe_ae

/-- info: 'SteklovLean.CompactChartL2Transport.exists_chartReadings_limit_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_chartReadings_limit_of_cauchy

/-- info: 'SteklovLean.CompactChartL2Transport.chartReadingsToHaarL2_mem_weakSecondLpGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartReadingsToHaarL2_mem_weakSecondLpGraph

/-- info: 'SteklovLean.CompactChartL2Transport.exists_weak_chartReadings_limit_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_weak_chartReadings_limit_of_cauchy

end SteklovLean.CompactChartL2Transport
