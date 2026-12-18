module

public import SteklovLean.WeakW12FieldLimits

@[expose] public section

/-! # Bounded first-order covector readings on full physical chart pieces

Every compact model piece in the chart target has a bounded linear reader
from the full first-order weak graph into its actual Haar L² space. The bound
comes from the intrinsic chart frame and the weighted measure transport.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12ChartReadings
open WeakW12Carrier WeakFirstChartSemantics WeakW12FieldLimits GenuineWeakW22
open ClosableManifold InvariantWeakCoefficientBounds CompactChartL2Transport
open InvariantFieldChartLimits

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

/-- Physical frame readings on a compact source piece have a common L²
bound over the full first-order graph, using only its covector energy. -/
theorem exists_compact_reading_bound (c : M) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSc : S ⊆ (extChartAt I c).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Carrier I μ b rho δ,
      MemLp (fun p ↦ (raw I μ b u).2 p (chartFrameFib I c p (b i))) 2
        ((MS.mu1 I μ b rho δ).restrict S) ∧
      weakLpTerm (fun p ↦ (raw I μ b u).2 p (chartFrameFib I c p (b i)))
        ((MS.mu1 I μ b rho δ).restrict S) ≤ C * ‖u‖ := by
  have hSs : S ⊆ (chartAt H c).source := by simpa only [extChartAt_source] using hSc
  obtain ⟨C, hC, hbound⟩ := exists_bound_norm_frame I c b i hS hSs
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hm := ((data I μ b u).weak.coeff_measurable I μ b c i
    (Pointwise.wt rho (2 * δ + 2))).mono_measure (Measure.restrict_mono hSc le_rfl)
  have hb : ∀ᵐ p ∂(MS.mu1 I μ b rho δ).restrict S,
      ‖(raw I μ b u).2 p (chartFrameFib I c p (b i))‖ ≤ C * ‖(raw I μ b u).2 p‖ := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    have hv : ‖chartFrameFib I c p (b i)‖ ≤ C := by
      rw [chartFrameFib_basis_eq_frame I b c p (hSc hp) i]
      exact hbound p hp
    exact ((raw I μ b u).2 p).le_opNorm _ |>.trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg ((raw I μ b u).2 p))).trans_eq (mul_comm _ _))
  have hfin := ((data I μ b u).gradient_mem.restrict S).const_smul C
  refine ⟨((data I μ b u).gradient_mem.restrict S |>.const_mul C).mono' hm hb, ?_⟩
  have hcmp : eLpNorm (fun p ↦ (raw I μ b u).2 p (chartFrameFib I c p (b i))) 2
      ((MS.mu1 I μ b rho δ).restrict S) ≤
      eLpNorm (C • (fun p ↦ ‖(raw I μ b u).2 p‖)) 2 ((MS.mu1 I μ b rho δ).restrict S) := by
    exact eLpNorm_mono_ae_real hm hb
  have ht := ENNReal.toReal_mono hfin.eLpNorm_ne_top hcmp
  change weakLpTerm _ _ ≤ weakLpTerm (C • _) _ at ht
  rw [weakLpTerm_smul, abs_of_nonneg hC] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact (ENNReal.toReal_mono (data I μ b u).gradient_mem.eLpNorm_ne_top
    (eLpNorm_restrict_le _ _ _ _)).trans (gradient_term_le_norm I μ b u)

/-- The exact compact physical reading is in its weighted L² space. -/
theorem compact_reading_mem (c : M) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSc : S ⊆ (extChartAt I c).source)
    (u : Carrier I μ b rho δ) :
    MemLp (fun p ↦ (raw I μ b u).2 p (chartFrameFib I c p (b i))) 2
      ((MS.mu1 I μ b rho δ).restrict S) :=
  (exists_compact_reading_bound (rho := rho) (δ := δ) I μ b c i hS hSc).choose_spec.2 u |>.1

/-- The physical compact reading before the Haar chart transport. -/
def compactReadingLinear (c : M) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSc : S ⊆ (extChartAt I c).source) :
    Carrier I μ b rho δ →ₗ[ℝ] Lp ℝ 2 ((MS.mu1 I μ b rho δ).restrict S) where
  toFun u := (compact_reading_mem I μ b c i hS hSc u).toLp _
  map_add' u v := MemLp.toLp_add (compact_reading_mem I μ b c i hS hSc u)
    (compact_reading_mem I μ b c i hS hSc v)
  map_smul' a u := MemLp.toLp_const_smul a (compact_reading_mem I μ b c i hS hSc u)

/-- Boundedness of the compact physical reading is derived from geometry. -/
def compactReading (c : M) (i : Fin 2)
    {S : Set M} (hS : IsCompact S) (hSc : S ⊆ (extChartAt I c).source) :
    Carrier I μ b rho δ →L[ℝ] Lp ℝ 2 ((MS.mu1 I μ b rho δ).restrict S) :=
  (compactReadingLinear (rho := rho) (δ := δ) I μ b c i hS hSc).mkContinuous
    (exists_compact_reading_bound (rho := rho) (δ := δ) I μ b c i hS hSc).choose (fun u ↦ by
      change ‖(compact_reading_mem I μ b c i hS hSc u).toLp _‖ ≤ _
      rw [Lp.norm_toLp]
      exact (exists_compact_reading_bound (rho := rho) (δ := δ) I μ b c i hS hSc).choose_spec.2 u |>.2)

/-- The inverse chart image of a compact target piece is a compact source piece. -/
theorem compact_piece_source (c : M) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) :
    IsCompact ((extChartAt I c).symm '' K) ∧
      (extChartAt I c).symm '' K ⊆ (extChartAt I c).source :=
  ⟨hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT),
    fun _ ⟨z, hz, hzp⟩ ↦ hzp ▸ (extChartAt I c).map_target (hKT hz)⟩

/-- The bounded first covector reading in the actual Haar measure, on a
compact piece of any physical chart, including pieces meeting its boundary. -/
def gradientToHaarL2 (c : M) (i : Fin 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target) :
    Carrier I μ b rho δ →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (chartLpToHaarL2 I μ b c rho hrho hpos (2 * δ + 2) hK hKT).comp
    (compactReading I μ b c i (compact_piece_source I c hK hKT).1
      (compact_piece_source I c hK hKT).2)

/-- The bounded Haar reader returns the original intrinsic covector evaluated
on the actual chart frame, up to precisely Haar-a.e. equality on the piece. -/
theorem gradientToHaarL2_coe_ae (c : M) (i : Fin 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (u : Carrier I μ b rho δ) :
    (gradientToHaarL2 I μ b c i hrho hpos hK hKT u : E → ℝ) =ᵐ[μ.restrict K]
      gradientFieldChartReading I b c (raw I μ b u).2 i :=
  chartLpToHaarL2_toLp_coe_ae I μ b c hrho hpos (2 * δ + 2) hK hKT
    (compact_reading_mem I μ b c i (compact_piece_source I c hK hKT).1
      (compact_piece_source I c hK hKT).2 u)

/-- Every chart piece has a genuine L² limit of its original first readings
for a Cauchy sequence in the full first-order weak graph. -/
theorem exists_chart_gradient_limit (c : M) (i : Fin 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    {u : ℕ → Carrier I μ b rho δ} (hu : CauchySeq u) :
    ∃ q : Lp ℝ 2 (μ.restrict K),
      Tendsto (fun n ↦ (eLpNorm (fun z ↦
        gradientFieldChartReading I b c (raw I μ b (u n)).2 i z - q z)
        2 (μ.restrict K)).toReal) atTop (𝓝 0) := by
  let R := gradientToHaarL2 I μ b (δ := δ) c i hrho hpos hK hKT
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (R.uniformContinuous.comp_cauchySeq hu)
  refine ⟨q, ?_⟩
  have h := tendsto_iff_dist_tendsto_zero.mp hq
  simp only [Lp.dist_def] at h
  apply h.congr
  intro n
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_ae ((gradientToHaarL2_coe_ae I μ b c i hrho hpos hK hKT (u n)).mono
    (fun z hz ↦ congrArg (fun x : ℝ ↦ x - q z) hz))

end SteklovLean.WeakW12ChartReadings

/-- info: 'SteklovLean.WeakW12ChartReadings.exists_compact_reading_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartReadings.exists_compact_reading_bound

/-- info: 'SteklovLean.WeakW12ChartReadings.compact_reading_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartReadings.compact_reading_mem

/-- info: 'SteklovLean.WeakW12ChartReadings.compactReadingLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartReadings.compactReadingLinear

/-- info: 'SteklovLean.WeakW12ChartReadings.compactReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartReadings.compactReading

/-- info: 'SteklovLean.WeakW12ChartReadings.compact_piece_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartReadings.compact_piece_source

/-- info: 'SteklovLean.WeakW12ChartReadings.gradientToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartReadings.gradientToHaarL2

/-- info: 'SteklovLean.WeakW12ChartReadings.gradientToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartReadings.gradientToHaarL2_coe_ae

/-- info: 'SteklovLean.WeakW12ChartReadings.exists_chart_gradient_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartReadings.exists_chart_gradient_limit
