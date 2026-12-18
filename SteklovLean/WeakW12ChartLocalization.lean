module

public import SteklovLean.WeakW12ChartReadings
public import SteklovLean.FullChartWeakLocalization
public import SteklovLean.WeakCutoffDomainExtension

@[expose] public section

/-! # Bounded first-order localization of the full weak W12 carrier

Only the actual scalar and weak covector are read. Compact weighted chart
transport and multiplication give bounded localized L2 value and first slots.
The cutoff extends their first weak identities to the model interior, including
past the artificial chart edge, without crossing the physical boundary.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12ChartLocalization
open WeakW12Carrier WeakW12ScalarClasses WeakW12ChartReadings
open WeakFirstChartSemantics InvariantFieldChartLimits CompactChartL2Transport
open FullChartWeakLocalization ClosableManifold WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {rho : M → ℝ} {δ : ℝ}

public def valueRestriction (S : Set M) :
    Carrier I μ b rho δ →L[ℝ] Lp ℝ 2 ((MS.mu0 I μ b rho δ).restrict S) := by
  let L : Carrier I μ b rho δ →ₗ[ℝ] Lp ℝ 2 ((MS.mu0 I μ b rho δ).restrict S) := {
    toFun := fun u ↦ ((data I μ b u).value_mem.restrict S).toLp (raw I μ b u).1
    map_add' := fun u v ↦ MemLp.toLp_add ((data I μ b u).value_mem.restrict S)
      ((data I μ b v).value_mem.restrict S)
    map_smul' := fun a u ↦ MemLp.toLp_const_smul a ((data I μ b u).value_mem.restrict S) }
  refine L.mkContinuous 1 (fun u ↦ ?_)
  change ‖((data I μ b u).value_mem.restrict S).toLp (raw I μ b u).1‖ ≤ 1 * ‖u‖
  rw [Lp.norm_toLp, one_mul]
  exact (ENNReal.toReal_mono (data I μ b u).value_mem.eLpNorm_ne_top
    (eLpNorm_restrict_le _ _ _ _)).trans (value_term_le_norm I μ b u)

variable (c : M) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)

/-- The original scalar, read in Haar L2 on a full compact chart piece. -/
def valueToHaarL2 : Carrier I μ b rho δ →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (chartLpToHaarL2 I μ b c rho hrho hpos (2 * δ) hK hKT).comp
    (valueRestriction I μ b ((extChartAt I c).symm '' K))

/-- The scalar reader returns the actual inverse-chart composition. -/
theorem valueToHaarL2_coe_ae (u : Carrier I μ b rho δ) :
    (valueToHaarL2 I μ b c hrho hpos hK hKT u : E → ℝ) =ᵐ[μ.restrict K]
      fun z ↦ (raw I μ b u).1 ((extChartAt I c).symm z) :=
  chartLpToHaarL2_toLp_coe_ae I μ b c hrho hpos (2 * δ) hK hKT
    ((data I μ b u).value_mem.restrict ((extChartAt I c).symm '' K))

variable (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

/-- The localized actual scalar as a bounded L2 reading. -/
def localizedValue : Carrier I μ b rho δ →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (compactMultiplier μ hK ψ hψ.continuous).comp (valueToHaarL2 I μ b c hrho hpos hK hKT)

/-- The complete first Leibniz expression as a bounded L2 reading. -/
def localizedFirst (i : Fin 2) : Carrier I μ b rho δ →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (compactMultiplier μ hK ψ hψ.continuous).comp (gradientToHaarL2 I μ b c i hrho hpos hK hKT) +
    (compactMultiplier μ hK (fun z ↦ fderiv ℝ ψ z (b i))
      (EuclideanClosable.contDiff_fderiv_apply hψ (b i)).continuous).comp
        (valueToHaarL2 I μ b c hrho hpos hK hKT)

/-- Literal scalar reading, without a Borel representative premise. -/
theorem localizedValue_coe_ae (u : Carrier I μ b rho δ) :
    (localizedValue I μ b c hrho hpos hK hKT ψ hψ u : E → ℝ) =ᵐ[μ.restrict K]
      fun z ↦ ψ z * (raw I μ b u).1 ((extChartAt I c).symm z) :=
  compactMultiplier_coe_ae μ hK ψ hψ.continuous _
    (valueToHaarL2_coe_ae I μ b c hrho hpos hK hKT u)

/-- The first reading is exactly cutoff times the original covector
reading plus the original scalar times the derivative of the cutoff. -/
theorem localizedFirst_coe_ae (i : Fin 2) (u : Carrier I μ b rho δ) :
    (localizedFirst I μ b c hrho hpos hK hKT ψ hψ i u : E → ℝ) =ᵐ[μ.restrict K]
      fun z ↦ ψ z * gradientFieldChartReading I b c (raw I μ b u).2 i z +
        (raw I μ b u).1 ((extChartAt I c).symm z) * fderiv ℝ ψ z (b i) := by
  have h1 := compactMultiplier_coe_ae μ hK ψ hψ.continuous _
    (gradientToHaarL2_coe_ae I μ b c i hrho hpos hK hKT u)
  have h2 := compactMultiplier_coe_ae μ hK _
    (EuclideanClosable.contDiff_fderiv_apply hψ (b i)).continuous _
    (valueToHaarL2_coe_ae I μ b c hrho hpos hK hKT u)
  have he := Lp.coeFn_add
    ((compactMultiplier μ hK ψ hψ.continuous) (gradientToHaarL2 I μ b c i hrho hpos hK hKT u))
    ((compactMultiplier μ hK _ (EuclideanClosable.contDiff_fderiv_apply hψ (b i)).continuous)
      (valueToHaarL2 I μ b c hrho hpos hK hKT u))
  filter_upwards [he, h1, h2] with z hz hz1 hz2
  exact hz.trans (by rw [Pi.add_apply, hz1, hz2]; ring)

/-- Cutoff support inside the compact buffer extends the genuine first
weak identity to all of the model interior, with the restricted measure. -/
theorem localized_weak_on_model
    (hs : tsupport ψ ∩ interior (range I) ⊆ interior K)
    (i : Fin 2) (u : Carrier I μ b rho δ) :
    HasWeakLineDerivAtOn (μ.restrict K)
      (localizedValue I μ b c hrho hpos hK hKT ψ hψ u)
      (localizedFirst I μ b c hrho hpos hK hKT ψ hψ i u) (b i) (interior (range I)) := by
  let f := fun z ↦ (raw I μ b u).1 ((extChartAt I c).symm z)
  let g := gradientFieldChartReading I b c (raw I μ b u).2 i
  have hKU : interior K ⊆ chartU I c := by
    intro z hz
    exact ⟨hKT (interior_subset hz),
      OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ (interior_mono hKT hz)⟩
  have Hraw : HasWeakLineDerivAtOn (μ.restrict K) f g (b i) (interior K) := by
    have H := (((data I μ b u).weak c i).restrict hKU).restrict_measure hK.measurableSet interior_subset
    apply H.1.congr_on
    · intro z hz
      exact chartRep_eq_of_mem I c _ (hKU hz)
    · exact fun _ _ ↦ rfl
  have hf : MemLp f 2 (μ.restrict K) :=
    (Lp.memLp (valueToHaarL2 I μ b c hrho hpos hK hKT u)).ae_eq
      (valueToHaarL2_coe_ae I μ b c hrho hpos hK hKT u)
  have hg : MemLp g 2 (μ.restrict K) :=
    (Lp.memLp (gradientToHaarL2 I μ b c i hrho hpos hK hKT u)).ae_eq
      (gradientToHaarL2_coe_ae I μ b c i hrho hpos hK hKT u)
  have H := WeakCutoffDomainExtension.weakLine_mul_on_of_support Hraw hf hg hψ hs
  exact H.1.congr_ae_on
    ((localizedValue_coe_ae I μ b c hrho hpos hK hKT ψ hψ u).mono fun _ hz _ ↦ hz.symm)
    ((localizedFirst_coe_ae I μ b c hrho hpos hK hKT ψ hψ i u).mono fun _ hz _ ↦ hz.symm)

end SteklovLean.WeakW12ChartLocalization

/-- info: 'SteklovLean.WeakW12ChartLocalization.valueToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartLocalization.valueToHaarL2

/-- info: 'SteklovLean.WeakW12ChartLocalization.valueToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartLocalization.valueToHaarL2_coe_ae

/-- info: 'SteklovLean.WeakW12ChartLocalization.localizedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartLocalization.localizedValue

/-- info: 'SteklovLean.WeakW12ChartLocalization.localizedFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartLocalization.localizedFirst

/-- info: 'SteklovLean.WeakW12ChartLocalization.localizedValue_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartLocalization.localizedValue_coe_ae

/-- info: 'SteklovLean.WeakW12ChartLocalization.localizedFirst_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartLocalization.localizedFirst_coe_ae

/-- info: 'SteklovLean.WeakW12ChartLocalization.localized_weak_on_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12ChartLocalization.localized_weak_on_model
