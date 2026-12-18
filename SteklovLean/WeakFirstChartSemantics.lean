module

public import SteklovLean.InvariantWeakLimitCarrier
public import SteklovLean.WeakOpenCover

@[expose] public section

/-! # First-order weak differentials on every full manifold chart

This contract uses only a scalar and a covector field, with compact-local L²
weak first identities on chartU. It requires neither an immersion nor second
weak derivatives. Physical coefficient measurability follows from the weak
contract and the proved nullity of the physical boundary.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakFirstChartSemantics

open ClosableManifold WeakDeriv BoundaryInteriorAtlas BoundaryWeakUniqueness
open BoundaryWeakScalarClasses InvariantFieldChartLimits InvariantWeakLimitCarrier
open GenuineWeakW22 WeakCotangentGluing WeakCotangentTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The actual scalar and covector obey the first weak identity in every
physical chart. Compact-local L² membership makes the test integrals genuine. -/
def HasWeakDifferential (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) : Prop :=
  ∀ c i, HasWeakLineDerivAtOnLocallyL2 μ (chartRep I c f)
    (gradientFieldChartReading I b c G i) (b i) (chartU I c)

/-- The zero scalar has zero weak differential. -/
theorem HasWeakDifferential.zero : HasWeakDifferential I μ b (0 : M → ℝ) 0 := by
  intro c i
  change HasWeakLineDerivAtOnLocallyL2 μ (chartRep I c (0 : M → ℝ)) (0 : E → ℝ) (b i) (chartU I c)
  rw [ChartBridge.chartRep_zero]
  exact ⟨(hasWeakLineDerivAt_const (μ := μ) 0 (b i)).toOn,
    fun _ _ _ ↦ ⟨MemLp.zero, MemLp.zero⟩⟩

/-- Addition preserves the actual first-order weak contract. -/
theorem HasWeakDifferential.add {f g : M → ℝ}
    {G J : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf : HasWeakDifferential I μ b f G) (hg : HasWeakDifferential I μ b g J) :
    HasWeakDifferential I μ b (f + g) (G + J) := by
  intro c i
  change HasWeakLineDerivAtOnLocallyL2 μ (chartRep I c (f + g)) _ _ _
  rw [ChartBridge.chartRep_add]
  exact (hf c i).add (hg c i)

/-- Real scalar multiplication preserves the actual weak contract. -/
theorem HasWeakDifferential.smul {f : M → ℝ}
    {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf : HasWeakDifferential I μ b f G) (a : ℝ) :
    HasWeakDifferential I μ b (a • f) (a • G) := by
  intro c i
  change HasWeakLineDerivAtOnLocallyL2 μ (chartRep I c (a • f)) _ _ _
  rw [ChartBridge.chartRep_smul]
  exact (hf c i).const_smul a

/-- Subtraction preserves the actual weak first-order contract. -/
theorem HasWeakDifferential.sub {f g : M → ℝ}
    {G J : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf : HasWeakDifferential I μ b f G) (hg : HasWeakDifferential I μ b g J) :
    HasWeakDifferential I μ b (f - g) (G - J) := by
  have hn : (-1 : ℝ) • J = -J := by
    funext p
    exact neg_one_smul ℝ (J p)
  simpa only [hn, neg_one_smul, sub_eq_add_neg] using
    hf.add I μ b (hg.smul I μ b (-1))

/-- An a.e. measurable interior model reading pulls back to every weighted
full physical source, including its null boundary. No regularity of the weight
or Borel measurability of the chosen representative is required. -/
theorem measurable_pullback_from_interior (c : M) (w : M → ℝ≥0∞) (g : E → ℝ)
    (hg : AEStronglyMeasurable g (μ.restrict (chartU I c))) :
    AEStronglyMeasurable (fun p ↦ g (extChartAt I c p))
      (((Pointwise.riemannianMeasure I μ b).withDensity w).restrict (extChartAt I c).source) := by
  classical
  let T : M → E := (extChartAt I c).source.piecewise (extChartAt I c) (fun _ ↦ 0)
  have hs : MeasurableSet (extChartAt I c).source := by
    simpa only [extChartAt_source] using (chartAt H c).open_source.measurableSet
  have hT : Measurable T :=
    (continuousOn_extChartAt c).measurable_piecewise continuousOn_const hs
  have hm : AEStronglyMeasurable (fun p ↦ hg.mk g (T p))
      (((Pointwise.riemannianMeasure I μ b).withDensity w).restrict (extChartAt I c).source) :=
    (hg.stronglyMeasurable_mk.measurable.comp hT).aestronglyMeasurable
  apply hm.congr
  apply ae_weighted_source_of_ae_interior_chart I μ b c w
  have he := (ae_restrict_iff' (isOpen_chartU I c).measurableSet).mp hg.ae_eq_mk
  filter_upwards [he] with z hz hzU
  have hzt := chartU_subset_target I c hzU
  have hp := (extChartAt I c).map_target hzt
  simpa only [T, piecewise_eq_of_mem _ _ _ hp, (extChartAt I c).right_inv hzt] using (hz hzU).symm

/-- All actual covector frame readings are measurable on the full physical
source as a consequence of the first weak contract alone. -/
theorem HasWeakDifferential.coeff_measurable {f : M → ℝ}
    {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf : HasWeakDifferential I μ b f G) (c : M) (i : Fin 2) (w : M → ℝ≥0∞) :
    AEStronglyMeasurable (fun p ↦ G p (chartFrameFib I c p (b i)))
      (((Pointwise.riemannianMeasure I μ b).withDensity w).restrict (extChartAt I c).source) := by
  have hg := WeakOpenCover.aestronglyMeasurable_on_open (μ := μ) (isOpen_chartU I c)
    (fun K hK hKU ↦ ((hf c i).2 K hK hKU).2)
  apply (measurable_pullback_from_interior I μ b c w _ hg).congr
  filter_upwards [ae_restrict_mem (by
    simpa only [extChartAt_source] using (chartAt H c).open_source.measurableSet)] with p hp
  exact congrArg (fun q ↦ G q (chartFrameFib I c q (b i))) ((extChartAt I c).left_inv hp)

/-- The norm of a covector field is measurable from its canonical frame
readings on a countable full cover. The auxiliary algebraic record below only
reuses the established inverse-Gram norm formula; it has no W²,² membership. -/
theorem cotangentNorm_measurable (C : CountableChartCover (M := M) I) (ν : Measure M)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hG : ∀ n i, AEStronglyMeasurable
      (fun p ↦ G p (chartFrameFib I (C.centres n) p (b i)))
      (ν.restrict (extChartAt I (C.centres n)).source)) :
    AEStronglyMeasurable (fun p ↦ ‖G p‖) ν := by
  let r : WeakW22Raw I (C.fullAtlas I) :=
    ⟨0, G, 0, (fun n i p ↦ G p (chartFrameFib I (C.centres n) p (b i))), 0, 0⟩
  apply IntrinsicChartNorm.intrinsicCotangentNorm_aestronglyMeasurable_of_countableAtlas
    I b ν (C.fullAtlas I) r hG
  intro n
  filter_upwards [ae_restrict_mem ((C.fullAtlas I).patch_measurable n)] with p hp
  exact localCotangentField_of_frame_readings I b hp G

/-- Weak first identities imply measurability of the intrinsic covector norm
for any weighted Riemannian measure. No chart, frame or second derivative is an input. -/
theorem HasWeakDifferential.norm_measurable {f : M → ℝ}
    {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf : HasWeakDifferential I μ b f G) (w : M → ℝ≥0∞) :
    AEStronglyMeasurable (fun p ↦ ‖G p‖) ((Pointwise.riemannianMeasure I μ b).withDensity w) := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
    let := hM
    have he : (fun p ↦ ‖G p‖) = (0 : M → ℝ) := funext fun p ↦ isEmptyElim p
    rw [he]
    exact aestronglyMeasurable_zero
  | inr hM =>
    let := hM
    obtain ⟨C⟩ := exists_countableChartCover (M := M) I
    exact cotangentNorm_measurable I b C _ G (fun n i ↦ hf.coeff_measurable I μ b (C.centres n) i w)

/-- Scalar weighted a.e. equality identifies the actual weak differential in
any weighted Riemannian measure. This includes full physical chart sources. -/
theorem HasWeakDifferential.gradient_unique {f g : M → ℝ}
    {G J : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf : HasWeakDifferential I μ b f G) (hg : HasWeakDifferential I μ b g J)
    {rho : M → ℝ} (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) (s : ℝ)
    (hfg : f =ᵐ[(Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho s)] g)
    (w : M → ℝ≥0∞) :
    ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).withDensity w, G p = J p := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
    let := hM
    exact Eventually.of_forall fun p ↦ isEmptyElim p
  | inr hM =>
    let := hM
    obtain ⟨C⟩ := exists_countableChartCover (M := M) I
    apply ae_weighted_of_full_readings I μ b C w
    intro n
    have hc := chartRep_eq_ae_of_weighted_eq I μ b (C.centres n) hrho hpos s hfg
    have he (i : Fin 2) : ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
        (extChartAt I (C.centres n)).source,
        G p (chartFrameFib I (C.centres n) p (b i)) =
          J p (chartFrameFib I (C.centres n) p (b i)) := by
      have hG := (hf (C.centres n) i).congr_ae_on
        (hc.mono fun _ hx _ ↦ hx) (Eventually.of_forall fun _ _ ↦ rfl)
      have hu := hG.unique_on (isOpen_chartU I (C.centres n)) (hg (C.centres n) i)
      exact ae_weighted_source_of_ae_interior_chart I μ b (C.centres n) w hu
    filter_upwards [ae_all_iff.mpr he,
      ae_restrict_mem ((C.fullAtlas I).patch_measurable n)] with p hp hps
    exact cotangent_eq_of_chartFrame I b hps hp

end SteklovLean.WeakFirstChartSemantics

/-- info: 'SteklovLean.WeakFirstChartSemantics.HasWeakDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFirstChartSemantics.HasWeakDifferential

/-- info: 'SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.zero

/-- info: 'SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.add

/-- info: 'SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.smul

/-- info: 'SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.sub

/-- info: 'SteklovLean.WeakFirstChartSemantics.measurable_pullback_from_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFirstChartSemantics.measurable_pullback_from_interior

/-- info: 'SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.coeff_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.coeff_measurable

/-- info: 'SteklovLean.WeakFirstChartSemantics.cotangentNorm_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFirstChartSemantics.cotangentNorm_measurable

/-- info: 'SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.norm_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.norm_measurable

/-- info: 'SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.gradient_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakFirstChartSemantics.HasWeakDifferential.gradient_unique
