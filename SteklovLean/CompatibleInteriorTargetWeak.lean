module

public import SteklovLean.CompatibleInteriorCanonicalReadings
public import SteklovLean.WeakOpenCover

@[expose] public section

/-!
# Canonical weak second derivatives throughout any new chart

The original source cover covers the entire target test domain. Its weak
identities have the same canonical covariant readings, so genuine open-cover
gluing constructs the full target weak graph and all its compact L² slots.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.CompatibleInteriorTargetWeak

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open WeakDeriv ClosableManifold ChartLocalH2 WeakCotangentTransition
open WeakCorrectedHessianTransition CovariantHessianTransition
open WeakCotangentGluing WeakCorrectedHessianGluing InducedCorrectedHessianBundle
open InducedLeviChristoffelTransition InvariantWeakCoefficientBounds
open CompatibleInteriorCanonicalReadings

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
  (n : ℕ) (c : M)


variable (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)




omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The physical interior overlap is open in the model space, including
when full chart images themselves meet the model boundary. -/
theorem isOpen_overlap : IsOpen
    (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target ∩
      interior (range I)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hi : z ∈ interior ((extChartAt I c).symm.trans
      (extChartAt I (C.centres n))).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range (C.centres n) c
      (by simpa only [ext_coord_change_source_eq_target] using hz.1) hz.2
  have ht : ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target ∈ 𝓝 z := by
    simpa only [ext_coord_change_source_eq_target] using mem_interior_iff_mem_nhds.mp hi
  exact inter_mem ht (isOpen_interior.mem_nhds hz.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The original countable source charts cover every point of the new
target test domain, with fixed target readings on all overlaps. -/
theorem cover_target : chartU I c ⊆ ⋃ n : ℕ,
    (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target ∩
      interior (range I)) := by
  intro z hz
  obtain ⟨n, hn⟩ := C.cover ((extChartAt I c).symm z)
  apply mem_iUnion.mpr
  refine ⟨n, ?_, hz.2⟩
  change z ∈ (extChartAt I c).target ∧
    (extChartAt I c).symm z ∈ (extChartAt I (C.centres n)).source
  exact ⟨hz.1, hn⟩

/-- The actual scalar, covector, and Levi-compatible Hessian of an
original weak representative satisfy the ordered weak contract throughout
an arbitrary target chart. No target membership, derivative, measurability,
compact L² bound or compatibility is a premise. -/
theorem weak_second_on_chart (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn)
      (first I μ b F rho δ hE C c u i) (second I μ b F rho δ hE C c u i j)
      (b i) (b j) (chartU I c) := by
  exact WeakOpenCover.weakSecond (fun n ↦ isOpen_overlap I C n c)
    (cover_target I C c) (fun n ↦
      CompatibleInteriorCanonicalReadings.weak_second_on_overlap
        I μ b F rho δ hE C n c u hrho hpos i j)

/-- The canonical first and raw second target readings are measurable
on the entire target model domain, as a consequence of the constructed
weak graph and its compact L² slots. -/
theorem readings_aestronglyMeasurable (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (i j : Fin 2) :
    AEStronglyMeasurable (first I μ b F rho δ hE C c u i) (μ.restrict (chartU I c)) ∧
    AEStronglyMeasurable (second I μ b F rho δ hE C c u i j) (μ.restrict (chartU I c)) := by
  have H := weak_second_on_chart I μ b F rho δ hE C c u hrho hpos i j
  exact ⟨WeakOpenCover.aestronglyMeasurable_on_open (isOpen_chartU I c)
      (fun K hK hKU ↦ (H.2 K hK hKU).2.1),
    WeakOpenCover.aestronglyMeasurable_on_open (isOpen_chartU I c)
      (fun K hK hKU ↦ (H.2 K hK hKU).2.2)⟩

/-- The exact weak-reading field of the canonical raw record on any
second full atlas follows from the original compatible representative.
This does not yet assert its weighted coefficient measurability or bundle
the remaining fields of `InvariantWeakW22Data`. -/
theorem rawFromFields_weak_reading
    (D : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) (m : ℕ) (i j : Fin 2) :
    let r := InvariantWeakW22T.raw I μ b u.1
    let r' := InvariantWeakLimitCarrier.rawFromFields I b F (D.fullAtlas I)
      r.fn r.gradient r.hessian
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (D.centres m) r'.fn)
      (gradientCoeffChartReading I r' m i) (rawSecondChartReading I r' m i j)
      (b i) (b j) (WeakW22Atlas.testDomain I (D.fullAtlas I) m) := by
  dsimp only
  rw [D.testDomain_fullAtlas I m]
  exact weak_second_on_chart I μ b F rho δ hE C (D.centres m) u hrho hpos i j

end SteklovLean.CompatibleInteriorTargetWeak

/-- info: 'SteklovLean.CompatibleInteriorTargetWeak.isOpen_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleInteriorTargetWeak.isOpen_overlap

/-- info: 'SteklovLean.CompatibleInteriorTargetWeak.cover_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleInteriorTargetWeak.cover_target

/-- info: 'SteklovLean.CompatibleInteriorTargetWeak.weak_second_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleInteriorTargetWeak.weak_second_on_chart

/-- info: 'SteklovLean.CompatibleInteriorTargetWeak.readings_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleInteriorTargetWeak.readings_aestronglyMeasurable

/-- info: 'SteklovLean.CompatibleInteriorTargetWeak.rawFromFields_weak_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleInteriorTargetWeak.rawFromFields_weak_reading
