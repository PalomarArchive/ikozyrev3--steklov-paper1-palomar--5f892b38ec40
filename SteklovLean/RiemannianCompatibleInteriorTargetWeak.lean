module

public import SteklovLean.RiemannianCompatibleInteriorCanonicalReadings
public import SteklovLean.WeakOpenCover

@[expose] public section

/-!
# Canonical intrinsic weak second derivatives throughout any new chart

The original source cover covers the entire target test domain. Its weak
identities have the same canonical covariant readings, so genuine open-cover
gluing constructs the full target weak graph and all its compact L² slots.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCompatibleInteriorTargetWeak

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open WeakDeriv ClosableManifold ChartLocalH2 WeakCotangentTransition
open WeakCorrectedHessianTransition CovariantHessianTransition
open WeakCotangentGluing WeakCorrectedHessianGluing InducedCorrectedHessianBundle
open InducedLeviChristoffelTransition InvariantWeakCoefficientBounds
open RiemannianCompatibleInteriorCanonicalReadings

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
  (n : ℕ) (c : M)


variable (u : RiemannianCompatibleWeakW22.CompatibleWeakW22 I μ b rho δ hE (C.fullAtlas I))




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

/-- The actual scalar, covector, and intrinsic Levi--Civita Hessian of an
original weak representative satisfy the ordered weak contract throughout
an arbitrary target chart. No target membership, derivative, measurability,
compact L² bound or compatibility is a premise. -/
theorem weak_second_on_chart (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn)
      (first I μ b rho δ hE C c u i) (second I μ b rho δ hE C c u i j)
      (b i) (b j) (chartU I c) := by
  exact WeakOpenCover.weakSecond (fun n ↦ isOpen_overlap I C n c)
    (cover_target I C c) (fun n ↦
      RiemannianCompatibleInteriorCanonicalReadings.weak_second_on_overlap
        I μ b rho δ hE C n c u hrho hpos i j)

/-- The canonical first and raw second target readings are measurable
on the entire target model domain, as a consequence of the constructed
weak graph and its compact L² slots. -/
theorem readings_aestronglyMeasurable (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (i j : Fin 2) :
    AEStronglyMeasurable (first I μ b rho δ hE C c u i) (μ.restrict (chartU I c)) ∧
    AEStronglyMeasurable (second I μ b rho δ hE C c u i j) (μ.restrict (chartU I c)) := by
  have H := weak_second_on_chart I μ b rho δ hE C c u hrho hpos i j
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
    let r' := RiemannianCompatibleWeakW22.rawFromFields I b (D.fullAtlas I)
      r.fn r.gradient r.hessian
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (D.centres m) r'.fn)
      (gradientCoeffChartReading I r' m i) (rawSecondChartReading I r' m i j)
      (b i) (b j) (WeakW22Atlas.testDomain I (D.fullAtlas I) m) := by
  dsimp only
  rw [D.testDomain_fullAtlas I m]
  apply (weak_second_on_chart I μ b rho δ hE C (D.centres m) u hrho hpos i j).congr_on
  · intro z hz
    rfl
  · intro z hz
    unfold gradientCoeffChartReading
    unfold RiemannianCompatibleWeakW22.rawFromFields
    unfold ConnectionCompatibleWeakW22.rawFromFields
    change first I μ b rho δ hE C (D.centres m) u i z =
      (InvariantWeakW22T.raw I μ b u.1).gradient
        ((extChartAt I (D.centres m)).symm z)
        (chartFrameFib I (D.centres m)
          ((extChartAt I (D.centres m)).symm z) (b i))
    rfl
  · intro z hz
    unfold rawSecondChartReading
    unfold RiemannianCompatibleWeakW22.rawFromFields
    unfold ConnectionCompatibleWeakW22.rawFromFields
    change second I μ b rho δ hE C (D.centres m) u i j z =
      (InvariantWeakW22T.raw I μ b u.1).hessian
          ((extChartAt I (D.centres m)).symm z)
          (chartFrameFib I (D.centres m)
            ((extChartAt I (D.centres m)).symm z) (b i))
          (chartFrameFib I (D.centres m)
            ((extChartAt I (D.centres m)).symm z) (b j)) +
        basisCovector b (fun k ↦
          (InvariantWeakW22T.raw I μ b u.1).gradient
            ((extChartAt I (D.centres m)).symm z)
            (chartFrameFib I (D.centres m)
              ((extChartAt I (D.centres m)).symm z) (b k)))
          (RiemannianChartHessian.coefficients I (D.centres m)
            ((extChartAt I (D.centres m)).symm z) (b i) (b j))
    unfold RiemannianCompatibleInteriorCanonicalReadings.second
    dsimp only
    have hp : (extChartAt I (D.centres m)).symm z ∈
        (extChartAt I (D.centres m)).source :=
      (extChartAt I (D.centres m)).map_target hz.1
    let Γ := RiemannianChartHessian.coefficients I (D.centres m)
      ((extChartAt I (D.centres m)).symm z) (b i) (b j)
    have hc := congrArg (fun η : TangentSpace I ((extChartAt I (D.centres m)).symm z) →L[ℝ] ℝ ↦
        η (chartFrameFib I (D.centres m)
          ((extChartAt I (D.centres m)).symm z) Γ))
      (CoordinateWeakD1.chartCovector_basisReadings_eq I b (D.centres m)
        ((extChartAt I (D.centres m)).symm z) hp
        ((InvariantWeakW22T.raw I μ b u.1).gradient
          ((extChartAt I (D.centres m)).symm z)))
    rw [WeakCotangentTransition.chartCovector_chartFrameFib I hp] at hc
    rw [hc]

end SteklovLean.RiemannianCompatibleInteriorTargetWeak

/-- info: 'SteklovLean.RiemannianCompatibleInteriorTargetWeak.isOpen_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorTargetWeak.isOpen_overlap

/-- info: 'SteklovLean.RiemannianCompatibleInteriorTargetWeak.cover_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorTargetWeak.cover_target

/-- info: 'SteklovLean.RiemannianCompatibleInteriorTargetWeak.weak_second_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorTargetWeak.weak_second_on_chart

/-- info: 'SteklovLean.RiemannianCompatibleInteriorTargetWeak.readings_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorTargetWeak.readings_aestronglyMeasurable

/-- info: 'SteklovLean.RiemannianCompatibleInteriorTargetWeak.rawFromFields_weak_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorTargetWeak.rawFromFields_weak_reading
