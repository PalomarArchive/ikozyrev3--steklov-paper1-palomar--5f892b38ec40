module

public import SteklovLean.InvariantInteriorChartTransport
public import SteklovLean.WeakOpenCover
public import SteklovLean.WeakFirstChartSemantics

@[expose] public section

/-! # First weak differential of invariant W22 representatives in every chart

An invariant weak W22 representative initially stores its weak readings on a
fixed countable full atlas.  The first-order part of the chart-change theorem,
the cotangent transition law, and open-cover gluing identify its intrinsic
covector as the weak differential in every physical chart.  No immersion or
connection equation is used.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.InvariantInteriorFirstWeak

open GenuineWeakW22 InvariantWeakW22
open WeakDeriv ClosableManifold ChartLocalH2 WeakCotangentTransition
open WeakCotangentGluing BoundaryInteriorAtlas BoundaryWeakScalarClasses
open InvariantFieldChartLimits
open WeakCorrectedHessianTransition CovariantHessianTransition
open InducedLeviChristoffelTransition
open InvariantInteriorChartTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : CountableChartCover (M := M) I)

variable (u : InvariantWeakW22T I mu b rho delta hE (C.fullAtlas I))

/-- The intrinsic covector read in an arbitrary target chart. -/
def first (c : M) (i : Fin 2) : E → ℝ :=
  gradientFieldChartReading I b c (InvariantWeakW22T.raw I mu b u).gradient i

private theorem source_readings_at (n : ℕ) (c : M) {z : E}
    (hz : z ∈ ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target) :
    ∀ i, gradientCoeffChartReading I (InvariantWeakW22T.raw I mu b u) n i
      (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).symm z) =
      (InvariantWeakW22T.raw I mu b u).gradientCoeff n i ((extChartAt I c).symm z) := by
  intro i
  change (InvariantWeakW22T.raw I mu b u).gradientCoeff n i
      ((extChartAt I (C.centres n)).symm
        (extChartAt I (C.centres n) ((extChartAt I c).symm z))) = _
  rw [(extChartAt I (C.centres n)).left_inv hz.2]

private theorem cotangent_at (n : ℕ) (c : M) {z : E}
    (hz : z ∈ ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target)
    (hzint : z ∈ interior (range I))
    (hg : (InvariantWeakW22T.raw I mu b u).gradient ((extChartAt I c).symm z) =
      localCotangentField I b (C.centres n)
        ((InvariantWeakW22T.raw I mu b u).gradientCoeff n) ((extChartAt I c).symm z))
    (v : E) :
    basisCovector b
        (fun i ↦ firstReading I mu b rho delta hE C n c u i z) v =
      (InvariantWeakW22T.raw I mu b u).gradient ((extChartAt I c).symm z)
        (chartFrameFib I c ((extChartAt I c).symm z) v) := by
  have hzInv : z ∈ interior ((extChartAt I c).symm.trans
      (extChartAt I (C.centres n))).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range (C.centres n) c
      (by simpa only [ext_coord_change_source_eq_target] using hz) hzint
  have hcoord : basisCovector b
      (fun i ↦ firstReading I mu b rho delta hE C n c u i z) =
      (basisCovector b (fun i ↦
        (InvariantWeakW22T.raw I mu b u).gradientCoeff n i
          ((extChartAt I c).symm z))).comp
        (extCoordChangeFirst (I := I) (C.centres n) c z) := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    simp only [basisCovector_apply_basis, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, firstReading,
      source_readings_at I mu b rho delta hE C u n c hz]
  rw [hcoord, ContinuousLinearMap.comp_apply, hg, localCotangentField]
  have hframe : chartFrameFib I c ((extChartAt I c).symm z) v =
      chartFrameFib I (C.centres n) ((extChartAt I c).symm z)
        (extCoordChangeFirst (I := I) (C.centres n) c z v) :=
    chartConstantField_transition (C.centres n) c hzInv v
  rw [hframe, chartCovector_chartFrameFib I hz.2]

/-- On each source/target overlap, the transported first weak reading is the
actual intrinsic covector in the target frame almost everywhere. -/
theorem firstReading_eq_first_ae (hrho : Measurable rho)
    (hpos : ∀ p, 0 < rho p) (n : ℕ) (c : M) :
    ∀ᵐ z ∂mu,
      z ∈ ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target ∩
          interior (range I) →
        ∀ i, firstReading I mu b rho delta hE C n c u i z =
          first I mu b rho delta hE C u c i z := by
  have hg := BoundaryWeakScalarClasses.ae_chart_of_ae_weighted I mu b c hrho hpos
    (2 * delta + 2) ((ae_restrict_iff' ((C.fullAtlas I).patch_measurable n)).mp
      ((InvariantWeakW22T.data I mu b u).gradient_chart_reading n))
  filter_upwards [hg] with z hgz
  intro hz i
  have hzt := ext_coord_change_target_subset c (C.centres n) hz.1
  have hg' := hgz hzt hz.1.2
  have hi := cotangent_at I mu b rho delta hE C u n c hz.1 hz.2 hg' (b i)
  simpa only [basisCovector_apply_basis, first, gradientFieldChartReading] using hi

/-- The intrinsic covector is the weak first derivative on one full
source/target overlap. -/
theorem weak_first_on_overlap (hrho : Measurable rho)
    (hpos : ∀ p, 0 < rho p) (n : ℕ) (c : M) (i : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2 mu
      (chartRep I c (InvariantWeakW22T.raw I mu b u).fn)
      (first I mu b rho delta hE C u c i) (b i)
      (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target ∩
        interior (range I)) := by
  have h := InvariantInteriorChartTransport.weak_second_on_overlap
    I mu b rho delta hE C n c u i 0
  have heq := firstReading_eq_first_ae I mu b rho delta hE C u hrho hpos n c
  refine ⟨h.1.1.congr_ae_on (.of_forall fun _ _ ↦ rfl)
    (heq.mono fun _ hz hU ↦ hz hU i), ?_⟩
  intro K hK hKU
  have heqK : firstReading I mu b rho delta hE C n c u i =ᵐ[mu.restrict K]
      first I mu b rho delta hE C u c i := by
    filter_upwards [ae_restrict_of_ae heq, ae_restrict_mem hK.measurableSet]
      with z hz hzK
    exact hz (hKU hzK) i
  exact ⟨(h.2 K hK hKU).1, ((h.2 K hK hKU).2.1).ae_eq heqK⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
private theorem isOpen_overlap (n : ℕ) (c : M) : IsOpen
    (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target ∩
      interior (range I)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hi : z ∈ interior ((extChartAt I c).symm.trans
      (extChartAt I (C.centres n))).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range (C.centres n) c
      (by simpa only [ext_coord_change_source_eq_target] using hz.1) hz.2
  have ht : ((extChartAt I (C.centres n)).symm.trans
      (extChartAt I c)).target ∈ 𝓝 z := by
    simpa only [ext_coord_change_source_eq_target] using
      mem_interior_iff_mem_nhds.mp hi
  exact inter_mem ht (isOpen_interior.mem_nhds hz.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
private theorem cover_target (c : M) : chartU I c ⊆ ⋃ n : ℕ,
    (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target ∩
      interior (range I)) := by
  intro z hz
  obtain ⟨n, hn⟩ := C.cover ((extChartAt I c).symm z)
  apply mem_iUnion.mpr
  refine ⟨n, ?_, hz.2⟩
  change z ∈ (extChartAt I c).target ∧
    (extChartAt I c).symm z ∈ (extChartAt I (C.centres n)).source
  exact ⟨hz.1, hn⟩

/-- Every invariant weak W22 representative has its stored intrinsic
covector as weak first differential in every physical chart. -/
theorem hasWeakDifferential (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) :
    WeakFirstChartSemantics.HasWeakDifferential I mu b
      (InvariantWeakW22T.raw I mu b u).fn
      (InvariantWeakW22T.raw I mu b u).gradient := by
  intro c i
  exact WeakOpenCover.weakLine
    (fun n ↦ isOpen_overlap I C n c) (cover_target I C c)
    (fun n ↦ weak_first_on_overlap I mu b rho delta hE C u hrho hpos n c i)

end SteklovLean.InvariantInteriorFirstWeak

/-! ## Axiom audit -/

/-- info: 'SteklovLean.InvariantInteriorFirstWeak.firstReading_eq_first_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantInteriorFirstWeak.firstReading_eq_first_ae

/-- info: 'SteklovLean.InvariantInteriorFirstWeak.weak_first_on_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantInteriorFirstWeak.weak_first_on_overlap

/-- info: 'SteklovLean.InvariantInteriorFirstWeak.hasWeakDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantInteriorFirstWeak.hasWeakDifferential
