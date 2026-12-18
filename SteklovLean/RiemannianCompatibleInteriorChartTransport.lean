module

public import SteklovLean.RiemannianCompatibleInteriorChartCutoff
public import SteklovLean.WeakLocalMeasureRestriction

@[expose] public section

/-!
# Intrinsic Riemannian weak functions in an arbitrary new interior chart

For each compact interior overlap the source cutoff is constructed geometrically.
The original local weak graph supplies all global localized data needed by the
proved Piola and second-chain theorem. The cutoff disappears from the resulting
readings of the original function. No target weak derivative is an input.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCompatibleInteriorChartTransport

open GenuineWeakW22 InvariantWeakW22 ImmersionCoordinates
open WeakDeriv ClosableManifold ChartLocalH2 WeakCotangentTransition
open WeakCorrectedHessianTransition CovariantHessianTransition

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


/-- The inverse-Jacobian reading of the original weak cotangent coefficients. -/
def firstReading (i : Fin 2) (z : E) : ℝ :=
  basisCovector b (fun k ↦ gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n k
    (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).symm z))
    (extCoordChangeFirst (I := I) (C.centres n) c z (b i))

/-- The true second-chain reading, including the second derivative of the transition. -/
def secondReading (i j : Fin 2) (z : E) : ℝ :=
  rawSecondChain (extCoordChangeFirst (I := I) (C.centres n) c z)
    (extCoordChangeSecond (I := I) (C.centres n) c z)
    (basisCovector b (fun k ↦ gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n k
      (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).symm z)))
    (basisBilinear b (fun k l ↦ rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n k l
      (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).symm z))) (b i) (b j)

/-- The original weak scalar has the actual first and ordered second chain
readings in any new chart on a compact interior overlap. The new chart need
not belong to the original countable cover. -/
theorem weak_second_on_compact {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target)
    (hKint : K ⊆ interior (range I)) (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target)
      (chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn)
      (firstReading I μ b rho δ hE C n c u i)
      (secondReading I μ b rho δ hE C n c u i j) (b i) (b j) K := by
  let T := (extChartAt I (C.centres n)).symm.trans (extChartAt I c)
  obtain ⟨ψ, hψ, hψc, hs, hone, _⟩ :=
    exists_contDiff_cutoff_one_on_compact_inverse_image_ext_coord_change_interiorRange
      (I := I) c (C.centres n) hK hKT hKint
  have hsU : tsupport ψ ⊆ WeakW22Atlas.testDomain I (C.fullAtlas I) n := by
    rw [WeakW22Atlas.testDomain, C.modelPatch_fullAtlas I n]
    intro z hz
    apply interior_mono (show T.source ⊆ (extChartAt I (C.centres n)).target from inter_subset_left)
    exact (hs hz).1
  let q := RiemannianCompatibleInteriorChartCutoff.scalar I μ b rho δ hE C n ψ u
  let g := RiemannianCompatibleInteriorChartCutoff.first I μ b rho δ hE C n ψ u
  let h := RiemannianCompatibleInteriorChartCutoff.second I μ b rho δ hE C n ψ u
  obtain ⟨hweak, hf, hg, hh⟩ :=
    RiemannianCompatibleInteriorChartCutoff.global_jet I μ b rho δ hE C n ψ u hψ hψc hsU
  have Hchain := rawSecondChain_second_family_of_source (I := I) μ b c (C.centres n) q
    hweak hf hg hh hK hKT hKint i j
  have hnear (z : E) (hz : z ∈ K) : ψ =ᶠ[𝓝 (T.symm z)] 1 :=
    eventually_nhdsSet_iff_forall.mp hone _ ⟨z, hz, rfl⟩
  have hfirst (z : E) (hz : z ∈ K) (k : Fin 2) : g k (T.symm z) =
      gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n k (T.symm z) :=
    LocalWeakSecondCutoff.first_eq_of_eventually_one _ _ _ (hnear z hz)
  have hsecond (z : E) (hz : z ∈ K) (k l : Fin 2) : h k l (T.symm z) =
      rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n k l (T.symm z) :=
    LocalWeakSecondCutoff.second_eq_of_eventually_one _ _ _ _ _ _ (hnear z hz)
  apply Hchain.congr_on
  · intro z hz
    have hzt : z ∈ (extChartAt I c).target := ext_coord_change_target_subset c (C.centres n) (hKT hz)
    have hzu : z ∈ chartU I c := ⟨hzt, hKint hz⟩
    rw [chartRep_eq_of_mem I c q hzu, chartRep_eq_of_mem I c _ hzu]
    apply RiemannianCompatibleInteriorChartCutoff.scalar_eq_of_one I μ b rho δ hE C n ψ u
    · exact (hKT hz).2
    · exact (hnear z hz).eq_of_nhds
  · intro z hz
    change basisCovector b (fun k ↦ g k (T.symm z)) _ = _
    simp only [firstReading, hfirst z hz]
    rfl
  · intro z hz
    change rawSecondChain _ _ (basisCovector b (fun k ↦ g k (T.symm z)))
      (basisBilinear b (fun k l ↦ h k l (T.symm z))) _ _ = _
    simp only [secondReading, hfirst z hz, hsecond z hz]
    rfl

/-- The compact-overlap result uses the original Haar measure as well;
the auxiliary overlap restriction changes none of its tests or local norms. -/
theorem weak_second_on_compact_haar {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target)
    (hKint : K ⊆ interior (range I)) (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn)
      (firstReading I μ b rho δ hE C n c u i)
      (secondReading I μ b rho δ hE C n c u i j) (b i) (b j) K :=
  WeakLocalMeasureRestriction.weakSecond
    (measurableSet_ext_coord_change_target (I := I) c (C.centres n)) hKT
    (weak_second_on_compact I μ b rho δ hE C n c u hK hKT hKint i j)

/-- All original weak derivative readings transform on the whole interior
overlap with an arbitrary new chart. No compact set or cutoff is an input. -/
theorem weak_second_on_overlap (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn)
      (firstReading I μ b rho δ hE C n c u i)
      (secondReading I μ b rho δ hE C n c u i j) (b i) (b j)
      (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target ∩ interior (range I)) := by
  apply WeakLocalMeasureRestriction.weakSecond_of_compacts
  intro K hK hKU
  exact weak_second_on_compact_haar I μ b rho δ hE C n c u hK
    (fun _ hz ↦ (hKU hz).1) (fun _ hz ↦ (hKU hz).2) i j

end SteklovLean.RiemannianCompatibleInteriorChartTransport

section AxiomCheck

/-- info: 'SteklovLean.RiemannianCompatibleInteriorChartTransport.firstReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorChartTransport.firstReading

/-- info: 'SteklovLean.RiemannianCompatibleInteriorChartTransport.secondReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorChartTransport.secondReading

/-- info: 'SteklovLean.RiemannianCompatibleInteriorChartTransport.weak_second_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorChartTransport.weak_second_on_compact

/-- info: 'SteklovLean.RiemannianCompatibleInteriorChartTransport.weak_second_on_compact_haar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorChartTransport.weak_second_on_compact_haar

/-- info: 'SteklovLean.RiemannianCompatibleInteriorChartTransport.weak_second_on_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorChartTransport.weak_second_on_overlap

end AxiomCheck
